import MetaComplexity.Symmetry
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-!
# Verified DIMACS numbering and certified lower bounds

`rank n s` numbers the variables of `encode n s f` densely from `1`:

* `val i t ↦ 1 + 2ⁿ i + t`,
* `op i a b ↦ 1 + 2ⁿ s + 4 i + 2 a + b`,
* `sel i j k ↦ 1 + 2ⁿ s + 4 s + (n + s)((n + s) i + j) + k`.

`unrank` inverts it on every variable that occurs in the encoding (`unrank_rank`), so renaming
preserves satisfiability. Two renamed forms are provided:

* `toDimacs sym n s f`, the clauses of `enc sym n s f` (with or without symmetry breaking) as lists of nonzero integers, exactly as printed by `mcsp2cnf`
  (`dimacsSatisfiable_iff`);
* `toStd sym n s f`, the same clauses as a `Std.Sat.CNF Nat`, the input format of the LRAT checker
  that ships with Lean and is proved sound in Lean's standard library
  (`Std.Tactic.BVDecide.LRAT.check_sound`).

`not_mcsp_of_lrat` combines them: an LRAT proof that the checker accepts for `toStd n s f` is a
certificate that `f` has no circuit with `s` gates or fewer.
-/

namespace MetaComplexity

open Std.Tactic.BVDecide

/-! ### Arithmetic helpers -/

theorem divmod_mul_add {N i t : Nat} (ht : t < N) : (N * i + t) / N = i ∧ (N * i + t) % N = t := by
  have hN : 0 < N := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_div hN, Nat.div_eq_of_lt ht, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

theorem mul_add_lt {N i t s : Nat} (ht : t < N) (hi : i < s) : N * i + t < N * s := by
  have : N * (i + 1) ≤ N * s := Nat.mul_le_mul_left N hi
  rw [Nat.mul_succ] at this
  omega

/-! ### Numbering -/

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Dense numbering of the encoding's variables, starting at `1`. -/
def rank (n s : Nat) : EncVar → Nat
  | .val i t => 1 + (2 ^ n * i + t)
  | .op i a b => 1 + 2 ^ n * s + (4 * i + (2 * bit a + bit b))
  | .sel i j k => 1 + 2 ^ n * s + 4 * s + ((n + s) * ((n + s) * i + j) + k)

def unrank (n s : Nat) (m : Nat) : EncVar :=
  let m := m - 1
  if m < 2 ^ n * s then .val (m / 2 ^ n) (m % 2 ^ n)
  else
    let m := m - 2 ^ n * s
    if m < 4 * s then .op (m / 4) (m % 4 / 2 == 1) (m % 2 == 1)
    else
      let m := m - 4 * s
      .sel (m / (n + s) / (n + s)) (m / (n + s) % (n + s)) (m % (n + s))

/-- The variables that occur in `encode n s f`. -/
def InRange (n s : Nat) : EncVar → Prop
  | .val i t => i < s ∧ t < 2 ^ n
  | .op i _ _ => i < s
  | .sel i j k => i < s ∧ j < n + s ∧ k < n + s

theorem one_le_rank (n s : Nat) (v : EncVar) : 1 ≤ rank n s v := by
  cases v <;> simp [rank] <;> omega

theorem unrank_rank {n s : Nat} {v : EncVar} (h : InRange n s v) : unrank n s (rank n s v) = v := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  cases v with
  | val i t =>
    obtain ⟨hi, ht⟩ := h
    have hlt := mul_add_lt ht hi
    obtain ⟨h1, h2⟩ := divmod_mul_add (i := i) ht
    simp [unrank, rank, hlt, h1, h2]
  | op i a b =>
    have hi : i < s := h
    have hlt : 4 * i + (2 * bit a + bit b) < 4 * s := by
      cases a <;> cases b <;> simp [bit] <;> omega
    unfold unrank
    rw [show rank n s (.op i a b) - 1 =
        2 ^ n * s + (4 * i + (2 * bit a + bit b)) by simp only [rank]; omega,
      ite_eq_right (show ¬ 2 ^ n * s + (4 * i + (2 * bit a + bit b)) < 2 ^ n * s by omega),
      Nat.add_sub_cancel_left, ite_eq_left hlt]
    cases a <;> cases b <;> simp [bit] <;> omega
  | sel i j k =>
    obtain ⟨hi, hj, hk⟩ := h
    unfold unrank
    generalize hx : (n + s) * ((n + s) * i + j) + k = x
    rw [show rank n s (.sel i j k) - 1 = 2 ^ n * s + (4 * s + x) by simp only [rank]; omega,
      ite_eq_right (show ¬ 2 ^ n * s + (4 * s + x) < 2 ^ n * s by omega),
      Nat.add_sub_cancel_left, ite_eq_right (show ¬ 4 * s + x < 4 * s by omega),
      Nat.add_sub_cancel_left, ← hx]
    obtain ⟨h1, h2⟩ := divmod_mul_add (N := n + s) (i := (n + s) * i + j) hk
    obtain ⟨h3, h4⟩ := divmod_mul_add (N := n + s) (i := i) hj
    simp only [h1, h2, h3, h4]

theorem rank_injOn {n s : Nat} {v w : EncVar} (hv : InRange n s v) (hw : InRange n s w)
    (h : rank n s v = rank n s w) : v = w := by
  rw [← unrank_rank hv, ← unrank_rank hw, h]

/-! ### Every variable of the encoding is in range -/

/-- The variables of a clause's variable literals. -/
def VarsIn {V : Type} (P : V → Prop) (F : CNF V) : Prop :=
  ∀ c ∈ F, ∀ v b, Lit.var v b ∈ c → P v

theorem nodeIs_var {n t m : Nat} {a : Bool} {v : EncVar} {b : Bool}
    (h : nodeIs n t m a = .var v b) : v = .val (m - n) t := by
  unfold nodeIs at h
  split at h
  · cases h
  · cases h; rfl

theorem nodeIs_neg_var {n t m : Nat} {a : Bool} {v : EncVar} {b : Bool}
    (h : (nodeIs n t m a).neg = .var v b) : v = .val (m - n) t ∧ n ≤ m := by
  unfold nodeIs at h
  split at h
  · cases h
  · rename_i hm; simp only [Lit.neg, Lit.var.injEq] at h; exact ⟨h.1.symm, by omega⟩

theorem varsIn_encodeRaw {n s : Nat} (hs : 0 < s) (f : Nat → Bool) : VarsIn (InRange n s) (encodeRaw n s f) := by
  intro c hc v b hl
  simp only [encodeRaw, List.mem_append, selClauses, gateClauses, outClauses, List.mem_map,
    List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨i, hi, rfl⟩ | ⟨i, hi, p, hp, t, ht, a, -, b', -, c', -, rfl⟩) | ⟨t, ht, rfl⟩
  · simp only [selClause, List.mem_map, Lit.var.injEq] at hl
    obtain ⟨⟨j, k⟩, hp, rfl, -⟩ := hl
    rw [mem_pairs] at hp
    exact ⟨hi, by simp at hp; omega, by simp at hp; omega⟩
  · rw [mem_pairs] at hp
    simp only [gateClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with h | h | h | h | h
    · cases h; exact ⟨hi, by omega, by omega⟩
    · obtain ⟨rfl, hm⟩ := nodeIs_neg_var h.symm; exact ⟨by omega, ht⟩
    · obtain ⟨rfl, hm⟩ := nodeIs_neg_var h.symm; exact ⟨by omega, ht⟩
    · cases h; exact ⟨hi, ht⟩
    · cases h; exact hi
  · simp only [List.mem_singleton, Lit.var.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    exact ⟨by omega, ht⟩

theorem simplifyClause_subset {V : Type} {c d : Clause V} (h : CNF.simplifyClause c = some d) :
    ∀ l ∈ d, l ∈ c := by
  induction c generalizing d with
  | nil => simp [CNF.simplifyClause] at h; subst h; simp
  | cons l c ih =>
    match l, h with
    | .const true, h => simp [CNF.simplifyClause] at h
    | .const false, h => exact fun l hl => List.mem_cons_of_mem _ (ih h l hl)
    | .var v b, h =>
      simp only [CNF.simplifyClause, Option.map_eq_some_iff] at h
      obtain ⟨d', hd', rfl⟩ := h
      intro l hl
      simp only [List.mem_cons] at hl ⊢
      rcases hl with rfl | hl
      · exact Or.inl rfl
      · exact Or.inr (ih hd' l hl)

theorem varsIn_simplify {V : Type} {P : V → Prop} {F : CNF V} (h : VarsIn P F) :
    VarsIn P (CNF.simplify F) := by
  intro d hd v b hl
  simp only [CNF.simplify, List.mem_filterMap] at hd
  obtain ⟨c, hc, hcd⟩ := hd
  exact h c hc v b (simplifyClause_subset hcd _ hl)

theorem simplify_vars {V : Type} (F : CNF V) :
    ∀ c ∈ CNF.simplify F, ∀ l ∈ c, ∃ v b, l = .var v b := by
  intro d hd
  simp only [CNF.simplify, List.mem_filterMap] at hd
  obtain ⟨c, -, hcd⟩ := hd
  exact CNF.simplifyClause_vars hcd

theorem varsIn_append {V : Type} {P : V → Prop} {F G : CNF V} (hF : VarsIn P F)
    (hG : VarsIn P G) : VarsIn P (F ++ G) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact hF c h
  · exact hG c h

theorem varsIn_zeroClauses (n s : Nat) : VarsIn (InRange n s) (zeroClauses s) := by
  intro c hc v b hl
  simp only [zeroClauses, List.mem_map, List.mem_range] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  simp only [List.mem_singleton, Lit.var.injEq] at hl
  obtain ⟨rfl, -⟩ := hl
  show i < s
  omega

theorem varsIn_orderClauses (n s : Nat) : VarsIn (InRange n s) (orderClauses n s) := by
  intro c hc v b hl
  simp only [orderClauses, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hc
  obtain ⟨i, hi, ⟨j, k⟩, hp, ⟨j', k'⟩, ⟨hq, -⟩, rfl⟩ := hc
  rw [mem_pairs] at hp hq
  simp only at hp hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Lit.var.injEq] at hl
  rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega⟩

/-- The encoding used: with symmetry breaking (`sym = true`) or without. -/
def enc (sym : Bool) (n s : Nat) (f : Nat → Bool) : CNF EncVar :=
  if sym then encodeSym n s f else encode n s f

theorem mcsp_iff_satisfiable_enc (sym : Bool) {n s : Nat} (hn : 2 ≤ n) (hs : 1 ≤ s)
    (f : Nat → Bool) : MCSP n f s ↔ CNF.Satisfiable (enc sym n s f) := by
  cases sym
  · exact mcsp_iff_satisfiable_encode hn hs f
  · exact mcsp_iff_satisfiable_encodeSym hn hs f

theorem varsIn_enc (sym : Bool) {n s : Nat} (hs : 0 < s) (f : Nat → Bool) :
    VarsIn (InRange n s) (enc sym n s f) := by
  cases sym
  · exact varsIn_simplify (varsIn_encodeRaw hs f)
  · exact varsIn_simplify (varsIn_append (varsIn_encodeRaw hs f)
      (varsIn_append (varsIn_zeroClauses n s) (varsIn_orderClauses n s)))

theorem enc_vars (sym : Bool) {n s : Nat} (f : Nat → Bool) :
    ∀ c ∈ enc sym n s f, ∀ l ∈ c, ∃ v b, l = .var v b := by
  cases sym
  · exact simplify_vars _
  · exact simplify_vars _

/-! ### Renaming to numbered variables -/

/-- A literal with its variable numbered by `r`: `(r v, b)`. -/
def numLitBy (r : EncVar → Nat) : Lit EncVar → Option (Nat × Bool)
  | .var v b => some (r v, b)
  | .const _ => none

/-- DIMACS numbering, from `1`. -/
abbrev numLit (n s : Nat) := numLitBy (rank n s)

/-- Under the renaming, a numbered clause holds under `τ` iff the original holds under
`τ ∘ rank`; and, for in-range variables, iff the original holds under any `σ` with
`τ = σ ∘ unrank`. -/
theorem exists_numLit_iff {r : EncVar → Nat} (τ : Nat → Bool) (c : Clause EncVar)
    (hvar : ∀ l ∈ c, ∃ v b, l = .var v b) :
    (∃ p ∈ c.filterMap (numLitBy r), τ p.1 = p.2) ↔
      ∃ l ∈ c, l.eval (fun v => τ (r v)) = true := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨p, ⟨l, hl, hp⟩, he⟩
    obtain ⟨v, b, rfl⟩ := hvar l hl
    simp only [numLitBy, Option.some.injEq] at hp
    subst hp
    exact ⟨_, hl, by simpa using he⟩
  · rintro ⟨l, hl, he⟩
    obtain ⟨v, b, rfl⟩ := hvar l hl
    exact ⟨_, ⟨_, hl, rfl⟩, by simpa using he⟩

theorem holds_unrank {n s : Nat} {F : CNF EncVar} (hF : VarsIn (InRange n s) F)
    (hvar : ∀ c ∈ F, ∀ l ∈ c, ∃ v b, l = .var v b) (σ : EncVar → Bool) :
    CNF.Holds (fun v => σ (unrank n s (rank n s v))) F ↔ CNF.Holds σ F := by
  have key : ∀ c ∈ F, (∃ l ∈ c, l.eval (fun v => σ (unrank n s (rank n s v))) = true) ↔
      ∃ l ∈ c, l.eval σ = true := by
    intro c hc
    constructor
    · rintro ⟨l, hl, he⟩
      obtain ⟨v, b, rfl⟩ := hvar c hc l hl
      refine ⟨_, hl, ?_⟩
      simpa [unrank_rank (hF c hc v b hl)] using he
    · rintro ⟨l, hl, he⟩
      obtain ⟨v, b, rfl⟩ := hvar c hc l hl
      refine ⟨_, hl, ?_⟩
      simpa [unrank_rank (hF c hc v b hl)] using he
  exact ⟨fun h c hc => (key c hc).1 (h c hc), fun h c hc => (key c hc).2 (h c hc)⟩

/-! ### DIMACS -/

/-- A numbered literal as a DIMACS integer. -/
def dimacsLit (p : Nat × Bool) : Int := if p.2 then (p.1 : Int) else -(p.1 : Int)

/-- The clauses of `encode n s f` in DIMACS form: lists of nonzero integers. -/
def toDimacs (sym : Bool) (n s : Nat) (f : Nat → Bool) : List (List Int) :=
  (enc sym n s f).map fun c => (c.filterMap (numLit n s)).map dimacsLit

/-- DIMACS semantics: literal `x` holds under `τ` when `τ |x|` is the sign of `x`. -/
def DimacsSatisfiable (F : List (List Int)) : Prop :=
  ∃ τ : Nat → Bool, ∀ c ∈ F, ∃ x ∈ c, τ x.natAbs = decide (0 < x)

theorem numLit_pos {n s : Nat} {l : Lit EncVar} {p : Nat × Bool} (h : numLit n s l = some p) :
    1 ≤ p.1 := by
  cases l with
  | var v b => simp only [numLit, numLitBy, Option.some.injEq] at h; subst h; exact one_le_rank n s v
  | const b => simp [numLit, numLitBy] at h

theorem dimacsLit_holds (τ : Nat → Bool) {p : Nat × Bool} (hp : 1 ≤ p.1) :
    τ (dimacsLit p).natAbs = decide (0 < dimacsLit p) ↔ τ p.1 = p.2 := by
  obtain ⟨m, b⟩ := p
  simp only at hp
  cases b
  · have h1 : ¬ (m : Int) < 0 := by omega
    simp [dimacsLit, h1]
  · have h1 : 0 < m := by omega
    simp [dimacsLit, h1]

/-- **The printed DIMACS file is faithful.** For `n ≥ 2` and `s ≥ 1`, the integer clauses that
`mcsp2cnf` prints are satisfiable iff `f` has a circuit with at most `s` gates. -/
theorem dimacsSatisfiable_iff (sym : Bool) {n s : Nat} (hn : 2 ≤ n) (hs : 1 ≤ s)
    (f : Nat → Bool) : DimacsSatisfiable (toDimacs sym n s f) ↔ MCSP n f s := by
  rw [mcsp_iff_satisfiable_enc sym hn hs]
  have hvar := enc_vars sym (n := n) (s := s) f
  have hF := varsIn_enc sym (n := n) hs f
  have key : ∀ τ : Nat → Bool, (∀ c ∈ toDimacs sym n s f, ∃ x ∈ c, τ x.natAbs = decide (0 < x)) ↔
      CNF.Holds (fun v => τ (rank n s v)) (enc sym n s f) := by
    intro τ
    constructor
    · intro h c hc
      rw [← exists_numLit_iff τ c (hvar c hc)]
      obtain ⟨x, hx, he⟩ := h _ (List.mem_map_of_mem hc)
      simp only [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have h1 : 1 ≤ p.1 := by
        simp only [List.mem_filterMap] at hp
        obtain ⟨l, -, hl⟩ := hp
        exact numLit_pos hl
      exact ⟨p, hp, (dimacsLit_holds τ h1).1 he⟩
    · intro h d hd
      simp only [toDimacs, List.mem_map] at hd
      obtain ⟨c, hc, rfl⟩ := hd
      obtain ⟨p, hp, he⟩ := (exists_numLit_iff τ c (hvar c hc)).2 (h c hc)
      have h1 : 1 ≤ p.1 := by
        simp only [List.mem_filterMap] at hp
        obtain ⟨l, -, hl⟩ := hp
        exact numLit_pos hl
      exact ⟨_, List.mem_map_of_mem hp, (dimacsLit_holds τ h1).2 he⟩
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨_, (key τ).1 hτ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun m => σ (unrank n s m), (key (fun m => σ (unrank n s m))).2 ?_⟩
    exact (holds_unrank hF hvar σ).2 hσ

/-! ### LRAT certificates -/

/-- The clauses of `encode n s f` as a `Std.Sat.CNF Nat`, the input of Lean's LRAT checker. Its
atoms count from `0`: DIMACS variable `m` is atom `m - 1`. -/
def toStd (sym : Bool) (n s : Nat) (f : Nat → Bool) : Std.Sat.CNF Nat :=
  ⟨((enc sym n s f).map fun c =>
    Std.Sat.CNF.Clause.ofLiterals (c.filterMap (numLitBy (fun v => rank n s v - 1)))).toArray⟩

theorem toStd_eval (sym : Bool) {n s : Nat} (f : Nat → Bool) (τ : Nat → Bool) :
    (toStd sym n s f).eval τ = true ↔ CNF.Holds (fun v => τ (rank n s v - 1)) (enc sym n s f) := by
  have hvar := enc_vars sym (n := n) (s := s) f
  simp only [toStd, Std.Sat.CNF.eval, Std.Sat.CNF.Clause.eval,
    Std.Sat.CNF.Clause.literals_ofLiterals, List.all_toArray, List.all_map, List.all_eq_true,
    Function.comp, List.any_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · intro h c hc
    rw [← exists_numLit_iff τ c (hvar c hc)]
    obtain ⟨a, b, hab, he⟩ := h c hc
    exact ⟨(a, b), hab, he⟩
  · intro h c hc
    obtain ⟨⟨a, b⟩, hab, he⟩ := (exists_numLit_iff τ c (hvar c hc)).2 (h c hc)
    exact ⟨a, b, hab, he⟩

/-- **Certified lower bounds.** If Lean's verified LRAT checker accepts a proof for
`toStd n s f`, then `f` has no circuit with `s` gates or fewer. -/
theorem not_mcsp_of_lrat_check (sym : Bool) {n s : Nat} (hn : 2 ≤ n) (hs : 1 ≤ s)
    {f : Nat → Bool} (proof : Array LRAT.IntAction) (h : LRAT.check proof (toStd sym n s f) = true) :
    ¬ MCSP n f s := by
  rw [mcsp_iff_satisfiable_enc sym hn hs]
  rintro ⟨σ, hσ⟩
  have hunsat := LRAT.check_sound proof (toStd sym n s f) h
  have h1 : ∀ v, unrank n s (rank n s v - 1 + 1) = unrank n s (rank n s v) := fun v => by
    rw [Nat.sub_add_cancel (one_le_rank n s v)]
  have := (toStd_eval sym (n := n) (s := s) f (fun m => σ (unrank n s (m + 1)))).2
    (by simpa only [h1] using
      (holds_unrank (varsIn_enc sym (n := n) hs f) (enc_vars sym f) σ).2 hσ)
  rw [hunsat] at this
  exact Bool.false_ne_true this

/-- Parse an LRAT proof (text or binary format) and check it against `toStd n s f`. -/
def lratAccepts (sym : Bool) (n s : Nat) (f : Nat → Bool) (proof : String) : Bool :=
  match LRAT.parseLRATProof proof.toUTF8 with
  | .ok p => LRAT.check p (toStd sym n s f)
  | .error _ => false

theorem not_mcsp_of_lratAccepts (sym : Bool) {n s : Nat} (hn : 2 ≤ n) (hs : 1 ≤ s)
    {f : Nat → Bool} {proof : String} (h : lratAccepts sym n s f proof = true) :
    ¬ MCSP n f s := by
  unfold lratAccepts at h
  split at h
  · exact not_mcsp_of_lrat_check sym hn hs _ h
  · cases h

end MetaComplexity
