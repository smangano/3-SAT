import MetaComplexity.Stockmeyer.Append

set_option linter.deprecated false

/-!
# Collapsing the `C`-chain

The chain `c 0, …, c (q-1)` computes `x_J ⊕ e_0 ⊕ … ⊕ e_{q-1}` (up to a constant). We append the
prefix sums `P_2, …, P_q` of the side inputs and `N = x_J ⊕ P_q`, and replace `c (q-1)` by `N`.
The chain gates become unreachable; size and wires do not grow.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC} {A I J q : Nat} {c : Nat → Nat}

/-- `P_r`, the xor of the first `r` side inputs, as a literal (`r ≥ 1`). -/
def Plit (C : DC) (J : Nat) (c : Nat → Nat) (r : Nat) : Lit :=
  if r ≤ 1 then C.eL J c 0 else ⟨.gate (C.slots + r - 2), false⟩

/-- The gates of the collapse: `P_{j+2}` for `j + 1 < q`, then `N`. -/
def colG (C : DC) (J q : Nat) (c : Nat → Nat) (κ : Bool) (j : Nat) : Gate :=
  if j + 1 < q then ⟨fun p r => xor p r, C.Plit J c (j + 1), C.eL J c (j + 1)⟩
  else ⟨fun p r => xor (xor p r) κ, ⟨.var J, false⟩, C.Plit J c q⟩

def colR (C : DC) (q : Nat) (c : Nat → Nat) (j : Nat) : Nat :=
  if j + 1 < q then C.rank (c (j + 1)) else C.rank (c (q - 1)) + 1

theorem eL_lt {r h : Nat} (e : (C.eL J c r).src = .gate h) : h < C.slots := by
  rcases otherLit_RN (C := C) (g := c r) (chainIn J c r) with e' | e' <;>
    (unfold eL at e; rw [e] at e')
  · exact C.bnda _ _ e'
  · exact C.bndb _ _ e'

theorem eL_rank {r h : Nat} (e : (C.eL J c r).src = .gate h) : C.rank h < C.rank (c r) := by
  have := otherLit_RN (C := C) (g := c r) (chainIn J c r)
  unfold eL at e; rw [e] at this; exact RN.rank_lt this

theorem colR_lt (_hq : C.IsChain q c) {j : Nat} (hj : j + 1 < q) :
    C.colR q c j = C.rank (c (j + 1)) := by unfold colR; rw [if_pos hj]

theorem colR_N {j : Nat} (hj : ¬ j + 1 < q) : C.colR q c j = C.rank (c (q - 1)) + 1 := by
  unfold colR; rw [if_neg hj]

theorem appRank_P (hq : C.IsChain q c) {j : Nat} (hj : j + 1 < q) :
    C.appRank q (C.colR q c) (C.slots + j) = C.rank (c (j + 1)) := by
  unfold appRank; rw [if_pos (by omega), show C.slots + j - C.slots = j by omega, colR_lt hq hj]

/-- Every input of a collapse gate is below it. -/
theorem colG_ok (hq : C.IsChain q c) (κ : Bool) (j h : Nat) (hj : j < q)
    (e : (C.colG J q c κ j).a.src = .gate h ∨ (C.colG J q c κ j).b.src = .gate h) :
    h < C.slots + q ∧ C.appRank q (C.colR q c) h < C.colR q c j := by
  have Plit_ok : ∀ r, 1 ≤ r → r ≤ q → (C.Plit J c r).src = .gate h →
      h < C.slots + q ∧ C.appRank q (C.colR q c) h < C.rank (c (r - 1)) + 1 := by
    intro r h1 h2 e
    unfold Plit at e
    by_cases hr : r ≤ 1
    · rw [if_pos hr] at e
      have := eL_lt e; have := eL_rank e
      have := hq.rank_le (show 0 ≤ r - 1 by omega) (by omega)
      rw [appRank_old (by assumption)]; omega
    · rw [if_neg hr] at e
      simp only [Src.gate.injEq] at e; subst e
      rw [show C.slots + r - 2 = C.slots + (r - 2) by omega, appRank_P hq (by omega),
        show r - 2 + 1 = r - 1 by omega]
      omega
  unfold colG at e
  by_cases hj1 : j + 1 < q
  · rw [if_pos hj1] at e
    rw [colR_lt hq hj1]
    rcases e with e | e
    · have h1 := Plit_ok (j + 1) (by omega) (by omega) e
      have h2 := hq.rank_lt j (j + 1) (by omega) hj1
      simp only [Nat.add_sub_cancel] at h1; omega
    · have := eL_lt e; have := eL_rank e
      rw [appRank_old (by assumption)]; omega
  · rw [if_neg hj1] at e
    rw [colR_N hj1]
    rcases e with e | e
    · cases e
    · exact Plit_ok q (by omega) (Nat.le_refl _) e

/-- Appending the collapse gates. -/
def colExt (C : DC) (J q : Nat) (c : Nat → Nat) (hq : C.IsChain q c) (κ : Bool) : DC :=
  C.append q (C.colG J q c κ) (C.colR q c)
    (fun j h hj e => colG_ok hq κ j h hj (Or.inl e))
    (fun j h hj e => colG_ok hq κ j h hj (Or.inr e))

/-- `e_0 ⊕ … ⊕ e_{r-1}`. -/
def esum (C : DC) (J : Nat) (c : Nat → Nat) (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | r + 1 => xor (esum C J c x r) (C.lv x (C.eL J c r))

theorem eL_old (r : Nat) : C.Old (C.eL J c r).src := fun _ e => eL_lt e

theorem colExt_gates_new (hq : C.IsChain q c) (κ : Bool) {j : Nat} (hj : j < q) :
    (C.colExt J q c hq κ).gates (C.slots + j) = C.colG J q c κ j := by
  unfold colExt; exact append_gates_new hj

theorem colExt_gates_old (hq : C.IsChain q c) (κ : Bool) {g : Nat} (hg : g < C.slots) :
    (C.colExt J q c hq κ).gates g = C.gates g := by
  unfold colExt; exact append_gates_old hg

theorem colExt_rank_old (hq : C.IsChain q c) (κ : Bool) {g : Nat} (hg : g < C.slots) :
    (C.colExt J q c hq κ).rank g = C.rank g := by
  unfold colExt; exact append_rank_old hg

theorem colExt_rank_new (hq : C.IsChain q c) (κ : Bool) {j : Nat} (hj : j < q) :
    (C.colExt J q c hq κ).rank (C.slots + j) = C.colR q c j := by
  unfold colExt; exact append_rank_new hj

theorem colExt_sv_old (hq : C.IsChain q c) (κ : Bool) (x : Nat → Bool) {u : Src} (hu : C.Old u) :
    (C.colExt J q c hq κ).sv x u = C.sv x u := by
  unfold colExt; exact sv_append_old x u hu

theorem colExt_dep_old (hq : C.IsChain q c) (κ : Bool) (s : Src) {u : Src} (hu : C.Old u) :
    (C.colExt J q c hq κ).dep s u = C.dep s u := by
  unfold colExt; exact dep_append_old s u hu

theorem colExt_slots (hq : C.IsChain q c) (κ : Bool) :
    (C.colExt J q c hq κ).slots = C.slots + q := rfl

theorem colExt_out (hq : C.IsChain q c) (κ : Bool) : (C.colExt J q c hq κ).out = C.out := rfl

theorem colExt_eval (hq : C.IsChain q c) (κ : Bool) (x : Nat → Bool) :
    (C.colExt J q c hq κ).eval x = C.eval x := by
  unfold colExt; exact eval_append x

/-- `P_r` computes the prefix xor. -/
theorem lv_Plit (hq : C.IsChain q c) (κ : Bool) (x : Nat → Bool) :
    ∀ r, 1 ≤ r → r ≤ q → (C.colExt J q c hq κ).lv x (C.Plit J c r) = C.esum J c x r
  | 0, h1, _ => absurd h1 (by omega)
  | 1, _, _ => by
    simp only [Plit, Nat.le_refl, ite_true, esum]
    unfold lv; rw [colExt_sv_old hq κ x (eL_old 0)]; simp
  | r + 2, _, h2 => by
    have ih := lv_Plit hq κ x (r + 1) (by omega) (by omega)
    simp only [Plit, show ¬ (r + 2 ≤ 1) by omega, ite_false]
    unfold lv
    simp only [Bool.false_xor]
    rw [show C.slots + (r + 2) - 2 = C.slots + r by omega, sv_gate, colExt_gates_new hq κ (by omega)]
    unfold colG; rw [if_pos (by omega)]
    simp only
    rw [ih]
    show xor (C.esum J c x (r + 1)) ((C.colExt J q c hq κ).lv x (C.eL J c (r + 1))) = _
    unfold lv; rw [colExt_sv_old hq κ x (eL_old _)]; rfl

/-- The chain computes `x_J ⊕ e_0 ⊕ … ⊕ e_r` up to a constant. -/
theorem CChain.chain_val (h : C.CChain A I J q c) :
    ∀ r, r < q → ∃ κ : Bool, ∀ x, C.sv x (.gate (c r)) = xor (xor (x J) (C.esum J c x (r + 1))) κ := by
  intro r hr
  induction r with
  | zero =>
    have hx := h.xor_c hr
    rcases otherLit_cases (h.chainIn_RN hr) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine ⟨xor (C.gates (c 0)).a.neg ((C.gates (c 0)).op false false), fun x => ?_⟩
      rw [sv_gate, hx]
      have ha : C.lv x (C.gates (c 0)).a = xor (C.gates (c 0)).a.neg (x J) := by
        unfold lv; rw [e1]; simp [chainIn]
      rw [ha, show (C.gates (c 0)).b = C.eL J c 0 from e2]
      show _ = xor (xor (x J) (xor false (C.lv x (C.eL J c 0)))) _
      generalize C.lv x (C.eL J c 0) = u
      generalize (C.gates (c 0)).a.neg = n
      generalize (C.gates (c 0)).op false false = o
      cases u <;> cases n <;> cases o <;> cases x J <;> rfl
    · refine ⟨xor (C.gates (c 0)).b.neg ((C.gates (c 0)).op false false), fun x => ?_⟩
      rw [sv_gate, hx]
      have hb : C.lv x (C.gates (c 0)).b = xor (C.gates (c 0)).b.neg (x J) := by
        unfold lv; rw [e1]; simp [chainIn]
      rw [hb, show (C.gates (c 0)).a = C.eL J c 0 from e2]
      show _ = xor (xor (x J) (xor false (C.lv x (C.eL J c 0)))) _
      generalize C.lv x (C.eL J c 0) = u
      generalize (C.gates (c 0)).b.neg = n
      generalize (C.gates (c 0)).op false false = o
      cases u <;> cases n <;> cases o <;> cases x J <;> rfl
  | succ r ih =>
    obtain ⟨κ, hκ⟩ := ih (by omega)
    have hx := h.xor_c hr
    rcases otherLit_cases (h.chainIn_RN hr) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine ⟨xor (C.gates (c (r + 1))).a.neg (xor κ ((C.gates (c (r + 1))).op false false)),
        fun x => ?_⟩
      rw [sv_gate, hx]
      have ha : C.lv x (C.gates (c (r + 1))).a = xor (C.gates (c (r + 1))).a.neg
          (xor (xor (x J) (C.esum J c x (r + 1))) κ) := by
        unfold lv; rw [e1]; simp only [chainIn, show r + 1 ≠ 0 by omega, ite_false,
          Nat.add_sub_cancel]; rw [hκ]
      rw [ha, show (C.gates (c (r + 1))).b = C.eL J c (r + 1) from e2]
      show _ = xor (xor (x J) (xor (C.esum J c x (r + 1)) (C.lv x (C.eL J c (r + 1))))) _
      generalize C.lv x (C.eL J c (r + 1)) = u
      generalize C.esum J c x (r + 1) = w
      generalize (C.gates (c (r + 1))).a.neg = n
      generalize (C.gates (c (r + 1))).op false false = o
      cases u <;> cases n <;> cases o <;> cases x J <;> cases w <;> cases κ <;> rfl
    · refine ⟨xor (C.gates (c (r + 1))).b.neg (xor κ ((C.gates (c (r + 1))).op false false)),
        fun x => ?_⟩
      rw [sv_gate, hx]
      have hb : C.lv x (C.gates (c (r + 1))).b = xor (C.gates (c (r + 1))).b.neg
          (xor (xor (x J) (C.esum J c x (r + 1))) κ) := by
        unfold lv; rw [e1]; simp only [chainIn, show r + 1 ≠ 0 by omega, ite_false,
          Nat.add_sub_cancel]; rw [hκ]
      rw [hb, show (C.gates (c (r + 1))).a = C.eL J c (r + 1) from e2]
      show _ = xor (xor (x J) (xor (C.esum J c x (r + 1)) (C.lv x (C.eL J c (r + 1))))) _
      generalize C.lv x (C.eL J c (r + 1)) = u
      generalize C.esum J c x (r + 1) = w
      generalize (C.gates (c (r + 1))).b.neg = n
      generalize (C.gates (c (r + 1))).op false false = o
      cases u <;> cases n <;> cases o <;> cases x J <;> cases w <;> cases κ <;> rfl

/-- `N` computes the same as the end of the chain (for the right constant `κ`). -/
theorem sv_N (hq : C.IsChain q c) {κ : Bool}
    (hκ : ∀ x, C.sv x (.gate (c (q - 1))) = xor (xor (x J) (C.esum J c x (q - 1 + 1))) κ)
    (x : Nat → Bool) :
    (C.colExt J q c hq κ).sv x (.gate (C.slots + (q - 1))) =
      (C.colExt J q c hq κ).sv x (.gate (c (q - 1))) := by
  have hpos := hq.pos
  have hold : (C.colExt J q c hq κ).sv x (.gate (c (q - 1))) = C.sv x (.gate (c (q - 1))) :=
    colExt_sv_old hq κ x (fun h e => by cases e; exact C.reach_lt (hq.reach _ (by omega)))
  rw [hold, hκ, sv_gate, colExt_gates_new hq κ (by omega)]
  unfold colG; rw [if_neg (by omega)]
  simp only
  rw [lv_Plit hq κ x q (by omega) (Nat.le_refl _), show q - 1 + 1 = q by omega]
  simp [lv]

/-- The end of the chain does not lie below any collapse gate. -/
theorem colExt_dep_end (hq : C.IsChain q c) (κ : Bool) :
    ∀ r, 1 ≤ r → r ≤ q →
      (C.colExt J q c hq κ).dep (.gate (c (q - 1))) (C.Plit J c r).src = false := by
  have hpos := hq.pos
  have hlt : c (q - 1) < C.slots := C.reach_lt (hq.reach _ (by omega))
  have eLf : ∀ r, r < q →
      (C.colExt J q c hq κ).dep (.gate (c (q - 1))) (C.eL J c r).src = false := by
    intro r hr
    rw [colExt_dep_old hq κ _ (eL_old r)]
    apply dep_false_of_srk_lt
    have h1 := (otherLit_RN (C := C) (g := c r) (chainIn J c r)).srk_lt
    have h2 := hq.rank_le (show r ≤ q - 1 by omega) (by omega)
    unfold eL
    generalize C.srk (otherLit (C.gates (c r)) (chainIn J c r)).src = z at h1 ⊢
    simp only [srk] at h1 ⊢; omega
  intro r h1 h2
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases r0 : r = 0
    · subst r0; simp only [Plit, Nat.le_refl, ite_true]; exact eLf 0 (by omega)
    · simp only [Plit, show ¬ (r + 1 ≤ 1) by omega, ite_false]
      rw [show C.slots + (r + 1) - 2 = C.slots + (r - 1) by omega, dep_gate,
        colExt_gates_new hq κ (by omega)]
      unfold colG; rw [if_pos (by omega)]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨fun e => by simp at e; omega, ?_⟩, ?_⟩
      · rw [show r - 1 + 1 = r by omega]; exact ih (by omega) (by omega)
      · rw [show r - 1 + 1 = r by omega]; exact eLf r (by omega)

theorem colExt_dep_N (hq : C.IsChain q c) (κ : Bool) :
    (C.colExt J q c hq κ).dep (.gate (c (q - 1))) (.gate (C.slots + (q - 1))) = false := by
  have hpos := hq.pos
  have hlt : c (q - 1) < C.slots := C.reach_lt (hq.reach _ (by omega))
  rw [dep_gate, colExt_gates_new hq κ (by omega)]
  unfold colG; rw [if_neg (by omega)]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨fun e => by simp at e; omega, by rw [dep_var]; simp⟩, ?_⟩
  exact colExt_dep_end hq κ q (by omega) (Nat.le_refl _)

/-- The collapsed circuit. -/
def collapse (C : DC) (J q : Nat) (c : Nat → Nat) (hq : C.IsChain q c) (κ : Bool) : DC :=
  (C.colExt J q c hq κ).replace (.gate (c (q - 1))) ⟨.gate (C.slots + (q - 1)), false⟩
    (colExt_dep_N hq κ) (by intro h e; cases e; have := hq.pos; rw [colExt_slots]; omega)

theorem collapse_eval (hq : C.IsChain q c) {κ : Bool}
    (hκ : ∀ x, C.sv x (.gate (c (q - 1))) = xor (xor (x J) (C.esum J c x (q - 1 + 1))) κ)
    (x : Nat → Bool) : (C.collapse J q c hq κ).eval x = C.eval x := by
  unfold collapse
  rw [eval_replace_gate (fun y => by rw [← sv_N hq hκ y]; simp [lv]) x, colExt_eval]

end DC

end MetaComplexity.Stockmeyer
