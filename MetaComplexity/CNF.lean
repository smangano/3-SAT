/-!
# CNF formulas over an arbitrary variable type

Literals may also be Boolean constants, which keeps the encoding in `MetaComplexity.Encoding`
uniform; `CNF.simplify` removes them, and `CNF.eval_simplify` shows this changes nothing.
-/

namespace MetaComplexity

/-- A literal: `var v b` holds when variable `v` has value `b`; `const b` is the constant `b`. -/
inductive Lit (V : Type) where
  | var (v : V) (b : Bool)
  | const (b : Bool)
  deriving Repr, DecidableEq

namespace Lit

variable {V : Type}

def eval (σ : V → Bool) : Lit V → Bool
  | var v b => σ v == b
  | const b => b

def neg : Lit V → Lit V
  | var v b => var v (!b)
  | const b => const (!b)

@[simp] theorem eval_var (σ : V → Bool) (v : V) (b : Bool) : (var v b).eval σ = (σ v == b) := rfl
@[simp] theorem eval_const (σ : V → Bool) (b : Bool) : (const b : Lit V).eval σ = b := rfl

@[simp] theorem eval_neg (σ : V → Bool) (l : Lit V) : l.neg.eval σ = !l.eval σ := by
  cases l with
  | var v b => cases h : σ v <;> cases b <;> simp [neg, eval, h]
  | const b => rfl

end Lit

abbrev Clause (V : Type) := List (Lit V)
abbrev CNF (V : Type) := List (Clause V)

namespace CNF

variable {V : Type}

/-- A CNF holds under `σ` when every clause has a true literal. -/
def Holds (σ : V → Bool) (F : CNF V) : Prop := ∀ c ∈ F, ∃ l ∈ c, l.eval σ = true

def Satisfiable (F : CNF V) : Prop := ∃ σ : V → Bool, Holds σ F

@[simp] theorem holds_append (σ : V → Bool) (F G : CNF V) :
    Holds σ (F ++ G) ↔ Holds σ F ∧ Holds σ G := by
  simp only [Holds, List.mem_append]
  constructor
  · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc)
    · exact h1 c hc
    · exact h2 c hc

/-! ### Removing constants -/

/-- `none` if the clause contains a true constant (so it always holds); otherwise the clause with
its false constants dropped. -/
def simplifyClause : Clause V → Option (Clause V)
  | [] => some []
  | .const true :: _ => none
  | .const false :: c => simplifyClause c
  | .var v b :: c => (simplifyClause c).map (.var v b :: ·)

/-- Drop every clause that contains a true constant, and every false constant. -/
def simplify (F : CNF V) : CNF V := F.filterMap simplifyClause

theorem simplifyClause_none {c : Clause V} (h : simplifyClause c = none) (σ : V → Bool) :
    ∃ l ∈ c, l.eval σ = true := by
  induction c with
  | nil => simp [simplifyClause] at h
  | cons l c ih =>
    match l, h with
    | .const true, _ => exact ⟨_, List.mem_cons_self .., rfl⟩
    | .const false, h =>
      obtain ⟨l', hl', he⟩ := ih h
      exact ⟨l', List.mem_cons_of_mem _ hl', he⟩
    | .var v b, h =>
      simp only [simplifyClause, Option.map_eq_none_iff] at h
      obtain ⟨l', hl', he⟩ := ih h
      exact ⟨l', List.mem_cons_of_mem _ hl', he⟩

theorem simplifyClause_some {c d : Clause V} (h : simplifyClause c = some d) (σ : V → Bool) :
    (∃ l ∈ c, l.eval σ = true) ↔ ∃ l ∈ d, l.eval σ = true := by
  induction c generalizing d with
  | nil => simp [simplifyClause] at h; subst h; rfl
  | cons l c ih =>
    match l, h with
    | .const true, h => simp [simplifyClause] at h
    | .const false, h =>
      rw [← ih h]
      simp
    | .var v b, h =>
      simp only [simplifyClause, Option.map_eq_some_iff] at h
      obtain ⟨d', hd', rfl⟩ := h
      simp [ih hd']

theorem holds_simplify (σ : V → Bool) (F : CNF V) : Holds σ (simplify F) ↔ Holds σ F := by
  simp only [Holds, simplify, List.mem_filterMap]
  constructor
  · intro h c hc
    cases hs : simplifyClause c with
    | none => exact simplifyClause_none hs σ
    | some d => exact (simplifyClause_some hs σ).2 (h d ⟨c, hc, hs⟩)
  · rintro h d ⟨c, hc, hs⟩
    exact (simplifyClause_some hs σ).1 (h c hc)

/-- Every literal left after `simplify` is a variable literal. -/
theorem simplifyClause_vars {c d : Clause V} (h : simplifyClause c = some d) :
    ∀ l ∈ d, ∃ v b, l = .var v b := by
  induction c generalizing d with
  | nil => simp [simplifyClause] at h; subst h; simp
  | cons l c ih =>
    match l, h with
    | .const true, h => simp [simplifyClause] at h
    | .const false, h => exact ih h
    | .var v b, h =>
      simp only [simplifyClause, Option.map_eq_some_iff] at h
      obtain ⟨d', hd', rfl⟩ := h
      intro l hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact ⟨v, b, rfl⟩
      · exact ih hd' l hl

theorem satisfiable_simplify (F : CNF V) : Satisfiable (simplify F) ↔ Satisfiable F := by
  simp only [Satisfiable, holds_simplify]

end CNF

end MetaComplexity
