import MetaComplexity.Stockmeyer.Replace

/-!
# Symmetric functions on a set of variables, and circuits that read only those variables
-/

namespace MetaComplexity.Stockmeyer

/-- The number of variables of `V` that are true in `x`. -/
def wt : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | k :: V, x => (if x k then 1 else 0) + wt V x

theorem wt_congr {V : List Nat} {x y : Nat → Bool} (h : ∀ k ∈ V, x k = y k) : wt V x = wt V y := by
  induction V with
  | nil => rfl
  | cons k V ih =>
      simp only [wt]
      rw [h k (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem wt_le_length (V : List Nat) (x : Nat → Bool) : wt V x ≤ V.length := by
  induction V with
  | nil => simp [wt]
  | cons k V ih => simp only [wt, List.length_cons]; split <;> omega

namespace DC

variable (C : DC)

/-- Every variable a reachable gate (or the output) reads is in `V`. -/
def Over (V : List Nat) : Prop :=
  (∀ k, C.out.src = .var k → k ∈ V) ∧
  ∀ g, C.Reach g → (∀ k, (C.gates g).a.src = .var k → k ∈ V) ∧
    (∀ k, (C.gates g).b.src = .var k → k ∈ V)

/-- `C` computes the symmetric function with value vector `v`, offset `t`, on the variables `V`. -/
def Computes (V : List Nat) (v : Nat → Bool) (t : Nat) : Prop :=
  ∀ x, C.eval x = v (t + wt V x)

/-- Nodes of smaller rank do not depend on a gate. -/
theorem dep_false_of_srk_lt {g : Nat} : ∀ u, C.srk u < C.srk (.gate g) → C.dep (.gate g) u = false
  | u, hu => by
    match u with
    | .var j => rw [dep_var]; simp
    | .const c => rw [dep_const]; simp
    | .gate h =>
        rw [dep_gate]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Src.gate.injEq]
        refine ⟨⟨fun e => by subst e; omega, ?_⟩, ?_⟩
        · exact dep_false_of_srk_lt _ (Nat.lt_trans (C.srk_a h) hu)
        · exact dep_false_of_srk_lt _ (Nat.lt_trans (C.srk_b h) hu)
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a h
  · exact C.srk_b h

theorem dep_a_false (g : Nat) : C.dep (.gate g) (C.gates g).a.src = false :=
  C.dep_false_of_srk_lt _ (C.srk_a g)

theorem dep_b_false (g : Nat) : C.dep (.gate g) (C.gates g).b.src = false :=
  C.dep_false_of_srk_lt _ (C.srk_b g)

/-- Whatever a reachable gate reads is reachable. -/
theorem reach_of_dep {g h : Nat} (hg : C.Reach g) (hd : C.dep (.gate h) (.gate g) = true) :
    C.Reach h :=
  C.dep_trans hd _ hg

theorem reach_a {g h : Nat} (hg : C.Reach g) (hh : C.dep (.gate h) (C.gates g).a.src = true) :
    C.Reach h := C.reach_of_dep hg (C.dep_a hh)

theorem reach_b {g h : Nat} (hg : C.Reach g) (hh : C.dep (.gate h) (C.gates g).b.src = true) :
    C.Reach h := C.reach_of_dep hg (C.dep_b hh)

/-- The output ignores variables it does not depend on. -/
theorem eval_congr_var {k : Nat} (hk : C.dep (.var k) C.out.src = false) {x y : Nat → Bool}
    (hxy : ∀ j, j ≠ k → x j = y j) : C.eval x = C.eval y := by
  unfold eval lv; rw [C.sv_congr_var hxy _ hk]

/-- If no reachable gate (nor the output) reads `x_k`, the output does not depend on it. -/
theorem dep_var_false_of_unread {k : Nat} (hout : C.out.src ≠ .var k)
    (hg : ∀ g, C.Reach g → (C.gates g).a.src ≠ .var k ∧ (C.gates g).b.src ≠ .var k) :
    C.dep (.var k) C.out.src = false := by
  suffices H : ∀ u, (u = C.out.src ∨ ∃ g, C.Reach g ∧ u = .gate g) → u ≠ .var k →
      C.dep (.var k) u = false from H _ (Or.inl rfl) hout
  intro u
  induction u using (measure C.srk).wf.induction with
  | h u ih =>
    intro hu hne
    match u, hu, hne with
    | .var j, _, hne => rw [dep_var]; simpa using hne
    | .const c, _, _ => rw [dep_const]; simp
    | .gate g, hu, hne =>
        have hr : C.Reach g := by
          rcases hu with hu | ⟨g', hg', e⟩
          · unfold Reach; rw [← hu]; exact C.dep_self _
          · cases e; exact hg'
        rw [dep_gate]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨⟨by simp, ?_⟩, ?_⟩
        · cases ha : (C.gates g).a.src with
          | var j => rw [dep_var]; have := (hg g hr).1; rw [ha] at this; simpa using this
          | const c => rw [dep_const]; simp
          | gate h =>
              apply ih (.gate h) (by have := C.srk_a g; rw [ha] at this; exact this)
              · exact Or.inr ⟨h, C.reach_a hr (by rw [ha]; exact C.dep_self _), rfl⟩
              · simp
        · cases ha : (C.gates g).b.src with
          | var j => rw [dep_var]; have := (hg g hr).2; rw [ha] at this; simpa using this
          | const c => rw [dep_const]; simp
          | gate h =>
              apply ih (.gate h) (by have := C.srk_b g; rw [ha] at this; exact this)
              · exact Or.inr ⟨h, C.reach_b hr (by rw [ha]; exact C.dep_self _), rfl⟩
              · simp

end DC

end MetaComplexity.Stockmeyer
