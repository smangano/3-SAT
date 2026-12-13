import MetaComplexity.Encoding

/-!
# MCSP and its reduction to SAT

`MCSP n f s` holds when the `n`-input function with truth table `f` has a fan-in-2 circuit with
at most `s` gates, the output being any node (so projections have size `0`).

The main theorem, `mcsp_iff_satisfiable_encode`, says that for `n ≥ 2` and `s ≥ 1`

  `MCSP n f s ↔ CNF.Satisfiable (encode n s f)`.

The step from an arbitrary circuit to the normal form that the encoding describes
(`Circuit.normalize`) keeps the gate count: each gate is rewired to read two distinct nodes in
increasing order, gates after the output are dropped, and copy gates are appended until there
are exactly `s` gates with the output on the last one. Both rewiring a gate that reads one node
twice and adding a copy gate need a second node to read, hence `n ≥ 2`.
-/

namespace MetaComplexity

/-- The Minimum Circuit Size Problem, as a predicate: `f` (a truth table on `n` inputs) has a
circuit with at most `s` fan-in-2 gates over the full binary basis. -/
def MCSP (n : Nat) (f : Nat → Bool) (s : Nat) : Prop :=
  ∃ s' ≤ s, ∃ C : Circuit n s', ∃ o < n + s', ∀ t < 2 ^ n, C.node (bits t) o = f t

/-! ### Rewiring a single gate -/

/-- Rewire a gate to read two distinct nodes in increasing order, computing the same value. -/
def normGate (g : Gate) : Gate :=
  if g.left < g.right then g
  else if g.right < g.left then ⟨g.right, g.left, fun a b => g.op b a⟩
  else if g.left = 0 then ⟨0, 1, fun a _ => g.op a a⟩
  else ⟨0, g.left, fun _ b => g.op b b⟩

theorem normGate_lt (g : Gate) : (normGate g).left < (normGate g).right := by
  unfold normGate
  repeat' split
  all_goals first | assumption | (dsimp only; omega) | omega

theorem normGate_wf (g : Gate) {m : Nat} (hm : 2 ≤ m) (hl : g.left < m) (hr : g.right < m) :
    (normGate g).left < m ∧ (normGate g).right < m := by
  unfold normGate
  repeat' split
  all_goals first | exact ⟨hl, hr⟩ | (dsimp only; omega) | omega

theorem normGate_eval (g : Gate) (v : Nat → Bool) :
    (normGate g).op (v (normGate g).left) (v (normGate g).right) = g.op (v g.left) (v g.right) := by
  unfold normGate
  repeat' split
  all_goals first | rfl | (dsimp only; congr 1 <;> congr 1 <;> omega) | (dsimp only; rw [← ‹g.left = g.right›]; simp_all)

/-! ### Normalizing a circuit -/

namespace Circuit

variable {n s' : Nat}

/-- Number of gates kept: those up to and including the output node `o`. -/
def keep (n o : Nat) : Nat := if o < n then 0 else o - n + 1

theorem keep_le {o : Nat} (ho : o < n + s') : keep n o ≤ s' := by
  unfold keep; split <;> omega

theorem lt_keep {o : Nat} : o < n + keep n o := by
  unfold keep; split <;> omega

/-- Gate `i` of the normalized circuit: a rewired original gate before the output, then copy
gates that pass the output value along. -/
def normGates (C : Circuit n s') (o s : Nat) (i : Fin s) : Gate :=
  if h : i.val < keep n o ∧ i.val < s' then normGate (C.gates ⟨i.val, h.2⟩)
  else normGate ⟨if i.val = keep n o then o else n + i.val - 1,
    if i.val = keep n o then o else n + i.val - 1, fun a _ => a⟩

/-- The normal circuit with exactly `s` gates whose last gate computes node `o` of `C`. -/
def normalize (C : Circuit n s') (o s : Nat) (hn : 2 ≤ n) (ho : o < n + s') : Circuit n s where
  gates := C.normGates o s
  wf i := by
    unfold normGates
    split
    · rename_i h
      have := C.wf ⟨i.val, h.2⟩
      exact normGate_wf _ (by omega) this.1 this.2
    · have := keep_le (n := n) ho
      have : o < n + keep n o := lt_keep
      apply normGate_wf _ (by omega) <;> dsimp only <;> split <;> omega

theorem normalize_normal (C : Circuit n s') (o s : Nat) (hn : 2 ≤ n) (ho : o < n + s') :
    (C.normalize o s hn ho).Normal := fun _ => by
  simp only [normalize, normGates]
  split <;> exact normGate_lt _

theorem normalize_gates (C : Circuit n s') (o s : Nat) (hn : 2 ≤ n) (ho : o < n + s')
    (i : Fin s) : (C.normalize o s hn ho).gates i = C.normGates o s i := rfl

theorem normalize_node (C : Circuit n s') (o s : Nat) (hn : 2 ≤ n) (ho : o < n + s')
    (x : Nat → Bool) :
    ∀ m, m < n + s → (C.normalize o s hn ho).node x m =
      if m < n + keep n o then C.node x m else C.node x o := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hk := keep_le (n := n) ho
    have hok : o < n + keep n o := lt_keep
    by_cases hmn : m < n
    · rw [node_of_lt _ _ hmn, node_of_lt _ _ hmn]; simp [show m < n + keep n o by omega]
    obtain ⟨i, rfl⟩ : ∃ i, m = n + i := ⟨m - n, by omega⟩
    have hi : i < s := by omega
    rw [node_gate _ _ ⟨i, hi⟩]
    have hwf := (C.normalize o s hn ho).wf ⟨i, hi⟩
    rw [normalize_gates] at hwf ⊢
    simp only at hwf ⊢
    by_cases hik : i < keep n o
    · have hi' : i < s' := by omega
      have hg : C.normGates o s ⟨i, hi⟩ = normGate (C.gates ⟨i, hi'⟩) := by
        simp [normGates, hik, hi']
      rw [hg] at hwf ⊢
      rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      simp only [show (normGate (C.gates ⟨i, hi'⟩)).left < n + keep n o by omega,
        show (normGate (C.gates ⟨i, hi'⟩)).right < n + keep n o by omega, hik, ite_true,
        Nat.add_lt_add_iff_left]
      rw [normGate_eval _ (C.node x), ← node_gate C x ⟨i, hi'⟩]
    · have hg : C.normGates o s ⟨i, hi⟩ = normGate ⟨if i = keep n o then o else n + i - 1,
          if i = keep n o then o else n + i - 1, fun a _ => a⟩ := by
        simp [normGates, hik]
      rw [hg] at hwf ⊢
      rw [normGate_eval _ ((C.normalize o s hn ho).node x)]
      simp only [hik, Nat.add_lt_add_iff_left, ite_false]
      split
      · rw [ih _ (by omega) (by omega)]; simp [hok]
      · rw [ih _ (by omega) (by omega)]; simp [show ¬ n + i - 1 < n + keep n o by omega]

end Circuit

/-! ### Main theorem -/

/-- **MCSP reduces to SAT.** For `n ≥ 2` inputs and a size bound `s ≥ 1`, the function with
truth table `f` has a circuit with at most `s` gates if and only if the CNF `encode n s f` is
satisfiable. -/
theorem mcsp_iff_satisfiable_encode {n s : Nat} (hn : 2 ≤ n) (hs : 1 ≤ s) (f : Nat → Bool) :
    MCSP n f s ↔ CNF.Satisfiable (encode n s f) := by
  rw [encode_satisfiable_iff n s hs]
  constructor
  · rintro ⟨s', hs', C, o, ho, hC⟩
    refine ⟨C.normalize o s hn ho, C.normalize_normal o s hn ho, fun t ht => ?_⟩
    rw [Circuit.normalize_node _ _ _ hn ho _ _ (by omega)]
    split
    · rename_i h
      have hk := Circuit.keep_le (n := n) ho
      have : o < n + Circuit.keep n o := Circuit.lt_keep
      -- the last gate is node `o` itself, so it is kept
      have : n + s - 1 = o := by unfold Circuit.keep at *; split at * <;> omega
      rw [this, hC t ht]
    · exact hC t ht
  · rintro ⟨C, -, hC⟩
    exact ⟨s, Nat.le_refl s, C, n + s - 1, by omega, hC⟩

end MetaComplexity
