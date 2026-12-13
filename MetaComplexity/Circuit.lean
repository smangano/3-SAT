/-!
# Boolean circuits over the full binary basis

A circuit on `n` inputs with `s` gates has nodes `0, …, n + s - 1`. Nodes `0, …, n - 1` are the
inputs; node `n + i` is gate `i`. Every gate applies an arbitrary binary Boolean function `op`
to two earlier nodes, so the circuit is acyclic by construction. This is the circuit model of
Kojevnikov, Kulikov and Yaroslavtsev (*Finding efficient circuits using SAT-solvers*, SAT 2009)
and of the exact circuit-size literature: size counts fan-in-2 gates of any type, and negations
are free (they are absorbed into `op`).

The output of a circuit with `s ≥ 1` gates is its last gate, node `n + s - 1`.

Inputs are given as `x : Nat → Bool` (only `x 0, …, x (n-1)` matter); row `t` of a truth table
is the input `bits t = fun j => t.testBit j`, for `t < 2 ^ n`.
-/

namespace MetaComplexity

/-- A fan-in-2 gate: an arbitrary binary Boolean function applied to two node indices. -/
structure Gate where
  left : Nat
  right : Nat
  op : Bool → Bool → Bool

/-- A circuit with `n` inputs and `s` gates. Gate `i` reads two earlier nodes (possibly the same
one, in either order). -/
structure Circuit (n s : Nat) where
  gates : Fin s → Gate
  wf : ∀ i : Fin s, (gates i).left < n + i.val ∧ (gates i).right < n + i.val

namespace Circuit

variable {n s : Nat}

/-- The value of node `m` on input `x`. Nodes past the last gate evaluate to `false`. -/
def node (C : Circuit n s) (x : Nat → Bool) (m : Nat) : Bool :=
  if _h : m < n then x m
  else if h' : m - n < s then
    (C.gates ⟨m - n, h'⟩).op (C.node x (C.gates ⟨m - n, h'⟩).left)
      (C.node x (C.gates ⟨m - n, h'⟩).right)
  else false
termination_by m
decreasing_by
  all_goals have := C.wf ⟨m - n, h'⟩
  all_goals simp only at this
  all_goals omega

theorem node_of_lt (C : Circuit n s) (x : Nat → Bool) {m : Nat} (h : m < n) :
    C.node x m = x m := by
  rw [node]; simp [h]

theorem node_gate (C : Circuit n s) (x : Nat → Bool) (i : Fin s) :
    C.node x (n + i.val) =
      (C.gates i).op (C.node x (C.gates i).left) (C.node x (C.gates i).right) := by
  rw [node]
  have h1 : ¬ n + i.val < n := by omega
  have h2 : n + i.val - n < s := by omega
  simp only [h1, h2, dite_false, dite_true]
  have : (⟨n + i.val - n, h2⟩ : Fin s) = i := Fin.ext (by simp)
  rw [this]

/-- A circuit is *normal* if every gate reads two distinct nodes, the smaller one first. The
SAT encoding describes normal circuits; `MetaComplexity.MCSP` shows that normality and fixing
the output to the last gate cost no generality once `n ≥ 2`. -/
def Normal (C : Circuit n s) : Prop := ∀ i, (C.gates i).left < (C.gates i).right

end Circuit

/-- Row `t` of a truth table, as an input assignment. -/
def bits (t : Nat) : Nat → Bool := fun j => t.testBit j

/-- A circuit with `s ≥ 1` gates computes the `n`-input function with truth table `f`
(row `t` is `f t`, for `t < 2 ^ n`) if its last gate agrees with `f` on every row. -/
def Circuit.Computes {n s : Nat} (C : Circuit n s) (f : Nat → Bool) : Prop :=
  ∀ t, t < 2 ^ n → C.node (bits t) (n + s - 1) = f t

end MetaComplexity
