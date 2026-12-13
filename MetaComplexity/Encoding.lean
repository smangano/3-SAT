import MetaComplexity.Circuit
import MetaComplexity.CNF

/-!
# MCSP as SAT: the circuit-existence CNF

`encode n s f` is a CNF that is satisfiable exactly when some circuit with `n` inputs and
`s ≥ 1` gates computes the `n`-input function with truth table `f`
(`MetaComplexity.encode_satisfiable_iff`). This is the encoding of Kojevnikov, Kulikov and
Yaroslavtsev (SAT 2009), used by Kulikov and others to find exact circuit sizes.

Variables (`EncVar`):
* `val i t`: the value of gate `i` on row `t`;
* `op i a b`: the value of gate `i`'s binary function on `(a, b)`;
* `sel i j k`: gate `i` reads nodes `j < k`.

Clauses:
1. every gate `i` selects some pair `j < k < n + i`;
2. if gate `i` selects `(j, k)`, nodes `j` and `k` take values `a` and `b` on row `t`, and gate
   `i` takes value `c` on row `t`, then `op i a b = c`;
3. the last gate takes value `f t` on every row `t < 2 ^ n`.

Input nodes have known values on each row, so their literals are constants; `CNF.simplify`
removes them. The formula has `O(s (n + s)² 2ⁿ)` clauses of width at most 5: polynomial in the
truth-table length `2ⁿ` for every `s ≤ 2ⁿ`.
-/

namespace MetaComplexity

inductive EncVar where
  | val (i t : Nat)
  | op (i : Nat) (a b : Bool)
  | sel (i j k : Nat)
  deriving Repr, DecidableEq, Hashable

/-- All pairs `(j, k)` with `j < k < m`. -/
def pairs (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun k => (List.range k).map fun j => (j, k)

theorem mem_pairs {m : Nat} {p : Nat × Nat} : p ∈ pairs m ↔ p.1 < p.2 ∧ p.2 < m := by
  obtain ⟨j, k⟩ := p
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', j', hj', rfl, rfl⟩; exact ⟨hj', hk'⟩
  · rintro ⟨hj, hk⟩; exact ⟨k, hk, j, hj, rfl, rfl⟩

/-- The literal "node `m` has value `a` on row `t`": a constant for an input node, the variable
`val (m - n) t` for a gate node. -/
def nodeIs (n t m : Nat) (a : Bool) : Lit EncVar :=
  if m < n then .const (t.testBit m == a) else .var (.val (m - n) t) a

/-- Value of node `m` on row `t` under an assignment: the input bit, or the gate variable. -/
def nodeVal (σ : EncVar → Bool) (n t m : Nat) : Bool :=
  if m < n then t.testBit m else σ (.val (m - n) t)

theorem eval_nodeIs (σ : EncVar → Bool) (n t m : Nat) (a : Bool) :
    (nodeIs n t m a).eval σ = (nodeVal σ n t m == a) := by
  unfold nodeIs nodeVal
  split <;> simp

def bools : List Bool := [false, true]

theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> simp [bools]

/-- Clause 1 for gate `i`: some input pair is selected. -/
def selClause (n i : Nat) : Clause EncVar :=
  (pairs (n + i)).map fun p => .var (.sel i p.1 p.2) true

/-- Clause 2 for gate `i`, pair `(j, k)`, row `t` and values `a, b, c`. -/
def gateClause (n i j k t : Nat) (a b c : Bool) : Clause EncVar :=
  [.var (.sel i j k) false, (nodeIs n t j a).neg, (nodeIs n t k b).neg,
    .var (.val i t) (!c), .var (.op i a b) c]

def selClauses (n s : Nat) : CNF EncVar :=
  (List.range s).map (selClause n)

def gateClauses (n s : Nat) : CNF EncVar :=
  (List.range s).flatMap fun i => (pairs (n + i)).flatMap fun p =>
    (List.range (2 ^ n)).flatMap fun t => bools.flatMap fun a => bools.flatMap fun b =>
      bools.map fun c => gateClause n i p.1 p.2 t a b c

def outClauses (n s : Nat) (f : Nat → Bool) : CNF EncVar :=
  (List.range (2 ^ n)).map fun t => [.var (.val (s - 1) t) (f t)]

/-- The CNF "some circuit with `n` inputs and `s` gates computes `f`", before simplification. -/
def encodeRaw (n s : Nat) (f : Nat → Bool) : CNF EncVar :=
  selClauses n s ++ gateClauses n s ++ outClauses n s f

/-- The CNF "some circuit with `n` inputs and `s` gates computes `f`", constants removed. -/
def encode (n s : Nat) (f : Nat → Bool) : CNF EncVar :=
  CNF.simplify (encodeRaw n s f)

/-! ### Unfolding `Holds` for each clause family -/

theorem holds_selClauses (σ : EncVar → Bool) (n s : Nat) :
    CNF.Holds σ (selClauses n s) ↔
      ∀ i < s, ∃ j k, j < k ∧ k < n + i ∧ σ (.sel i j k) = true := by
  simp only [CNF.Holds, selClauses, selClause, List.mem_map, List.mem_range]
  constructor
  · intro h i hi
    obtain ⟨l, hl, he⟩ := h _ ⟨i, hi, rfl⟩
    rw [List.mem_map] at hl
    obtain ⟨⟨j, k⟩, hp, rfl⟩ := hl
    rw [mem_pairs] at hp
    exact ⟨j, k, hp.1, hp.2, by simpa using he⟩
  · rintro h c ⟨i, hi, rfl⟩
    obtain ⟨j, k, hjk, hk, he⟩ := h i hi
    exact ⟨_, List.mem_map.2 ⟨(j, k), mem_pairs.2 ⟨hjk, hk⟩, rfl⟩, by simpa using he⟩

/-- A gate clause, read as an implication. -/
theorem gateClause_holds_iff (σ : EncVar → Bool) (n i j k t : Nat) (a b c : Bool) :
    (∃ l ∈ gateClause n i j k t a b c, l.eval σ = true) ↔
      (σ (.sel i j k) = true → nodeVal σ n t j = a → nodeVal σ n t k = b →
        σ (.val i t) = c → σ (.op i a b) = c) := by
  simp only [gateClause, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp,
    exists_eq_left, Lit.eval_neg, eval_nodeIs, Lit.eval_var]
  cases σ (.sel i j k) <;> cases nodeVal σ n t j <;> cases nodeVal σ n t k <;>
    cases σ (.val i t) <;> cases σ (.op i a b) <;> cases a <;> cases b <;> cases c <;> simp

theorem holds_gateClauses (σ : EncVar → Bool) (n s : Nat) :
    CNF.Holds σ (gateClauses n s) ↔
      ∀ i < s, ∀ j k, j < k → k < n + i → ∀ t < 2 ^ n, σ (.sel i j k) = true →
        σ (.op i (nodeVal σ n t j) (nodeVal σ n t k)) = σ (.val i t) := by
  simp only [CNF.Holds, gateClauses, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · intro h i hi j k hjk hk t ht hs
    have := h _ ⟨i, hi, (j, k), mem_pairs.2 ⟨hjk, hk⟩, t, ht, _, mem_bools (nodeVal σ n t j),
      _, mem_bools (nodeVal σ n t k), σ (.val i t), mem_bools _, rfl⟩
    exact (gateClause_holds_iff σ n i j k t _ _ _).1 this hs rfl rfl rfl
  · rintro h c ⟨i, hi, ⟨j, k⟩, hp, t, ht, a, -, b, -, c', -, rfl⟩
    rw [mem_pairs] at hp
    rw [gateClause_holds_iff]
    rintro hs rfl rfl rfl
    exact h i hi j k hp.1 hp.2 t ht hs

theorem holds_outClauses (σ : EncVar → Bool) (n s : Nat) (f : Nat → Bool) :
    CNF.Holds σ (outClauses n s f) ↔ ∀ t < 2 ^ n, σ (.val (s - 1) t) = f t := by
  simp only [CNF.Holds, outClauses, List.mem_map, List.mem_range]
  constructor
  · intro h t ht
    obtain ⟨l, hl, he⟩ := h _ ⟨t, ht, rfl⟩
    simp only [List.mem_singleton] at hl
    subst hl
    simpa using he
  · rintro h c ⟨t, ht, rfl⟩
    exact ⟨_, List.mem_singleton_self _, by simp [h t ht]⟩

/-! ### Satisfying assignment ⇒ circuit -/

section Decode

variable {n s : Nat} {f : Nat → Bool} (σ : EncVar → Bool)

theorem exists_sel (hsel : ∀ i < s, ∃ j k, j < k ∧ k < n + i ∧ σ (.sel i j k) = true)
    (i : Fin s) : ∃ p : Nat × Nat, p.1 < p.2 ∧ p.2 < n + i.val ∧ σ (.sel i p.1 p.2) = true :=
  let ⟨j, k, h⟩ := hsel i i.isLt
  ⟨(j, k), h⟩

/-- The circuit read off a satisfying assignment: gate `i` reads a selected pair and applies the
function given by the `op` variables. -/
noncomputable def decode (hsel : ∀ i < s, ∃ j k, j < k ∧ k < n + i ∧ σ (.sel i j k) = true) :
    Circuit n s where
  gates i :=
    let p := Classical.choose (exists_sel σ hsel i)
    { left := p.1, right := p.2, op := fun a b => σ (.op i a b) }
  wf i := by
    have h := Classical.choose_spec (exists_sel σ hsel i)
    exact ⟨Nat.lt_trans h.1 h.2.1, h.2.1⟩

theorem decode_normal (hsel : ∀ i < s, ∃ j k, j < k ∧ k < n + i ∧ σ (.sel i j k) = true) :
    (decode σ hsel).Normal := fun i =>
  (Classical.choose_spec (exists_sel σ hsel i)).1

theorem decode_node (hsel : ∀ i < s, ∃ j k, j < k ∧ k < n + i ∧ σ (.sel i j k) = true)
    (hgate : ∀ i < s, ∀ j k, j < k → k < n + i → ∀ t < 2 ^ n, σ (.sel i j k) = true →
        σ (.op i (nodeVal σ n t j) (nodeVal σ n t k)) = σ (.val i t))
    {t : Nat} (ht : t < 2 ^ n) :
    ∀ m, m < n + s → (decode σ hsel).node (bits t) m = nodeVal σ n t m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hmn : m < n
    · rw [Circuit.node_of_lt _ _ hmn, nodeVal]; simp [hmn, bits]
    · obtain ⟨i, rfl⟩ : ∃ i, m = n + i := ⟨m - n, by omega⟩
      have hi : i < s := by omega
      have hn := Circuit.node_gate (decode σ hsel) (bits t) ⟨i, hi⟩
      have hwf := (decode σ hsel).wf ⟨i, hi⟩
      simp only at hn hwf
      rw [hn, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      have hspec := Classical.choose_spec (exists_sel σ hsel ⟨i, hi⟩)
      have key := hgate i hi _ _ hspec.1 hspec.2.1 t ht hspec.2.2
      have e : nodeVal σ n t (n + i) = σ (.val i t) := by
        simp [nodeVal, hmn]
      rw [e, ← key]
      rfl

end Decode

/-! ### Circuit ⇒ satisfying assignment -/

section Encode

variable {n s : Nat}

/-- The assignment describing a circuit `C`. -/
def assignment (C : Circuit n s) : EncVar → Bool
  | .val i t => C.node (bits t) (n + i)
  | .op i a b => if h : i < s then (C.gates ⟨i, h⟩).op a b else false
  | .sel i j k => if h : i < s then
      (C.gates ⟨i, h⟩).left == j && (C.gates ⟨i, h⟩).right == k else false

theorem nodeVal_assignment (C : Circuit n s) (t m : Nat) :
    nodeVal (assignment C) n t m = C.node (bits t) m := by
  unfold nodeVal
  split
  · rename_i h; rw [C.node_of_lt _ h]; rfl
  · rename_i h; simp only [assignment]; congr 1; omega

end Encode

/-! ### Main theorem -/

/-- The assignment of a normal circuit computing `f` satisfies the raw encoding. -/
theorem holds_assignment {n s : Nat} {C : Circuit n s} (hN : C.Normal) {f : Nat → Bool}
    (hC : C.Computes f) (hs : 0 < s) : CNF.Holds (assignment C) (encodeRaw n s f) := by
  simp only [encodeRaw, CNF.holds_append, holds_selClauses, holds_gateClauses,
    holds_outClauses]
  refine ⟨⟨fun i hi => ?_, fun i hi j k _ _ t _ hsel => ?_⟩, fun t ht => ?_⟩
  · exact ⟨_, _, hN ⟨i, hi⟩, (C.wf ⟨i, hi⟩).2, by simp [assignment, hi]⟩
  · simp only [assignment, hi, dite_true, Bool.and_eq_true, beq_iff_eq] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    simp only [nodeVal_assignment, assignment, hi, dite_true]
    exact (C.node_gate (bits t) ⟨i, hi⟩).symm
  · simp only [assignment]
    have : n + (s - 1) = n + s - 1 := by omega
    rw [this, hC t ht]

/-- **Correctness of the encoding.** For `s ≥ 1`, the CNF `encode n s f` is satisfiable if and
only if some normal circuit with `n` inputs and exactly `s` gates computes `f` at its last gate.
See `MetaComplexity.mcsp_iff_satisfiable_encode` for the statement in terms of MCSP. -/
theorem encode_satisfiable_iff (n s : Nat) (hs : 0 < s) (f : Nat → Bool) :
    CNF.Satisfiable (encode n s f) ↔ ∃ C : Circuit n s, C.Normal ∧ C.Computes f := by
  rw [encode, CNF.satisfiable_simplify]
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [encodeRaw, CNF.holds_append, holds_selClauses, holds_gateClauses,
      holds_outClauses] at hσ
    obtain ⟨⟨hsel, hgate⟩, hout⟩ := hσ
    refine ⟨decode σ hsel, decode_normal σ hsel, fun t ht => ?_⟩
    rw [decode_node σ hsel hgate ht _ (by omega), nodeVal]
    have h1 : ¬ n + s - 1 < n := by omega
    have h2 : n + s - 1 - n = s - 1 := by omega
    simp only [h1, h2, ite_false, hout t ht]
  · rintro ⟨C, hN, hC⟩
    exact ⟨assignment C, holds_assignment hN hC hs⟩

end MetaComplexity
