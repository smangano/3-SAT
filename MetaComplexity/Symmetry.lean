import MetaComplexity.MCSP

/-!
# Symmetry breaking

Two constraints that every function with a circuit of size `s` can meet with some circuit of size
exactly `s` (normal, output on the last gate):

* **Zero-preserving gates** (`Circuit.ZeroPreserving`): every gate other than the output has
  `op false false = false`. Negating a gate's output and flipping the matching input of every
  gate that reads it leaves the circuit's function unchanged, so each non-output gate can be
  made to output `0` on the all-zero input (`Circuit.zeroNormalize`).
* **Ordered gates** (`Circuit.Ordered`): if gate `i + 1` is not the output and does not read
  gate `i`, then the input pair of gate `i` is lexicographically at most that of gate `i + 1`.
  Two such adjacent gates can be swapped (`Circuit.swap`); swapping a violating pair decreases a
  numeric code of the circuit, so a circuit with the least code is ordered.

`MetaComplexity.mcsp_iff_satisfiable_encodeSym` adds the matching clauses to the encoding and
proves it still characterizes MCSP.
-/

namespace MetaComplexity

namespace Circuit

variable {n s : Nat}

/-! ### Zero-preserving gates -/

/-- Every non-output gate outputs `false` on `(false, false)`. -/
def ZeroPreserving (C : Circuit n s) : Prop :=
  ∀ i : Fin s, i.val + 1 < s → (C.gates i).op false false = false

/-- The input with every bit `false`. -/
def zeros : Nat → Bool := fun _ => false

/-- Which nodes get negated: every non-output node whose value on `zeros` is `true`. -/
def flip (C : Circuit n s) (m : Nat) : Bool :=
  if m + 1 < n + s then C.node zeros m else false

/-- Negate the nodes in `C.flip`, compensating in every gate that reads them. -/
def zeroNormalize (C : Circuit n s) : Circuit n s where
  gates i :=
    let g := C.gates i
    { left := g.left, right := g.right,
      op := fun a b => xor (g.op (xor a (C.flip g.left)) (xor b (C.flip g.right)))
        (C.flip (n + i.val)) }
  wf i := C.wf i

theorem zeroNormalize_gates (C : Circuit n s) (i : Fin s) :
    C.zeroNormalize.gates i =
      { left := (C.gates i).left, right := (C.gates i).right,
        op := fun a b => xor ((C.gates i).op (xor a (C.flip (C.gates i).left))
          (xor b (C.flip (C.gates i).right))) (C.flip (n + i.val)) } := rfl

theorem zeroNormalize_node (C : Circuit n s) (x : Nat → Bool) :
    ∀ m, m < n + s → C.zeroNormalize.node x m = xor (C.node x m) (C.flip m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hmn : m < n
    · rw [node_of_lt _ _ hmn, node_of_lt _ _ hmn]
      simp [flip, node_of_lt _ _ hmn, zeros]
    obtain ⟨i, rfl⟩ : ∃ i, m = n + i := ⟨m - n, by omega⟩
    have hi : i < s := by omega
    have hw := C.wf ⟨i, hi⟩
    rw [node_gate _ _ ⟨i, hi⟩, node_gate _ _ ⟨i, hi⟩, zeroNormalize_gates]
    simp only
    rw [ih _ hw.1 (by omega), ih _ hw.2 (by omega)]
    simp

theorem zeroNormalize_normal {C : Circuit n s} (h : C.Normal) : C.zeroNormalize.Normal :=
  fun i => h i

theorem zeroNormalize_gates_left (C : Circuit n s) (i : Fin s) :
    (C.zeroNormalize.gates i).left = (C.gates i).left := rfl

theorem zeroNormalize_gates_right (C : Circuit n s) (i : Fin s) :
    (C.zeroNormalize.gates i).right = (C.gates i).right := rfl

theorem zeroNormalize_computes {C : Circuit n s} (hs : 0 < s) {f : Nat → Bool}
    (h : C.Computes f) : C.zeroNormalize.Computes f := by
  intro t ht
  rw [zeroNormalize_node _ _ _ (by omega), h t ht]
  have : ¬ n + s - 1 + 1 < n + s := by omega
  simp [flip, this]

theorem zeroNormalize_zeroPreserving (C : Circuit n s) : C.zeroNormalize.ZeroPreserving := by
  intro i hi
  have hw := C.wf i
  rw [zeroNormalize_gates]
  simp only
  have e1 : C.flip (C.gates i).left = C.node zeros (C.gates i).left := by
    simp [flip]; omega
  have e2 : C.flip (C.gates i).right = C.node zeros (C.gates i).right := by
    simp [flip]; omega
  have e3 : C.flip (n + i.val) = C.node zeros (n + i.val) := by
    simp [flip]; omega
  rw [e1, e2, e3, node_gate C zeros i]
  simp

/-! ### Ordered gates -/

/-- Code of a gate's input pair; for nodes below `K` it orders pairs lexicographically. -/
def pairCode (K : Nat) (g : Gate) : Nat := g.left * K + g.right

/-- If gate `i + 1` is not the output and does not read gate `i`, then gate `i`'s input pair
is lexicographically at most gate `i + 1`'s. (In a normal circuit gate `i + 1` can read gate `i`
only as its right input.) -/
def Ordered (C : Circuit n s) : Prop :=
  ∀ i (h : i + 2 < s), (C.gates ⟨i + 1, by omega⟩).right ≠ n + i →
    pairCode (n + s) (C.gates ⟨i, by omega⟩) ≤ pairCode (n + s) (C.gates ⟨i + 1, by omega⟩)

theorem zeroNormalize_ordered {C : Circuit n s} (h : C.Ordered) : C.zeroNormalize.Ordered :=
  fun i hi hu => h i hi hu

/-- The transposition of nodes `a` and `a + 1`. -/
def swapIdx (a m : Nat) : Nat := if m = a then a + 1 else if m = a + 1 then a else m

theorem swapIdx_swapIdx (a m : Nat) : swapIdx a (swapIdx a m) = m := by
  unfold swapIdx; split <;> split <;> (try split) <;> omega

theorem swapIdx_lt {a m k : Nat} (hm : m < k) (ha : a + 1 < k) : swapIdx a m < k := by
  unfold swapIdx; split <;> (try split) <;> omega

/-- Gates of `C` with gates `i` and `i + 1` exchanged and later gates rewired. -/
def swapGates (C : Circuit n s) (i : Nat) (hi : i + 2 < s) (g : Fin s) : Gate :=
  if g.val < i then C.gates g
  else if g.val = i then C.gates ⟨i + 1, by omega⟩
  else if g.val = i + 1 then C.gates ⟨i, by omega⟩
  else
    let G := C.gates g
    normGate ⟨swapIdx (n + i) G.left, swapIdx (n + i) G.right, G.op⟩

/-- Swap gates `i` and `i + 1` of a normal circuit in which gate `i + 1` does not read gate `i`. -/
def swap (C : Circuit n s) (hN : C.Normal) (i : Nat) (hi : i + 2 < s)
    (hu : (C.gates ⟨i + 1, by omega⟩).right ≠ n + i) : Circuit n s where
  gates := C.swapGates i hi
  wf g := by
    unfold swapGates
    split
    · exact C.wf g
    · split
      · have h1 := C.wf ⟨i + 1, by omega⟩
        have h2 := hN ⟨i + 1, by omega⟩
        simp only at h1
        constructor <;> omega
      · split
        · have h1 := C.wf ⟨i, by omega⟩
          simp only at h1
          constructor <;> omega
        · have h1 := C.wf g
          exact normGate_wf _ (by omega) (swapIdx_lt h1.1 (by omega)) (swapIdx_lt h1.2 (by omega))

theorem swap_gates (C : Circuit n s) (hN : C.Normal) (i : Nat) (hi : i + 2 < s)
    (hu : (C.gates ⟨i + 1, by omega⟩).right ≠ n + i) (g : Fin s) :
    (C.swap hN i hi hu).gates g = C.swapGates i hi g := rfl

theorem swap_normal (C : Circuit n s) (hN : C.Normal) (i : Nat) (hi : i + 2 < s)
    (hu : (C.gates ⟨i + 1, by omega⟩).right ≠ n + i) : (C.swap hN i hi hu).Normal := by
  intro g
  rw [swap_gates]
  unfold swapGates
  split
  · exact hN g
  · split
    · exact hN _
    · split
      · exact hN _
      · exact normGate_lt _

theorem swap_node (C : Circuit n s) (hN : C.Normal) (i : Nat) (hi : i + 2 < s)
    (hu : (C.gates ⟨i + 1, by omega⟩).right ≠ n + i) (x : Nat → Bool) :
    ∀ m, m < n + s → (C.swap hN i hi hu).node x m = C.node x (swapIdx (n + i) m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hmn : m < n
    · have : swapIdx (n + i) m = m := by unfold swapIdx; split <;> (try split) <;> omega
      rw [this, node_of_lt _ _ hmn, node_of_lt _ _ hmn]
    obtain ⟨g, rfl⟩ : ∃ g, m = n + g := ⟨m - n, by omega⟩
    have hg : g < s := by omega
    rw [node_gate _ _ ⟨g, hg⟩, swap_gates]
    unfold swapGates
    simp only
    by_cases h1 : g < i
    · have hw := C.wf ⟨g, hg⟩
      simp only at hw
      have e : swapIdx (n + i) (n + g) = n + g := by unfold swapIdx; split <;> (try split) <;> omega
      have e1 : swapIdx (n + i) (C.gates ⟨g, hg⟩).left = (C.gates ⟨g, hg⟩).left := by
        unfold swapIdx; split <;> (try split) <;> omega
      have e2 : swapIdx (n + i) (C.gates ⟨g, hg⟩).right = (C.gates ⟨g, hg⟩).right := by
        unfold swapIdx; split <;> (try split) <;> omega
      rw [ite_eq_left h1, ih _ (by omega) (by omega), ih _ (by omega) (by omega), e1, e2, e,
        node_gate C x ⟨g, hg⟩]
    rw [ite_eq_right h1]
    by_cases h2 : g = i
    · subst h2
      have hw := C.wf ⟨g + 1, by omega⟩
      have hn := hN ⟨g + 1, by omega⟩
      simp only at hw hn
      have e : swapIdx (n + g) (n + g) = n + (g + 1) := by unfold swapIdx; simp; omega
      have e1 : swapIdx (n + g) (C.gates ⟨g + 1, by omega⟩).left =
          (C.gates ⟨g + 1, by omega⟩).left := by
        unfold swapIdx; split <;> (try split) <;> omega
      have e2 : swapIdx (n + g) (C.gates ⟨g + 1, by omega⟩).right =
          (C.gates ⟨g + 1, by omega⟩).right := by
        unfold swapIdx; split <;> (try split) <;> omega
      rw [ite_eq_left rfl, ih _ (by omega) (by omega), ih _ (by omega) (by omega), e1, e2, e,
        node_gate C x ⟨g + 1, by omega⟩]
    rw [ite_eq_right h2]
    by_cases h3 : g = i + 1
    · subst h3
      have hw := C.wf ⟨i, by omega⟩
      simp only at hw
      have e : swapIdx (n + i) (n + (i + 1)) = n + i := by
        unfold swapIdx; split <;> (try split) <;> omega
      have e1 : swapIdx (n + i) (C.gates ⟨i, by omega⟩).left = (C.gates ⟨i, by omega⟩).left := by
        unfold swapIdx; split <;> (try split) <;> omega
      have e2 : swapIdx (n + i) (C.gates ⟨i, by omega⟩).right =
          (C.gates ⟨i, by omega⟩).right := by
        unfold swapIdx; split <;> (try split) <;> omega
      rw [ite_eq_left rfl, ih _ (by omega) (by omega), ih _ (by omega) (by omega), e1, e2, e,
        node_gate C x ⟨i, by omega⟩]
    rw [ite_eq_right h3]
    have hw := C.wf ⟨g, hg⟩
    simp only at hw
    have e : swapIdx (n + i) (n + g) = n + g := by unfold swapIdx; split <;> (try split) <;> omega
    rw [normGate_eval _ ((C.swap hN i hi hu).node x)]
    simp only
    rw [ih _ (swapIdx_lt hw.1 (by omega)) (swapIdx_lt (k := n + s) (by omega) (by omega)),
      ih _ (swapIdx_lt hw.2 (by omega)) (swapIdx_lt (k := n + s) (by omega) (by omega)),
      swapIdx_swapIdx, swapIdx_swapIdx, e, node_gate C x ⟨g, hg⟩]

theorem swap_computes (C : Circuit n s) (hN : C.Normal) (i : Nat) (hi : i + 2 < s)
    (hu : (C.gates ⟨i + 1, by omega⟩).right ≠ n + i) {f : Nat → Bool} (h : C.Computes f) :
    (C.swap hN i hi hu).Computes f := by
  intro t ht
  rw [swap_node _ _ _ _ _ _ _ (by omega)]
  have e : swapIdx (n + i) (n + s - 1) = n + s - 1 := by
    unfold swapIdx; split <;> (try split) <;> omega
  rw [e, h t ht]

/-! ### A numeric code that swapping decreases -/

/-- Value of a digit list in base `B`, most significant digit first. -/
def digitsVal (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: L => d * B ^ L.length + digitsVal B L

theorem digitsVal_lt (B : Nat) : ∀ L : List Nat, (∀ d ∈ L, d < B) → digitsVal B L < B ^ L.length
  | [], _ => by simp [digitsVal]
  | d :: L, h => by
    have hd := h d (List.mem_cons_self ..)
    have ih := digitsVal_lt B L (fun e he => h e (List.mem_cons_of_mem _ he))
    have : (d + 1) * B ^ L.length ≤ B * B ^ L.length := Nat.mul_le_mul_right _ hd
    simp only [digitsVal, List.length_cons, Nat.pow_succ]
    rw [Nat.succ_mul] at this
    rw [Nat.mul_comm (B ^ L.length) B]
    omega

theorem digitsVal_ofFn_lt (B : Nat) : ∀ (k : Nat) (d1 d2 : Fin k → Nat), (∀ j, d1 j < B) →
    (∀ j, d2 j < B) → ∀ i : Fin k, (∀ j : Fin k, j.val < i.val → d1 j = d2 j) → d1 i < d2 i →
    digitsVal B (List.ofFn d1) < digitsVal B (List.ofFn d2)
  | 0, _, _, _, _, i, _, _ => i.elim0
  | k + 1, d1, d2, h1, h2, i, heq, hlt => by
    simp only [List.ofFn_succ, digitsVal, List.length_ofFn]
    match i with
    | ⟨0, _⟩ =>
      have r1 := digitsVal_lt B (List.ofFn fun j : Fin k => d1 j.succ)
        (by simp only [List.mem_ofFn]; rintro _ ⟨j, rfl⟩; exact h1 _)
      rw [List.length_ofFn] at r1
      have : (d1 0 + 1) * B ^ k ≤ d2 0 * B ^ k := Nat.mul_le_mul_right _ hlt
      rw [Nat.succ_mul] at this
      have h0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
      simp only [h0] at hlt
      omega
    | ⟨i' + 1, hi'⟩ =>
      have e0 : d1 0 = d2 0 := heq 0 (by simp)
      have := digitsVal_ofFn_lt B k (fun j => d1 j.succ) (fun j => d2 j.succ) (fun j => h1 _)
        (fun j => h2 _) ⟨i', by omega⟩ (fun j hj => heq j.succ (by simp; omega)) hlt
      rw [e0]
      omega

/-- The code of a circuit: its gates' pair codes as digits in base `(n + s)²`. -/
def code (C : Circuit n s) : Nat :=
  digitsVal ((n + s) * (n + s)) (List.ofFn fun g => pairCode (n + s) (C.gates g))

theorem pairCode_lt (C : Circuit n s) (g : Fin s) :
    pairCode (n + s) (C.gates g) < (n + s) * (n + s) := by
  have hw := C.wf g
  have h1 : (C.gates g).left < n + s := by omega
  have h2 : (C.gates g).right < n + s := by omega
  have : ((C.gates g).left + 1) * (n + s) ≤ (n + s) * (n + s) := Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at this
  unfold pairCode
  omega

theorem swap_code_lt (C : Circuit n s) (hN : C.Normal) (i : Nat) (hi : i + 2 < s)
    (hu : (C.gates ⟨i + 1, by omega⟩).right ≠ n + i)
    (hlt : pairCode (n + s) (C.gates ⟨i + 1, by omega⟩) < pairCode (n + s) (C.gates ⟨i, by omega⟩)) :
    (C.swap hN i hi hu).code < C.code := by
  unfold code
  apply digitsVal_ofFn_lt _ s _ _ (fun g => pairCode_lt _ g) (fun g => pairCode_lt _ g)
    ⟨i, by omega⟩
  · intro j hj
    rw [swap_gates]
    unfold swapGates
    rw [ite_eq_left hj]
  · rw [swap_gates]
    unfold swapGates
    simp only [Nat.lt_irrefl, ite_false, ite_true]
    exact hlt

/-- Every normal circuit can be replaced by an ordered one computing the same function. -/
theorem exists_ordered {f : Nat → Bool} :
    ∀ c, ∀ C : Circuit n s, C.code = c → C.Normal → C.Computes f →
      ∃ D : Circuit n s, D.Normal ∧ D.Ordered ∧ D.Computes f := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro C hc hN hC
    by_cases hO : C.Ordered
    · exact ⟨C, hN, hO, hC⟩
    · unfold Ordered at hO
      simp only [Classical.not_forall, Nat.not_le] at hO
      obtain ⟨i, hi, hu, hlt⟩ := hO
      exact ih _ (hc ▸ swap_code_lt C hN i hi hu hlt) (C.swap hN i hi hu) rfl
        (swap_normal C hN i hi hu) (swap_computes C hN i hi hu hC)

end Circuit

/-! ### Symmetry-breaking clauses -/

/-- Every non-output gate maps `(false, false)` to `false`. -/
def zeroClauses (s : Nat) : CNF EncVar :=
  (List.range (s - 1)).map fun i => [.var (.op i false false) false]

/-- Gate `i + 1` (not the output) may not select a pair `q` below gate `i`'s pair `p` unless it
reads gate `i`. -/
def orderClauses (n s : Nat) : CNF EncVar :=
  (List.range (s - 2)).flatMap fun i => (pairs (n + i)).flatMap fun p =>
    ((pairs (n + i + 1)).filter fun q =>
        q.2 != n + i && q.1 * (n + s) + q.2 < p.1 * (n + s) + p.2).map fun q =>
      [.var (.sel i p.1 p.2) false, .var (.sel (i + 1) q.1 q.2) false]

/-- The encoding with symmetry breaking. -/
def encodeSymRaw (n s : Nat) (f : Nat → Bool) : CNF EncVar :=
  encodeRaw n s f ++ (zeroClauses s ++ orderClauses n s)

def encodeSym (n s : Nat) (f : Nat → Bool) : CNF EncVar :=
  CNF.simplify (encodeSymRaw n s f)

theorem holds_zeroClauses_assignment {n s : Nat} {C : Circuit n s} (h : C.ZeroPreserving) :
    CNF.Holds (assignment C) (zeroClauses s) := by
  intro c hc
  simp only [zeroClauses, List.mem_map, List.mem_range] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  have := h ⟨i, by omega⟩ (by simp only; omega)
  simp [assignment, show i < s by omega, this]

theorem holds_orderClauses_assignment {n s : Nat} {C : Circuit n s} (h : C.Ordered) :
    CNF.Holds (assignment C) (orderClauses n s) := by
  intro c hc
  simp only [orderClauses, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
  obtain ⟨i, hi, ⟨j, k⟩, -, ⟨j', k'⟩, ⟨-, hne, hlt⟩, rfl⟩ := hc
  simp only at hne hlt
  by_cases h1 : assignment C (.sel i j k) = true
  · by_cases h2 : assignment C (.sel (i + 1) j' k') = true
    · exfalso
      simp only [assignment, show i < s by omega, show i + 1 < s by omega, dite_true,
        Bool.and_eq_true, beq_iff_eq] at h1 h2
      have := h i (by omega) (by rw [h2.2]; exact hne)
      unfold Circuit.pairCode at this
      rw [h1.1, h1.2, h2.1, h2.2] at this
      omega
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simpa using h2⟩
  · exact ⟨_, List.mem_cons_self .., by simpa using h1⟩

/-- **Symmetry breaking is sound.** For `n ≥ 2` and `s ≥ 1`, the function with truth table `f`
has a circuit with at most `s` gates iff the encoding with the zero-preserving and ordering
constraints is satisfiable. -/
theorem mcsp_iff_satisfiable_encodeSym {n s : Nat} (hn : 2 ≤ n) (hs : 1 ≤ s) (f : Nat → Bool) :
    MCSP n f s ↔ CNF.Satisfiable (encodeSym n s f) := by
  rw [mcsp_iff_satisfiable_encode hn hs, encodeSym, CNF.satisfiable_simplify]
  constructor
  · intro h
    obtain ⟨C, hN, hC⟩ := (encode_satisfiable_iff n s hs f).1 h
    obtain ⟨D, hDN, hDO, hDC⟩ := Circuit.exists_ordered _ C rfl hN hC
    refine ⟨assignment D.zeroNormalize, ?_⟩
    simp only [encodeSymRaw, CNF.holds_append]
    exact ⟨holds_assignment (Circuit.zeroNormalize_normal hDN)
        (Circuit.zeroNormalize_computes hs hDC) hs,
      holds_zeroClauses_assignment (Circuit.zeroNormalize_zeroPreserving D),
      holds_orderClauses_assignment (Circuit.zeroNormalize_ordered hDO)⟩
  · rintro ⟨σ, hσ⟩
    simp only [encodeSymRaw, CNF.holds_append] at hσ
    rw [encode, CNF.satisfiable_simplify]
    exact ⟨σ, hσ.1⟩

end MetaComplexity
