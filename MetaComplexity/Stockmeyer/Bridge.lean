import MetaComplexity.MCSP
import MetaComplexity.Stockmeyer.Corollaries

/-!
# From the MCSP circuit model to the Stockmeyer model

A circuit in the sense of `MetaComplexity.Circuit` (the model of the SAT encoding: gates in
topological order, the output any node) becomes a ranked DAG `DC` with no more gates. So
Stockmeyer's bound is a bound on `MCSP`, the predicate the certified SAT runs decide, and the two
halves of the paper are about the same notion of circuit size.
-/

namespace MetaComplexity.Stockmeyer

/-- The truth table of the symmetric function with value vector `v` on `x_0, …, x_{n-1}`. -/
def symTT (n : Nat) (v : Nat → Bool) (t : Nat) : Bool := v (wt (List.range n) (MetaComplexity.bits t))

/-- Node `m` of a circuit on `n` inputs as a literal. -/
def ofLit (n m : Nat) : Lit := if m < n then ⟨.var m, false⟩ else ⟨.gate (m - n), false⟩

@[simp] theorem ofLit_neg (n m : Nat) : (ofLit n m).neg = false := by
  unfold ofLit; split <;> rfl

theorem ofLit_gate {n m h : Nat} (e : (ofLit n m).src = .gate h) : n ≤ m ∧ h = m - n := by
  unfold ofLit at e; split at e
  · cases e
  · cases e; exact ⟨by omega, rfl⟩

theorem ofLit_var {n m k : Nat} (e : (ofLit n m).src = .var k) : m < n ∧ k = m := by
  unfold ofLit at e; split at e
  · cases e; exact ⟨by assumption, rfl⟩
  · cases e

/-- The idle gate in an unused slot. -/
def idle : Gate := ⟨fun a _ => a, ⟨.const false, false⟩, ⟨.const false, false⟩⟩

/-- The gates of the translated circuit. -/
def ofGates {n s : Nat} (C : MetaComplexity.Circuit n s) (g : Nat) : Gate :=
  if h : g < s then ⟨(C.gates ⟨g, h⟩).op, ofLit n (C.gates ⟨g, h⟩).left,
    ofLit n (C.gates ⟨g, h⟩).right⟩ else idle

theorem ofGates_a {n s : Nat} {C : MetaComplexity.Circuit n s} {g h : Nat}
    (e : (ofGates C g).a.src = .gate h) : ∃ hg : g < s, n ≤ (C.gates ⟨g, hg⟩).left ∧
      h = (C.gates ⟨g, hg⟩).left - n := by
  unfold ofGates at e; split at e
  · rename_i hg; exact ⟨hg, ofLit_gate e⟩
  · cases e

theorem ofGates_b {n s : Nat} {C : MetaComplexity.Circuit n s} {g h : Nat}
    (e : (ofGates C g).b.src = .gate h) : ∃ hg : g < s, n ≤ (C.gates ⟨g, hg⟩).right ∧
      h = (C.gates ⟨g, hg⟩).right - n := by
  unfold ofGates at e; split at e
  · rename_i hg; exact ⟨hg, ofLit_gate e⟩
  · cases e

/-- The translation. -/
def ofCircuit {n s : Nat} (C : MetaComplexity.Circuit n s) (o : Nat) (ho : o < n + s) : DC where
  slots := s
  gates := ofGates C
  rank g := g
  out := ofLit n o
  wfa g h e := by
    obtain ⟨hg, h1, rfl⟩ := ofGates_a e
    have := (C.wf ⟨g, hg⟩).1; simp only at this; omega
  wfb g h e := by
    obtain ⟨hg, h1, rfl⟩ := ofGates_b e
    have := (C.wf ⟨g, hg⟩).2; simp only at this; omega
  bnda g h e := by
    obtain ⟨hg, h1, rfl⟩ := ofGates_a e
    have := (C.wf ⟨g, hg⟩).1; simp only at this; omega
  bndb g h e := by
    obtain ⟨hg, h1, rfl⟩ := ofGates_b e
    have := (C.wf ⟨g, hg⟩).2; simp only at this; omega
  bndo h e := by obtain ⟨h1, rfl⟩ := ofLit_gate e; omega

variable {n s : Nat} (C : MetaComplexity.Circuit n s) (o : Nat) (ho : o < n + s)

theorem ofCircuit_sv (x : Nat → Bool) :
    ∀ m, m < n + s → (ofCircuit C o ho).sv x (ofLit n m).src = C.node x m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hmn : m < n
    · simp [ofLit, hmn, MetaComplexity.Circuit.node_of_lt _ _ hmn]
    · have hi : m - n < s := by omega
      have hw := C.wf ⟨m - n, hi⟩
      simp only at hw
      have e := MetaComplexity.Circuit.node_gate C x ⟨m - n, hi⟩
      simp only [show n + (m - n) = m by omega] at e
      rw [e]
      simp only [ofLit, hmn, ite_false]
      rw [DC.sv_gate]
      have ga : (ofCircuit C o ho).gates (m - n) = ⟨(C.gates ⟨m - n, hi⟩).op,
          ofLit n (C.gates ⟨m - n, hi⟩).left, ofLit n (C.gates ⟨m - n, hi⟩).right⟩ := by
        simp [ofCircuit, ofGates, hi]
      rw [ga]; unfold DC.lv
      rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      simp

theorem ofCircuit_eval (x : Nat → Bool) : (ofCircuit C o ho).eval x = C.node x o := by
  unfold DC.eval DC.lv
  rw [show (ofCircuit C o ho).out = ofLit n o from rfl, ofCircuit_sv C o ho x o ho]
  simp only [ofLit]; split <;> simp

theorem ofCircuit_size : (ofCircuit C o ho).size ≤ s := by
  unfold DC.size DC.live
  have := List.length_filter_le (fun g => (ofCircuit C o ho).dep (.gate g) (ofCircuit C o ho).out.src)
    (List.range (ofCircuit C o ho).slots)
  simpa [ofCircuit] using this

theorem ofCircuit_over : (ofCircuit C o ho).Over (List.range n) := by
  refine ⟨fun k e => ?_, fun g _ => ⟨fun k e => ?_, fun k e => ?_⟩⟩
  · obtain ⟨h1, rfl⟩ := ofLit_var e; simpa using h1
  · show k ∈ List.range n
    change (ofGates C g).a.src = _ at e
    unfold ofGates at e; split at e
    · obtain ⟨h1, rfl⟩ := ofLit_var e; simpa using h1
    · cases e
  · show k ∈ List.range n
    change (ofGates C g).b.src = _ at e
    unfold ofGates at e; split at e
    · obtain ⟨h1, rfl⟩ := ofLit_var e; simpa using h1
    · cases e

/-- Nodes depend only on the inputs. -/
theorem node_congr {x y : Nat → Bool} (hxy : ∀ j, j < n → x j = y j) :
    ∀ m, m < n + s → C.node x m = C.node y m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hmn : m < n
    · rw [MetaComplexity.Circuit.node_of_lt _ _ hmn, MetaComplexity.Circuit.node_of_lt _ _ hmn]
      exact hxy m hmn
    · have hi : m - n < s := by omega
      have hw := C.wf ⟨m - n, hi⟩
      simp only at hw
      have e1 := MetaComplexity.Circuit.node_gate C x ⟨m - n, hi⟩
      have e2 := MetaComplexity.Circuit.node_gate C y ⟨m - n, hi⟩
      simp only [show n + (m - n) = m by omega] at e1 e2
      rw [e1, e2, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]

/-- Every input agrees below `n` with some row of the truth table. -/
theorem exists_row (x : Nat → Bool) : ∀ n, ∃ t, t < 2 ^ n ∧ ∀ j, j < n → t.testBit j = x j
  | 0 => ⟨0, by simp, fun j hj => by omega⟩
  | n + 1 => by
    obtain ⟨t, ht, hx⟩ := exists_row x n
    refine ⟨2 ^ n * (if x n then 1 else 0) + t, ?_, fun j hj => ?_⟩
    · rw [Nat.pow_succ]; split <;> omega
    · rw [Nat.testBit_two_pow_mul_add _ ht]
      split
      · exact hx j ‹_›
      · have : j = n := by omega
        subst this; split <;> simp_all

end MetaComplexity.Stockmeyer

namespace MetaComplexity.Stockmeyer

/-- **Bridge.** A circuit of the MCSP model computing a symmetric function gives a `DC` over
`x_0, …, x_{n-1}` with at most as many gates. -/
theorem dc_of_mcsp {n : Nat} {v : Nat → Bool} {s : Nat} (h : MetaComplexity.MCSP n (symTT n v) s) :
    ∃ D : DC, D.Over (List.range n) ∧ D.Computes (List.range n) v 0 ∧ D.size ≤ s := by
  obtain ⟨s', hs', C, o, ho, hC⟩ := h
  refine ⟨ofCircuit C o ho, ofCircuit_over C o ho, fun x => ?_, Nat.le_trans (ofCircuit_size C o ho) hs'⟩
  obtain ⟨t, ht, hx⟩ := exists_row x n
  rw [ofCircuit_eval, node_congr C (y := MetaComplexity.bits t) (fun j hj => (hx j hj).symm) o ho,
    hC t ht]
  unfold symTT
  rw [Nat.zero_add, wt_congr (fun k hk => by
    simp only [List.mem_range] at hk; exact hx k hk)]

/-- **Stockmeyer's bound for `MCSP`.** -/
theorem mcsp_stockmeyer {n : Nat} {v : Nat → Bool} {m k s : Nat} (hm : Win v m) (hkm : k ≤ m)
    (hmn : m + 3 + k ≤ n) (h : MetaComplexity.MCSP n (symTT n v) s) : 2 * n + k ≤ s + 3 := by
  obtain ⟨D, hO, hc, hs⟩ := dc_of_mcsp h
  have := DC.stockmeyer k (List.range n) List.nodup_range v 0 m hm (by omega)
    (by simpa using hmn) D hO hc
  simp at this; omega

/-- Majority in the MCSP model. -/
theorem mcsp_majority {n s : Nat}
    (h : MetaComplexity.MCSP n (symTT n (fun w => decide ((n + 1) / 2 ≤ w))) s) :
    5 * n ≤ 2 * s + 10 := by
  obtain ⟨D, hO, hc, hs⟩ := dc_of_mcsp h
  have := DC.majority_bound (List.range n) List.nodup_range D hO (by simpa using hc)
  simp at this; omega

/-- `MOD_M` in the MCSP model. -/
theorem mcsp_mod {n s M r : Nat} (hM : 3 ≤ M) (hr : r < M) (hn : 2 * M + 3 ≤ n)
    (h : MetaComplexity.MCSP n (symTT n (fun w => decide (w % M = r))) s) :
    5 * n ≤ 2 * s + 2 * M + 8 := by
  obtain ⟨D, hO, hc, hs⟩ := dc_of_mcsp h
  have := DC.mod_bound (List.range n) List.nodup_range M r hM hr (by simpa using hn) D hO hc
  simp at this; omega

end MetaComplexity.Stockmeyer
