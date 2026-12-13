import MetaComplexity.Encoding

/-!
# Size of the encoding

The CNF `encodeRaw n s f` has at most `s + 8 s (n + s)² 2ⁿ + 2ⁿ` clauses, each with at most
`max 5 ((n + s)²)` literals (`encodeRaw_length_le`, `encodeRaw_width_le`). Writing `N = 2ⁿ` for the
truth-table length and assuming `s ≤ N` (every function has a circuit of size `O(N)`), this is
polynomial in `N`, so the encoding is a polynomial-size reduction from MCSP to SAT, and a
satisfying assignment is a polynomial-size certificate. `CNF.simplify` only removes clauses and
literals, so the same bounds hold for `encode n s f`.
-/

namespace MetaComplexity

theorem length_flatMap_le {α β : Type} (l : List α) (g : α → List β) (B : Nat)
    (h : ∀ x ∈ l, (g x).length ≤ B) : (l.flatMap g).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.succ_mul]
    omega

theorem length_pairs_le (m : Nat) : (pairs m).length ≤ m * m := by
  unfold pairs
  have := length_flatMap_le (List.range m) (fun k => (List.range k).map fun j => (j, k)) m
    (by intro k hk; simp only [List.length_map, List.length_range]; simp at hk; omega)
  simpa using this

theorem length_gateClauses_le (n s : Nat) :
    (gateClauses n s).length ≤ s * ((n + s) * (n + s) * (2 ^ n * 8)) := by
  unfold gateClauses
  have hb : bools.length = 2 := rfl
  refine Nat.le_trans (length_flatMap_le _ _ ((n + s) * (n + s) * (2 ^ n * 8)) ?_) ?_
  · intro i hi
    simp only [List.mem_range] at hi
    have hp : (pairs (n + i)).length ≤ (n + s) * (n + s) :=
      Nat.le_trans (length_pairs_le _) (Nat.mul_le_mul (by omega) (by omega))
    refine Nat.le_trans (length_flatMap_le _ _ (2 ^ n * 8) ?_) (Nat.mul_le_mul_right _ hp)
    intro p _
    refine Nat.le_trans (length_flatMap_le _ _ 8 ?_) (by simp)
    intro t _
    refine Nat.le_trans (length_flatMap_le _ _ 4 ?_) (by rw [hb]; decide)
    intro a _
    refine Nat.le_trans (length_flatMap_le _ _ 2 ?_) (by rw [hb]; decide)
    intro b _
    simp [hb]
  · simp

/-- Number of clauses. -/
theorem encodeRaw_length_le (n s : Nat) (f : Nat → Bool) :
    (encodeRaw n s f).length ≤ s + s * ((n + s) * (n + s) * (2 ^ n * 8)) + 2 ^ n := by
  have := length_gateClauses_le n s
  simp only [encodeRaw, List.length_append, selClauses, outClauses, List.length_map,
    List.length_range]
  omega

/-- Width of every clause. -/
theorem encodeRaw_width_le (n s : Nat) (f : Nat → Bool) :
    ∀ c ∈ encodeRaw n s f, c.length ≤ 5 + (n + s) * (n + s) := by
  intro c hc
  simp only [encodeRaw, List.mem_append, selClauses, gateClauses, outClauses, List.mem_map,
    List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨i, hi, rfl⟩ | ⟨i, -, p, -, t, -, a, -, b, -, c', -, rfl⟩) | ⟨t, -, rfl⟩
  · simp only [selClause, List.length_map]
    have := length_pairs_le (n + i)
    have : (n + i) * (n + i) ≤ (n + s) * (n + s) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · simp [gateClause]
  · simp; omega

/-- Simplification never adds clauses. -/
theorem length_simplify_le {V : Type} (F : CNF V) : (CNF.simplify F).length ≤ F.length :=
  List.length_filterMap_le _ _

theorem encode_length_le (n s : Nat) (f : Nat → Bool) :
    (encode n s f).length ≤ s + s * ((n + s) * (n + s) * (2 ^ n * 8)) + 2 ^ n :=
  Nat.le_trans (length_simplify_le _) (encodeRaw_length_le n s f)

end MetaComplexity
