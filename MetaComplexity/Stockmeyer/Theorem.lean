import MetaComplexity.Stockmeyer.Step

/-!
# Stockmeyer's theorem

`stockmeyer`: if the value vector `v_t … v_{t+|V|}` of a symmetric function on `V` contains a
window `v_m … v_{m+3}` in `W` with at least `k` positions on each side, every circuit computing it
has at least `2|V| + k − 3` gates (Stockmeyer 1977; Wegener, Thm 5.4.1).
-/

namespace MetaComplexity.Stockmeyer

namespace DC

/-- The outcomes of case (B): fix one variable and lose three gates, fix two variables to
different values and lose five, or find a better circuit for the same function. -/
def CaseBResult (C : DC) (V : List Nat) (v : Nat → Bool) (t : Nat) : Prop :=
  (∃ i ∈ V, ∃ (c : Bool) (D : DC), D.Over (V.erase i) ∧
      D.Computes (V.erase i) v (t + if c then 1 else 0) ∧ D.size + 3 ≤ C.size) ∨
  (∃ i ∈ V, ∃ j ∈ V, i ≠ j ∧ ∃ D : DC, D.Over ((V.erase i).erase j) ∧
      D.Computes ((V.erase i).erase j) v (t + 1) ∧ D.size + 5 ≤ C.size) ∨
  (∃ D : DC, D.Over V ∧ D.Computes V v t ∧
      (D.size < C.size ∨ (D.size = C.size ∧ D.wires < C.wires)))

/-- **Case (B)** of the step. -/
theorem caseB {C : DC} {V : List Nat} (hnd : V.Nodup) (hO : C.Over V) {v : Nat → Bool}
    {t m k : Nat} (hc : C.Computes V v t) (hm : Win v m) (htm : t + (k + 1) ≤ m)
    (hmV : m + 3 + (k + 1) ≤ t + V.length) (hcl : C.Clean)
    (h3 : ∀ i ∈ V, ∀ g1 g2 g3, C.Reach g1 → C.Reach g2 → C.Reach g3 → g1 ≠ g2 → g1 ≠ g3 →
      g2 ≠ g3 → C.Reads g1 i → C.Reads g2 i → C.Reads g3 i → False)
    (h2 : ∀ i ∈ V, ∀ G1 G2, C.Reach G1 → C.Reach G2 → G1 ≠ G2 → C.Reads G1 i → C.Reads G2 i →
      ¬ AndType (C.gates G1).op) :
    C.CaseBResult V v t := by
  sorry

theorem win_fix2 {t m k n : Nat} (htm : t + (k + 1) ≤ m) (hmV : m + 3 + (k + 1) ≤ t + n) :
    t + 1 + k ≤ m ∧ m + 3 + k ≤ t + 1 + (n - 2) := by omega

/-- **Stockmeyer's theorem** (Wegener, Thm 5.4.1). -/
theorem stockmeyer (k : Nat) (V : List Nat) (hnd : V.Nodup) (v : Nat → Bool) (t m : Nat)
    (hm : Win v m) (htm : t + k ≤ m) (hmV : m + 3 + k ≤ t + V.length) (C : DC)
    (hO : C.Over V) (hc : C.Computes V v t) : 2 * V.length + k ≤ C.size + 3 := by
  match k with
  | 0 => simpa using schnorr V hnd v t m hm (by omega) (by omega) C hO hc
  | k + 1 =>
    by_cases hcl : C.Clean
    · by_cases H3 : ∃ i ∈ V, ∃ g1 g2 g3, C.Reach g1 ∧ C.Reach g2 ∧ C.Reach g3 ∧ g1 ≠ g2 ∧
          g1 ≠ g3 ∧ g2 ≠ g3 ∧ C.Reads g1 i ∧ C.Reads g2 i ∧ C.Reads g3 i
      · obtain ⟨i, hi, g1, g2, g3, r1, r2, r3, n12, n13, n23, d1, d2, d3⟩ := H3
        obtain ⟨D, hDO, hDc, hDs⟩ := fix_var hnd hO hc hi false [g1, g2, g3]
          (by simp [n12, n13, n23]) (by simp [r1, r2, r3]) (by simp [d1, d2, d3])
        have hlen : (V.erase i).length = V.length - 1 := List.length_erase_of_mem hi
        obtain ⟨w1, w2⟩ := win_fix htm hmV false
        have := stockmeyer k (V.erase i) (hnd.erase i) v _ m hm w1 (by rw [hlen]; exact w2) D hDO hDc
        have := List.length_pos_of_mem hi
        simp at hDs; omega
      by_cases H2 : ∃ i ∈ V, ∃ G1 G2, C.Reach G1 ∧ C.Reach G2 ∧ G1 ≠ G2 ∧ C.Reads G1 i ∧
          C.Reads G2 i ∧ AndType (C.gates G1).op
      · obtain ⟨i, hi, G1, G2, r1, r2, n12, d1, d2, hand⟩ := H2
        obtain ⟨c, D, hDO, hDc, hDs⟩ := stepA2 hnd hO hc hm htm hmV hi r1 r2 n12 d1 d2 hand
        have hlen : (V.erase i).length = V.length - 1 := List.length_erase_of_mem hi
        obtain ⟨w1, w2⟩ := win_fix htm hmV c
        have := stockmeyer k (V.erase i) (hnd.erase i) v _ m hm w1 (by rw [hlen]; exact w2) D hDO hDc
        have := List.length_pos_of_mem hi
        omega
      · rcases caseB hnd hO hc hm htm hmV hcl
          (fun i hi g1 g2 g3 r1 r2 r3 n12 n13 n23 d1 d2 d3 =>
            H3 ⟨i, hi, g1, g2, g3, r1, r2, r3, n12, n13, n23, d1, d2, d3⟩)
          (fun i hi G1 G2 r1 r2 n12 d1 d2 hand => H2 ⟨i, hi, G1, G2, r1, r2, n12, d1, d2, hand⟩)
          with ⟨i, hi, c, D, hDO, hDc, hDs⟩ | ⟨i, hi, j, hj, hij, D, hDO, hDc, hDs⟩ | ⟨D, hDO, hDc, hDs⟩
        · have hlen : (V.erase i).length = V.length - 1 := List.length_erase_of_mem hi
          obtain ⟨w1, w2⟩ := win_fix htm hmV c
          have := stockmeyer k (V.erase i) (hnd.erase i) v _ m hm w1 (by rw [hlen]; exact w2) D
            hDO hDc
          have := List.length_pos_of_mem hi
          omega
        · have hj' : j ∈ V.erase i := (List.mem_erase_of_ne (Ne.symm hij)).2 hj
          have hlen : ((V.erase i).erase j).length = V.length - 2 := by
            rw [List.length_erase_of_mem hj', List.length_erase_of_mem hi]; omega
          obtain ⟨w1, w2⟩ := win_fix2 htm hmV
          have := stockmeyer k ((V.erase i).erase j) ((hnd.erase i).erase j) v _ m hm w1
            (by rw [hlen]; exact w2) D hDO hDc
          have := List.length_pos_of_mem hi
          have := List.length_pos_of_mem hj'
          omega
        · have := stockmeyer (k + 1) V hnd v t m hm htm hmV D hDO hDc
          omega
    · obtain ⟨D, hDs, hDO, hDe⟩ := exists_smaller hO hcl
      have := stockmeyer (k + 1) V hnd v t m hm htm hmV D hDO (fun x => by rw [hDe]; exact hc x)
      omega
termination_by (V.length, C.size, C.wires)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left
       first
       | omega
       | (rw [hlen]; have := List.length_pos_of_mem hi; omega))
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (rcases hDs with h | ⟨h1, h2⟩
       · apply Prod.Lex.right; apply Prod.Lex.left; exact h
       · rw [h1]; apply Prod.Lex.right; apply Prod.Lex.right; exact h2)

end DC

end MetaComplexity.Stockmeyer
