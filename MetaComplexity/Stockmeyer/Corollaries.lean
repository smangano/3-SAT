import MetaComplexity.Stockmeyer.Theorem

/-!
# Corollaries of Stockmeyer's theorem

* thresholds `T^n_T`: `C ≥ 2n + min(T − 2, n − T − 1) − 3`;
* majority: `C ≥ 2.5n − 5`, stated as `5n ≤ 2C + 10`;
* `MOD_M` with any residue `r`, `M ≥ 3`: `5n ≤ 2C + 2M + 8` once `n ≥ 2M + 3`.

Circuits are over the full binary basis, size = number of reachable gates.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

theorem win_of {v : Nat → Bool} {m : Nat}
    (h : ∀ s s', s < 3 → s' < 3 → s ≠ s' →
      (v (m + s), v (m + s + 1)) ≠ (v (m + s'), v (m + s' + 1))) : Win v m := h

/-- The window `0011`. -/
theorem win_0011 {v : Nat → Bool} {m : Nat} (h0 : v m = false) (h1 : v (m + 1) = false)
    (h2 : v (m + 2) = true) (h3 : v (m + 3) = true) : Win v m := by
  intro s s' hs hs' hne
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show s' = 0 ∨ s' = 1 ∨ s' = 2 by omega) with rfl | rfl | rfl <;>
    simp_all [Nat.add_assoc]

/-- The window `0100`. -/
theorem win_0100 {v : Nat → Bool} {m : Nat} (h0 : v m = false) (h1 : v (m + 1) = true)
    (h2 : v (m + 2) = false) (h3 : v (m + 3) = false) : Win v m := by
  intro s s' hs hs' hne
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show s' = 0 ∨ s' = 1 ∨ s' = 2 by omega) with rfl | rfl | rfl <;>
    simp_all [Nat.add_assoc]

/-- **Thresholds.** `T^n_T(x) = [|x| ≥ T]` needs `2n + min(T − 2, n − T − 1) − 3` gates. -/
theorem threshold_bound (V : List Nat) (hnd : V.Nodup) (T : Nat) (hT : 2 ≤ T)
    (hTn : T + 1 ≤ V.length) (C : DC) (hO : C.Over V)
    (hc : C.Computes V (fun w => decide (T ≤ w)) 0) :
    2 * V.length + min (T - 2) (V.length - T - 1) ≤ C.size + 3 := by
  apply stockmeyer _ V hnd _ 0 (T - 2) _ (by omega) (by omega) C hO hc
  apply win_0011 <;> simp <;> omega

/-- **Majority** needs `2.5n − 5` gates. -/
theorem majority_bound (V : List Nat) (hnd : V.Nodup) (C : DC) (hO : C.Over V)
    (hc : C.Computes V (fun w => decide ((V.length + 1) / 2 ≤ w)) 0) :
    5 * V.length ≤ 2 * C.size + 10 := by
  by_cases hn : V.length ≤ 2
  · omega
  · have := threshold_bound V hnd ((V.length + 1) / 2) (by omega) (by omega) C hO hc
    omega

theorem mod_ne {M a b : Nat} (hab : a < b) (hb : b < a + M) : a % M ≠ b % M := by
  intro e
  have hd : M ∣ b - a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- **`MOD_M`** with residue `r` (`M ≥ 3`) needs `2.5n − M − 4` gates once `n ≥ 2M + 3`. -/
theorem mod_bound (V : List Nat) (hnd : V.Nodup) (M r : Nat) (hM : 3 ≤ M) (hr : r < M)
    (hn : 2 * M + 3 ≤ V.length) (C : DC) (hO : C.Over V)
    (hc : C.Computes V (fun w => decide (w % M = r)) 0) :
    5 * V.length ≤ 2 * C.size + 2 * M + 8 := by
  -- a position `j ≡ r` just below the middle
  obtain ⟨h, hh⟩ : ∃ h, h = (V.length - 3) / 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = h + 1 + M - r := ⟨_, rfl⟩
  obtain ⟨Q, R, hQR, hRM⟩ : ∃ Q R, M * Q + R = a ∧ R < M :=
    ⟨a / M, a % M, Nat.div_add_mod a M, Nat.mod_lt _ (by omega)⟩
  have hQ : 1 ≤ Q := by
    apply Classical.byContradiction; intro hQ
    have : Q = 0 := by omega
    subst this; simp at hQR; omega
  obtain ⟨P, hP⟩ : ∃ P, P = M * (Q - 1) := ⟨_, rfl⟩
  have hPQ : M * Q = P + M := by
    rw [hP, ← Nat.mul_succ]; congr 1; omega
  obtain ⟨j, hjd⟩ : ∃ j, j = P + r := ⟨_, rfl⟩
  have hj : j % M = r := by
    rw [hjd, hP, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hj1 : 1 ≤ j := by omega
  have hjh : j ≤ h + 1 ∧ h + 2 ≤ j + M := by omega
  have v0 : decide ((j - 1) % M = r) = false := by
    simp; intro e; exact mod_ne (a := j - 1) (b := j) (M := M) (by omega) (by omega) (by rw [e, hj])
  have v2 : decide ((j + 1) % M = r) = false := by
    simp; intro e; exact mod_ne (a := j) (b := j + 1) (M := M) (by omega) (by omega) (by rw [e, hj])
  have v3 : decide ((j + 2) % M = r) = false := by
    simp; intro e; exact mod_ne (a := j) (b := j + 2) (M := M) (by omega) (by omega) (by rw [e, hj])
  have hw : Win (fun w => decide (w % M = r)) (j - 1) := by
    apply win_0100
    · exact v0
    · rw [show j - 1 + 1 = j by omega, hj]; simp
    · rw [show j - 1 + 2 = j + 1 by omega]; exact v2
    · rw [show j - 1 + 3 = j + 2 by omega]; exact v3
  have := stockmeyer (h + 1 - M) V hnd _ 0 (j - 1) hw (by omega) (by omega) C hO hc
  omega

end DC

end MetaComplexity.Stockmeyer
