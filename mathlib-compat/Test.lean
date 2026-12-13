import Mathlib
import MetaComplexity

/-!
# The library next to Mathlib

Builds `MetaComplexity` (unchanged, Lean core only) together with Mathlib v4.36.0 and restates the
majority bound with Mathlib's `Finset` and `ℚ`. Run `lake exe cache get && lake build` here.
-/

#print axioms MetaComplexity.Stockmeyer.mcsp_majority
#print axioms MetaComplexity.Stockmeyer.DC.majority_bound

namespace StockmeyerMathlibTest
open MetaComplexity MetaComplexity.Stockmeyer

/-- Majority on `n` inputs, with the weight counted as a `Finset`. -/
def majTT (n t : ℕ) : Bool :=
  decide ((n + 1) / 2 ≤ ((Finset.range n).filter (fun i => t.testBit i = true)).card)

theorem wt_eq_length_filter : ∀ (V : List ℕ) (x : ℕ → Bool),
    wt V x = (V.filter (fun k => x k)).length
  | [], _ => rfl
  | k :: V, x => by
      simp only [wt, List.filter_cons]
      split <;> simp_all [wt_eq_length_filter V x]; omega

theorem wt_range_eq_card (n : ℕ) (x : ℕ → Bool) :
    wt (List.range n) x = ((Finset.range n).filter (fun i => x i = true)).card := by
  rw [wt_eq_length_filter, Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range,
    Multiset.filter_coe]
  simp

theorem majTT_eq (n : ℕ) : majTT n = symTT n (fun w => decide ((n + 1) / 2 ≤ w)) := by
  funext t
  unfold majTT symTT bits
  rw [wt_range_eq_card]

/-- Every circuit for majority on `n` inputs has at least `5n/2 − 5` gates. -/
theorem majority_lower_bound {n s : ℕ} (h : MCSP n (majTT n) s) :
    (5 : ℚ) / 2 * n - 5 ≤ s := by
  rw [majTT_eq] at h
  have := mcsp_majority h
  have h' : (5 * n : ℚ) ≤ 2 * s + 10 := by exact_mod_cast this
  linarith

#print axioms majority_lower_bound

end StockmeyerMathlibTest
