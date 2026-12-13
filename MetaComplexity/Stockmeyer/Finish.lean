import MetaComplexity.Stockmeyer.Var31

set_option linter.deprecated false

/-!
# Finishing case (B) from the post-collapse setting

Either five gates disappear when `x_J := ¬x_I` and `x_I := E ⊕ e`, or (case 3.2) an equivalent
circuit of no larger size has fewer two-variable gates.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {D : DC} {V : List Nat} {A I J N : Nat} {E : Lit}

section
variable (P : D.Post V A I J N E)
include P

/-- **The end of case (B).** -/
theorem Post.finish (hnd : V.Nodup) {v : Nat → Bool} {t m k : Nat} (hc : D.Computes V v t)
    (hm : Win v m) (htm : t + (k + 1) ≤ m) (hmV : m + 3 + (k + 1) ≤ t + V.length) :
    (∃ Df : DC, Df.Over ((V.erase J).erase I) ∧ Df.Computes ((V.erase J).erase I) v (t + 1) ∧
      Df.size + 5 ≤ D.size) ∨
    (∃ D' : DC, D'.Over V ∧ (∀ x, D'.eval x = D.eval x) ∧ D'.size ≤ D.size ∧
      D'.wires < D.wires) := by
  have hAN := P.A_ne_N
  obtain ⟨hAo, hNo⟩ := P.out_ne hnd hc hm htm hmV
  -- case 1: three readers
  by_cases h3 : ∃ G1 G2 G3, D.Rd A N G1 ∧ D.Rd A N G2 ∧ D.Rd A N G3 ∧ G1 ≠ G2 ∧ G1 ≠ G3 ∧
      G2 ≠ G3
  · obtain ⟨G1, G2, G3, r1, r2, r3, n12, n13, n23⟩ := h3
    left
    have hc4 := sub4_computes P hnd hc false
    obtain ⟨Df, h1, h2, h3, h4⟩ := elim_list [G1, G2, G3] (sub4 P false)
      (by
        intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact P.rd_const false r1
        · exact P.rd_const false r2
        · exact P.rd_const false r3) (sub4_over P false)
    refine ⟨Df, h3, fun x => by rw [h4]; exact hc4 x, ?_⟩
    have e1 := P.rd_ne r1
    have e2 := P.rd_ne r2
    have e3 := P.rd_ne r3
    have := size_add_le (C := D) (D := Df) [A, N, G1, G2, G3]
      (by simp [hAN, Ne.symm e1.1, Ne.symm e1.2, Ne.symm e2.1, Ne.symm e2.2, Ne.symm e3.1,
        Ne.symm e3.2, n12, n13, n23])
      (fun g hg => sub4_reach P (h1 g hg))
      (by simp [P.reachA, P.reachN, r1.1, r2.1, r3.1])
      (by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact fun h => sub4_not_reach_A P false (h1 _ h)
        · exact fun h => sub4_not_reach_N P false (h1 _ h)
        · exact h2 _ (by simp)
        · exact h2 _ (by simp)
        · exact h2 _ (by simp))
    simpa using this
  -- some gate reads both `A` and `N`
  by_cases hboth : ∃ G, D.Rd A N G ∧ D.RN G (.gate A) ∧ D.RN G (.gate N)
  · obtain ⟨G, hG, hGA, hGN⟩ := hboth
    have nG := P.rd_ne hG
    by_cases hoth : ∃ G', D.Rd A N G' ∧ G ≠ G'
    · obtain ⟨G', hG', hGG⟩ := hoth
      left
      have two := two_inputs (P.clean G hG.1).2.2.1 hGA hGN (by simp [hAN])
      have hconst : ∀ l : Lit, (l.src = .gate A ∨ l.src = .gate N) →
          ∃ c, (subLit (.gate N) ⟨.const (cN (D := D) (N := N) false), false⟩
            (subLit (.var I) ⟨E.src, xor E.neg false⟩
              (subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩
                (subLit (.var J) ⟨.var I, true⟩ l)))).src = .const c := by
        intro l hl
        rcases hl with hl | hl
        · exact ⟨D.cA I J A P.IJ, by rw [litmap_A P hl]⟩
        · exact ⟨cN (D := D) (N := N) false, by rw [litmap_N P hl]⟩
      have hga : ∃ c, ((sub4 P false).gates G).a.src = .const c := by
        rw [sub4_gates P]
        rcases two with ⟨e1, -⟩ | ⟨e1, -⟩
        · exact hconst _ (Or.inl e1)
        · exact hconst _ (Or.inr e1)
      have hgb : ∃ c, ((sub4 P false).gates G).b.src = .const c := by
        rw [sub4_gates P]
        rcases two with ⟨-, e2⟩ | ⟨-, e2⟩
        · exact hconst _ (Or.inr e2)
        · exact hconst _ (Or.inl e2)
      obtain ⟨ca, hca⟩ := hga
      obtain ⟨cb, hcb⟩ := hgb
      exact P.endgame hnd hc hm htm hmV false hG hGN hG' hGG _
        (fun x => sv_const_const hca hcb x (fun _ => false))
    · have huniq : ∀ X, D.Rd A N X → X = G := by
        intro X hX; apply Classical.byContradiction; intro hne; exact hoth ⟨X, hX, Ne.symm hne⟩
      cases hE : E.src with
      | gate Pg => exact Or.inr (P.rewire hG hGA hGN huniq hE hAo)
      | var l => exact (P.var_contra hnd hc hm htm hmV hG hGA hGN huniq hE).elim
      | const c => exact ((P.clean N P.reachN).2.1 c (by rw [P.N_b]; exact hE)).elim
  -- the readers of `A` and `N` are different
  left
  obtain ⟨GA, hGAr, hGAA⟩ := exists_reader P.reachA hAo
  obtain ⟨GN, hGNr, hGNN⟩ := exists_reader P.reachN hNo
  have rA : D.Rd A N GA := ⟨hGAr, Or.inl hGAA⟩
  have rN : D.Rd A N GN := ⟨hGNr, Or.inr hGNN⟩
  have hne : GN ≠ GA := by
    intro e; subst e; exact hboth ⟨GN, rN, hGAA, hGNN⟩
  have huniq : ∀ G', D.Reach G' → D.RN G' (.gate N) → G' = GN := by
    intro G' hG' hG'N
    apply Classical.byContradiction; intro h1
    have h2 : G' ≠ GA := by
      intro e; subst e; exact hboth ⟨G', rA, hGAA, hG'N⟩
    exact h3 ⟨G', GN, GA, ⟨hG', Or.inr hG'N⟩, rN, rA, h1, h2, hne⟩
  have nx := P.stop hNo GN hGNr hGNN huniq
  have hcl := P.clean GN hGNr
  obtain ⟨α, β, γ, hop⟩ := (op_cases _ hcl.2.2.2.1 hcl.2.2.2.2).resolve_left nx
  let o := (D.gates N).op false false
  -- choose `e` so that the `N`-input of `GN` takes the controlling value
  obtain ⟨e, hcG⟩ : ∃ e, ∀ x, (sub4 P e).sv x (.gate GN) = γ := by
    rcases hGNN with h | h
    · refine ⟨!(xor (xor (D.gates GN).a.neg α) o), fun x => ?_⟩
      rw [sv_gate, sub4_gates P]; simp only; rw [litmap_N P h]; unfold lv; rw [hop]
      simp [cN, o]
    · refine ⟨!(xor (xor (D.gates GN).b.neg β) o), fun x => ?_⟩
      rw [sv_gate, sub4_gates P]; simp only; rw [litmap_N P h]; unfold lv; rw [hop]
      simp [cN, o]
  exact P.endgame hnd hc hm htm hmV e rN hGNN rA hne γ hcG

end

end DC

end MetaComplexity.Stockmeyer
