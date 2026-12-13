import MetaComplexity.Stockmeyer.Subst

set_option linter.deprecated false

/-!
# Counting the eliminated gates (cases 1 and 2)

After the substitution, `A` and `N` are gone and every reader of `A` or `N` reads a constant.
Three readers give five gates. With two readers, one of them becomes constant (it reads both `A`
and `N`, or it is the ∧-type unique reader of `N`, for the right `e`), and its reader is a fifth.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

/-- A function with a window is not constant. -/
theorem eval_not_const {D : DC} {V : List Nat} (hnd : V.Nodup) {v : Nat → Bool} {t m : Nat}
    (hc : D.Computes V v t) (hm : Win v m) (htm : t ≤ m) (hmV : m + 3 ≤ t + V.length) (b : Bool) :
    ¬ ∀ x, D.eval x = b := by
  intro h
  have val : ∀ s, s ≤ 2 → v (m + s) = b := by
    intro s hs
    obtain ⟨x, hx, -⟩ := exists_wt V hnd (m + s - t) (by omega)
    have := hc x; rw [h x, hx, show t + (m + s - t) = m + s by omega] at this
    exact this.symm
  apply win_not_const hm
  have h0 := val 0 (by omega); have h1 := val 1 (by omega); have h2 := val 2 (by omega)
  simp only [Nat.add_zero] at h0
  exact ⟨h0.trans h1.symm, h1.trans h2.symm⟩

variable {D : DC} {V : List Nat} {A I J N : Nat} {E : Lit}

/-- Readers of `A` or `N`. -/
def Rd (D : DC) (A N G : Nat) : Prop := D.Reach G ∧ (D.RN G (.gate A) ∨ D.RN G (.gate N))

section
variable (P : D.Post V A I J N E)
include P

theorem Post.A_no_gate {g : Nat} : ¬ D.RN A (.gate g) := by
  unfold RN; rcases P.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2]

theorem Post.N_reads_gate {g : Nat} (h : D.RN N (.gate g)) : E.src = .gate g := by
  unfold RN at h; rw [P.N_a, P.N_b] at h
  rcases h with e | e
  · cases e
  · exact e

theorem Post.rd_ne {G : Nat} (h : D.Rd A N G) : G ≠ A ∧ G ≠ N := by
  constructor
  · intro e; subst e
    rcases h.2 with h' | h'
    · exact P.A_no_gate h'
    · exact P.A_no_gate h'
  · intro e; subst e
    rcases h.2 with h' | h'
    · exact P.EA (P.N_reads_gate h')
    · have := h'.rank_lt; omega

omit P in
/-- A gate that reads `N` is not read by `N`. -/
theorem Post.not_N_reads {G : Nat} (hG : D.RN G (.gate N)) : ¬ D.RN N (.gate G) := by
  intro h; have := h.rank_lt; have := hG.rank_lt; omega

theorem Post.reach_of_sub4 {e : Bool} {Df : DC} (hf : ∀ g, Df.Reach g → (sub4 P e).Reach g) :
    ∀ g, Df.Reach g → D.Reach g := fun g hg => sub4_reach P (hf g hg)

/-- Readers of `A` and `N` read constants after the substitution. -/
theorem Post.rd_const {G : Nat} (e : Bool) (h : D.Rd A N G) : (sub4 P e).ReadsConst G := by
  unfold ReadsConst; rw [sub4_gates P]; simp only
  rcases h.2 with (e1 | e1) | (e1 | e1)
  · exact Or.inl ⟨_, by rw [litmap_A P e1]⟩
  · exact Or.inr ⟨_, by rw [litmap_A P e1]⟩
  · exact Or.inl ⟨_, by rw [litmap_N P e1]⟩
  · exact Or.inr ⟨_, by rw [litmap_N P e1]⟩

theorem Post.sub4_RN {e : Bool} {H G : Nat} (hG : G ≠ A ∧ G ≠ N) (h : D.RN H (.gate G)) :
    (sub4 P e).RN H (.gate G) := by
  unfold RN; rw [sub4_gates P]; simp only
  rcases h with e1 | e1
  · exact Or.inl (by rw [litmap_gate P e1 hG.1 hG.2]; exact e1)
  · exact Or.inr (by rw [litmap_gate P e1 hG.1 hG.2]; exact e1)

theorem Post.sub4_out_gate {e : Bool} {G : Nat} (hG : G ≠ A ∧ G ≠ N) (h : D.out.src = .gate G) :
    (sub4 P e).out = D.out := by
  rw [sub4_out P]; exact litmap_gate P h hG.1 hG.2

/-- Window facts for the restriction. -/
theorem Post.win2 (hnd : V.Nodup) {t m k : Nat} (htm : t + (k + 1) ≤ m)
    (hmV : m + 3 + (k + 1) ≤ t + V.length) :
    ((V.erase J).erase I).Nodup ∧ t + 1 ≤ m ∧ m + 3 ≤ t + 1 + ((V.erase J).erase I).length := by
  have hI' : I ∈ V.erase J := (List.mem_erase_of_ne P.IJ).2 P.hI
  have h1 := List.length_erase_of_mem hI'
  have h2 := List.length_erase_of_mem P.hJ
  have := List.length_pos_of_mem hI'
  have := List.length_pos_of_mem P.hJ
  exact ⟨(hnd.erase J).erase I, by omega, by omega⟩

/-- `A` and `N` are not the output. -/
theorem Post.out_ne (hnd : V.Nodup) {v : Nat → Bool} {t m k : Nat} (hc : D.Computes V v t)
    (hm : Win v m) (htm : t + (k + 1) ≤ m) (hmV : m + 3 + (k + 1) ≤ t + V.length) :
    D.out.src ≠ .gate A ∧ D.out.src ≠ .gate N := by
  obtain ⟨hnd', w1, w2⟩ := P.win2 hnd htm hmV
  have hc4 := sub4_computes P hnd hc false
  constructor
  · intro ho
    apply eval_not_const hnd' hc4 hm w1 w2 (xor D.out.neg (D.cA I J A P.IJ))
    intro x; unfold eval; rw [sub4_out P, litmap_A P ho]; simp [lv]
  · intro ho
    apply eval_not_const hnd' hc4 hm w1 w2 (xor D.out.neg (cN (D := D) (N := N) false))
    intro x; unfold eval; rw [sub4_out P, litmap_N P ho]; simp [lv]

/-- **Endgame**: `G` (a reader of `N`) is constant after the substitution, and the readers of `A`
and `N` are `G` and `G'`. Then five gates disappear. -/
theorem Post.endgame (hnd : V.Nodup) {v : Nat → Bool} {t m k : Nat} (hc : D.Computes V v t)
    (hm : Win v m) (htm : t + (k + 1) ≤ m) (hmV : m + 3 + (k + 1) ≤ t + V.length)
    (e : Bool) {G G' : Nat} (hG : D.Rd A N G) (hGN : D.RN G (.gate N)) (hG' : D.Rd A N G')
    (hGG : G ≠ G') (cG : Bool) (hcG : ∀ x, (sub4 P e).sv x (.gate G) = cG) :
    ∃ Df : DC, Df.Over ((V.erase J).erase I) ∧ Df.Computes ((V.erase J).erase I) v (t + 1) ∧
      Df.size + 5 ≤ D.size := by
  obtain ⟨hnd', w1, w2⟩ := P.win2 hnd htm hmV
  have hc4 := sub4_computes P hnd hc e
  have hO4 := sub4_over P e
  have nG := P.rd_ne hG
  have nG' := P.rd_ne hG'
  -- `G` is not the output
  have hGout : D.out.src ≠ .gate G := by
    intro ho
    apply eval_not_const hnd' hc4 hm w1 w2 (xor D.out.neg cG)
    intro x; unfold eval; rw [P.sub4_out_gate nG ho]; unfold lv; rw [ho, hcG]
  obtain ⟨H, hH, hHG⟩ := exists_reader hG.1 hGout
  have nH : H ≠ A ∧ H ≠ N ∧ H ≠ G := by
    refine ⟨fun e => P.A_no_gate (e ▸ hHG), fun e => Post.not_N_reads hGN (e ▸ hHG), ?_⟩
    intro e; subst e; have := RN.rank_lt hHG; omega
  let D5 := (sub4 P e).killConst G cG
  have hc5 : D5.Computes ((V.erase J).erase I) v (t + 1) := fun x => by
    rw [killConst_eval hcG]; exact hc4 x
  have hO5 : D5.Over ((V.erase J).erase I) := killConst_over hO4
  have r5 : ∀ g, D5.Reach g → D.Reach g := fun g hg => sub4_reach P (killConst_reach hg)
  have nr5 : ∀ g, g = A ∨ g = N ∨ g = G → ¬ D5.Reach g := by
    rintro g (rfl | rfl | rfl) hg
    · exact sub4_not_reach_A P e (killConst_reach hg)
    · exact sub4_not_reach_N P e (killConst_reach hg)
    · exact killConst_not_reach hg
  have finish : ∀ (X : Nat) (Df : DC), D.Reach X → X ≠ A → X ≠ N → X ≠ G → X ≠ G' →
      G' ≠ A → G' ≠ N → (∀ g, Df.Reach g → D5.Reach g) → ¬ Df.Reach G' → ¬ Df.Reach X →
      Df.Over ((V.erase J).erase I) → (∀ x, Df.eval x = D5.eval x) →
      ∃ Df : DC, Df.Over ((V.erase J).erase I) ∧ Df.Computes ((V.erase J).erase I) v (t + 1) ∧
        Df.size + 5 ≤ D.size := by
    intro X Df hX x1 x2 x3 x4 y1 y2 hsub hnG' hnX hOf hev
    refine ⟨Df, hOf, fun x => by rw [hev]; exact hc5 x, ?_⟩
    have := size_add_le (C := D) (D := Df) [A, N, G, G', X]
      (by simp [P.A_ne_N, Ne.symm nG.1, Ne.symm nG.2, Ne.symm y1, Ne.symm y2, Ne.symm x1,
        Ne.symm x2, Ne.symm x3, Ne.symm x4, hGG])
      (fun g hg => r5 g (hsub g hg))
      (by simp [P.reachA, P.reachN, hG.1, hG'.1, hX])
      (by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact fun h => nr5 _ (Or.inl rfl) (hsub _ h)
        · exact fun h => nr5 _ (Or.inr (Or.inl rfl)) (hsub _ h)
        · exact fun h => nr5 _ (Or.inr (Or.inr rfl)) (hsub _ h)
        · exact hnG'
        · exact hnX)
    simpa using this
  have rc5G' : D5.ReadsConst G' := readsConst_replace (by intro c e; cases e) (P.rd_const e hG')
  by_cases hHG' : H = G'
  · -- `G'` reads `G` and `A` or `N`: it is constant too
    subst hHG'
    have hX : ∃ X, (X = A ∨ X = N) ∧ D.RN H (.gate X) := by
      rcases hG'.2 with h | h
      · exact ⟨A, Or.inl rfl, h⟩
      · exact ⟨N, Or.inr rfl, h⟩
    obtain ⟨X, hXAN, hHX⟩ := hX
    have hXG : X ≠ G := by
      intro e'
      rcases hXAN with h | h
      · exact nG.1 (e'.symm.trans h)
      · exact nG.2 (e'.symm.trans h)
    have hcl := (P.clean H hH).2.2.1
    have two := two_inputs hcl hHG hHX (by simp [Ne.symm hXG])
    -- both inputs of `H` are constants in `D5`
    have hconst : ∀ l : Lit, (l.src = .gate G ∨ l.src = .gate X) →
        ∃ c, (subLit (.gate G) ⟨.const cG, false⟩
          (subLit (.gate N) ⟨.const (cN (D := D) (N := N) e), false⟩
            (subLit (.var I) ⟨E.src, xor E.neg e⟩
              (subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩
                (subLit (.var J) ⟨.var I, true⟩ l))))).src = .const c := by
      intro l hl
      rcases hl with hl | hl
      · exact ⟨cG, by rw [litmap_gate P hl nG.1 nG.2, subLit_src_eq hl]⟩
      · rcases hXAN with h | h
        · rw [h] at hl; exact ⟨D.cA I J A P.IJ, by rw [litmap_A P hl]; simp⟩
        · rw [h] at hl; exact ⟨cN (D := D) (N := N) e, by rw [litmap_N P hl]; simp⟩
    have hga : ∃ c, (D5.gates H).a.src = .const c := by
      show ∃ c, (subLit (.gate G) ⟨.const cG, false⟩ ((sub4 P e).gates H).a).src = .const c
      rw [sub4_gates P]
      rcases two with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact hconst _ (Or.inl e1)
      · exact hconst _ (Or.inr e1)
    have hgb : ∃ c, (D5.gates H).b.src = .const c := by
      show ∃ c, (subLit (.gate G) ⟨.const cG, false⟩ ((sub4 P e).gates H).b).src = .const c
      rw [sub4_gates P]
      rcases two with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact hconst _ (Or.inr e2)
      · exact hconst _ (Or.inl e2)
    obtain ⟨ca, hca⟩ := hga
    obtain ⟨cb, hcb⟩ := hgb
    let cH := D5.sv (fun _ => false) (.gate H)
    have hcH : ∀ x, D5.sv x (.gate H) = cH := fun x => sv_const_const hca hcb x _
    have hHout : D.out.src ≠ .gate H := by
      intro ho
      apply eval_not_const hnd' hc5 hm w1 w2 (xor D.out.neg cH)
      intro x; unfold eval
      have : D5.out = D.out := by
        show subLit (.gate G) _ (sub4 P e).out = D.out
        rw [P.sub4_out_gate nG' ho, subLit_src_ne (by rw [ho]; simp [Ne.symm hGG])]
      rw [this]; unfold lv; rw [ho, hcH]
    obtain ⟨H', hH', hH'H⟩ := exists_reader hH hHout
    have nH' : H' ≠ A ∧ H' ≠ N ∧ H' ≠ G ∧ H' ≠ H := by
      refine ⟨fun e => P.A_no_gate (e ▸ hH'H), fun e => ?_, fun e => ?_, fun e => ?_⟩
      · have := RN.rank_lt (e ▸ hH'H); have := RN.rank_lt hHG; have := RN.rank_lt hGN; omega
      · have := RN.rank_lt (e ▸ hH'H); have := RN.rank_lt hHG; omega
      · have := RN.rank_lt (e ▸ hH'H); omega
    let D6 := D5.killConst H cH
    have rc6 : D6.ReadsConst H' := by
      apply killConst_readsConst
      have h1 := P.sub4_RN (e := e) nG' hH'H
      have h2 : D5.RN H' (.gate H) := by
        unfold RN at h1 ⊢
        show (subLit (.gate G) _ ((sub4 P e).gates H').a).src = _ ∨
          (subLit (.gate G) _ ((sub4 P e).gates H').b).src = _
        rcases h1 with e1 | e1
        · exact Or.inl (by rw [subLit_src_ne (by rw [e1]; simp [Ne.symm hGG]), e1])
        · exact Or.inr (by rw [subLit_src_ne (by rw [e1]; simp [Ne.symm hGG]), e1])
      rcases h2 with e1 | e1
      · exact Or.inl e1
      · exact Or.inr (Or.inl e1)
    obtain ⟨Df, h1, h2, h3, h4⟩ := elim_list [H'] D6 (by simpa using rc6) (killConst_over hO5)
    exact finish H' Df hH' nH'.1 nH'.2.1 nH'.2.2.1 nH'.2.2.2 nG'.1 nG'.2
      (fun g hg => killConst_reach (h1 g hg))
      (fun h => killConst_not_reach (h1 _ h)) (h2 H' (by simp)) h3
      (fun x => by rw [h4, killConst_eval hcH])
  · have rc5H : D5.ReadsConst H := by
      apply killConst_readsConst
      rcases P.sub4_RN (e := e) nG hHG with e1 | e1
      · exact Or.inl e1
      · exact Or.inr (Or.inl e1)
    obtain ⟨Df, h1, h2, h3, h4⟩ := elim_list [G', H] D5
      (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact rc5G'
          · exact rc5H) hO5
    exact finish H Df hH nH.1 nH.2.1 nH.2.2 hHG' nG'.1 nG'.2 h1 (h2 G' (by simp))
      (h2 H (by simp)) h3 h4

end

end DC

end MetaComplexity.Stockmeyer
