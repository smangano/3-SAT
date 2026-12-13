import MetaComplexity.Stockmeyer.Finish

set_option linter.deprecated false

/-!
# Case (B) of Stockmeyer's step

Top gate `A = x_I ⊕ x_J`, `x_J` read by a second gate. Build the ⊕-chains, pick the side whose end
is not below the other chain's end, collapse, substitute, and count.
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

variable {C : DC}

/-- Two distinct gates do not depend on each other both ways. -/
theorem dep_antisymm {g h : Nat} (h1 : C.dep (.gate g) (.gate h) = true)
    (h2 : C.dep (.gate h) (.gate g) = true) : g = h := by
  apply Classical.byContradiction; intro hne
  obtain ⟨h', hr, hd⟩ := C.dep_step _ h1 (by intro e; cases e; exact hne rfl)
  have := hr.srk_lt
  have := C.rank_le_of_dep _ hd
  have := C.rank_le_of_dep _ h2
  omega

/-- From the pre-collapse setting. -/
theorem caseB_pre {V : List Nat} (hnd : V.Nodup) (hO : C.Over V) {v : Nat → Bool}
    {t m k : Nat} (hc : C.Computes V v t) (hm : Win v m) (htm : t + (k + 1) ≤ m)
    (hmV : m + 3 + (k + 1) ≤ t + V.length) {A I J q : Nat} {c : Nat → Nat}
    (h : C.PreCollapse A I J q c) (hIV : I ∈ V) : C.CaseBResult V v t := by
  have hpos := h.cchain.pos
  obtain ⟨κ, hκ⟩ := h.chain_val (q - 1) (by omega)
  have hev : ∀ x, (C.collapse J q c h.cchain κ).eval x = C.eval x := collapse_eval h.cchain hκ
  have hOc := collapse_over h κ hO
  obtain ⟨ms, mw⟩ := collapse_measure h κ
  by_cases hclc : (C.collapse J q c h.cchain κ).Clean
  · by_cases hEA : (C.eL J c 0).src ≠ .gate A ∨ 2 ≤ q
    · have P := collapse_post h κ hO hclc hEA
      rcases P.finish hnd (fun x => by rw [hev]; exact hc x) hm htm hmV with
        ⟨Df, h1, h2, h3⟩ | ⟨D', h1, h2, h3, h4⟩
      · exact Or.inr (Or.inl ⟨J, P.hJ, I, P.hI, Ne.symm h.IJ, Df, h1, h2, by omega⟩)
      · refine Or.inr (Or.inr ⟨D', h1, fun x => by rw [h2, hev]; exact hc x, ?_⟩)
        rcases Nat.lt_or_ge D'.size C.size with e | e
        · exact Or.inl e
        · exact Or.inr ⟨by omega, by omega⟩
    · -- `q = 1` and the side input is `A`: the chain gate is `±x_I`
      have e0 : (C.eL J c 0).src = .gate A := by
        apply Classical.byContradiction; intro e; exact hEA (Or.inl e)
      have hq1 : q - 1 = 0 := by
        have : ¬ 2 ≤ q := fun e => hEA (Or.inr e)
        omega
      rw [hq1] at hκ
      obtain ⟨κA, hκA⟩ : ∃ b, b = xor (xor (C.gates A).a.neg (C.gates A).b.neg)
          ((C.gates A).op false false) := ⟨_, rfl⟩
      have svA : ∀ x, C.sv x (.gate A) = xor (xor (x I) (x J)) κA := by
        intro x
        rw [hκA, sv_gate, h.xorA]; unfold lv
        rcases h.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, sv_var, sv_var] <;>
          cases (C.gates A).a.neg <;> cases (C.gates A).b.neg <;> cases x I <;> cases x J <;>
          cases (C.gates A).op false false <;> rfl
      have hr0 := h.cchain.reach 0 hpos
      obtain ⟨D, h1, h2, h3⟩ := elim_unary hO hr0 ⟨.var I, false⟩ (by rw [dep_var]; simp)
        (by intro g e; cases e) (by intro k e; cases e; exact hIV)
        (by intro g hg; rw [dep_var] at hg; simp at hg)
        (fun b => xor b (xor κ (xor (C.eL J c 0).neg κA))) (by
          intro x
          rw [hκ x]
          simp only [esum, lv]
          rw [e0, svA, sv_var]
          cases x I <;> cases x J <;> cases κ <;> cases (C.eL J c 0).neg <;> cases κA <;> rfl)
      exact Or.inr (Or.inr ⟨D, h2, fun x => by rw [h3]; exact hc x, Or.inl (by omega)⟩)
  · obtain ⟨D, h1, h2, h3⟩ := exists_smaller hOc hclc
    exact Or.inr (Or.inr ⟨D, h2, fun x => by rw [h3, hev]; exact hc x, Or.inl (by omega)⟩)

/-- Case (B) with the top gate's variables named: `x_J` has a second reader `B`. -/
theorem caseB_IJ {V : List Nat} (hnd : V.Nodup) (hO : C.Over V) {v : Nat → Bool}
    {t m k : Nat} (hc : C.Computes V v t) (hm : Win v m) (htm : t + (k + 1) ≤ m)
    (hmV : m + 3 + (k + 1) ≤ t + V.length) (hcl : C.Clean)
    (h3 : ∀ i ∈ V, ∀ g1 g2 g3, C.Reach g1 → C.Reach g2 → C.Reach g3 → g1 ≠ g2 → g1 ≠ g3 →
      g2 ≠ g3 → C.Reads g1 i → C.Reads g2 i → C.Reads g3 i → False)
    (h2 : ∀ i ∈ V, ∀ G1 G2, C.Reach G1 → C.Reach G2 → G1 ≠ G2 → C.Reads G1 i → C.Reads G2 i →
      ¬ AndType (C.gates G1).op)
    {A I J B : Nat} (hA : C.Reach A)
    (hA_in : ((C.gates A).a.src = .var I ∧ (C.gates A).b.src = .var J) ∨
      ((C.gates A).a.src = .var J ∧ (C.gates A).b.src = .var I))
    (hIJ : I ≠ J) (hIV : I ∈ V) (hJV : J ∈ V) (hB : C.Reach B) (hBA : B ≠ A) (hBJ : C.Reads B J) :
    C.CaseBResult V v t := by
  have hAI : C.Reads A I := by
    rcases hA_in with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact Or.inl e1
    · exact Or.inr e2
  have hAJ : C.Reads A J := by
    rcases hA_in with ⟨-, e2⟩ | ⟨e1, -⟩
    · exact Or.inr e2
    · exact Or.inl e1
  have xorOf : ∀ i ∈ V, ∀ G1 G2, C.Reach G1 → C.Reach G2 → G1 ≠ G2 → C.Reads G1 i →
      C.Reads G2 i → XorType (C.gates G1).op := by
    intro i hi G1 G2 r1 r2 n12 d1 d2
    exact (op_cases _ (hcl G1 r1).2.2.2.1 (hcl G1 r1).2.2.2.2).resolve_right
      (h2 i hi G1 G2 r1 r2 n12 d1 d2)
  have only2 : ∀ i ∈ V, ∀ G1 G2, C.Reach G1 → C.Reach G2 → G1 ≠ G2 → C.Reads G1 i →
      C.Reads G2 i → ∀ g, C.Reach g → C.Reads g i → g = G1 ∨ g = G2 := by
    intro i hi G1 G2 r1 r2 n12 d1 d2 g hg dg
    apply Classical.byContradiction; intro hne
    exact h3 i hi G1 G2 g r1 r2 hg n12 (fun e => hne (Or.inl e.symm))
      (fun e => hne (Or.inr e.symm)) d1 d2 dg
  have hxA := xorOf J hJV A B hA hB (Ne.symm hBA) hAJ hBJ
  have hxB := xorOf J hJV B A hB hA hBA hBJ hAJ
  have onlyJ := only2 J hJV A B hA hB (Ne.symm hBA) hAJ hBJ
  obtain ⟨g0, hg0⟩ := out_gate hnd hc hm (by omega) (by omega)
  obtain ⟨q, c, hq, hc0, hnext, hstop⟩ := exists_chain B hB
  have hch : C.IsChain q c := ⟨hq, hc0 ▸ hB, hnext, hstop⟩
  have hCC : C.CChain A I J q c :=
    { clean := hcl, IJ := hIJ, reachA := hA, A_in := hA_in, xorA := hxA, cchain := hch,
      c0J := hc0 ▸ hBJ, c0A := hc0 ▸ hBA, xorc0 := hc0 ▸ hxB,
      onlyJ := fun g hg dg => hc0 ▸ onlyJ g hg dg }
  by_cases hI2 : ∃ B', C.Reach B' ∧ B' ≠ A ∧ C.Reads B' I
  · obtain ⟨B', hB', hB'A, hB'I⟩ := hI2
    have hxB' := xorOf I hIV B' A hB' hA hB'A hB'I hAI
    have onlyI := only2 I hIV A B' hA hB' (Ne.symm hB'A) hAI hB'I
    obtain ⟨p, b, hp, hb0, hbnext, hbstop⟩ := exists_chain B' hB'
    have hbch : C.IsChain p b := ⟨hp, hb0 ▸ hB', hbnext, hbstop⟩
    have TC : C.TwoChains A I J p q b c :=
      { clean := hcl, reachA := hA, readsI := hAI, readsJ := hAJ, IJ := hIJ, xorA := hxA,
        bchain := hbch, cchain := hch, b0I := hb0 ▸ hB'I, c0J := hc0 ▸ hBJ,
        b0A := hb0 ▸ hB'A, c0A := hc0 ▸ hBA, xorb0 := hb0 ▸ hxB', xorc0 := hc0 ▸ hxB,
        onlyI := fun g hg dg => hb0 ▸ onlyI g hg dg,
        onlyJ := fun g hg dg => hc0 ▸ onlyJ g hg dg, outGate := ⟨g0, hg0⟩ }
    have hnm := TC.no_merge hnd hc hm (by omega) (by omega) hIV hJV
    by_cases hside : C.dep (.gate (b (p - 1))) (.gate (c (q - 1))) = false
    · exact caseB_pre hnd hO hc hm htm hmV (TC.pre_two hnm hside) hIV
    · have hside' : C.dep (.gate (c (q - 1))) (.gate (b (p - 1))) = false := by
        apply Classical.byContradiction; intro h'
        simp only [Bool.not_eq_false] at hside h'
        exact hnm (q - 1) (by omega) (p - 1) (by omega) (dep_antisymm hside h')
      exact caseB_pre hnd hO hc hm htm hmV
        (TC.swap.pre_two (fun r hr l hl e => hnm l hl r hr e.symm) hside') hJV
  · have onlyI : ∀ g, C.Reach g → C.Reads g I → g = A := by
      intro g hg dg
      apply Classical.byContradiction; intro hne
      exact hI2 ⟨g, hg, hne, dg⟩
    exact caseB_pre hnd hO hc hm htm hmV (hCC.pre_one onlyI) hIV

/-- **Case (B)** of the step. -/
theorem caseB {V : List Nat} (hnd : V.Nodup) (hO : C.Over V) {v : Nat → Bool}
    {t m k : Nat} (hc : C.Computes V v t) (hm : Win v m) (htm : t + (k + 1) ≤ m)
    (hmV : m + 3 + (k + 1) ≤ t + V.length) (hcl : C.Clean)
    (h3 : ∀ i ∈ V, ∀ g1 g2 g3, C.Reach g1 → C.Reach g2 → C.Reach g3 → g1 ≠ g2 → g1 ≠ g3 →
      g2 ≠ g3 → C.Reads g1 i → C.Reads g2 i → C.Reads g3 i → False)
    (h2 : ∀ i ∈ V, ∀ G1 G2, C.Reach G1 → C.Reach G2 → G1 ≠ G2 → C.Reads G1 i → C.Reads G2 i →
      ¬ AndType (C.gates G1).op) :
    C.CaseBResult V v t := by
  obtain ⟨g0, hg0⟩ := out_gate hnd hc hm (by omega) (by omega)
  have hr0 : C.Reach g0 := by unfold Reach; rw [hg0]; exact C.dep_self _
  obtain ⟨A, hA, ⟨i, hi⟩, ⟨j, hj⟩⟩ := exists_top hcl g0 hr0
  have hij : i ≠ j := fun e => (hcl A hA).2.2.1 (by rw [hi, hj, e])
  have hiV : i ∈ V := (hO.2 A hA).1 i hi
  have hjV : j ∈ V := (hO.2 A hA).2 j hj
  obtain ⟨k', B, hk, hB, hBA, hBk⟩ :=
    exists_second_reader hnd hO hc hm (by omega) (by omega) hA hi hj hij
  rcases hk with e | e
  · subst e
    exact caseB_IJ hnd hO hc hm htm hmV hcl h3 h2 hA (Or.inr ⟨hi, hj⟩) (Ne.symm hij) hjV hiV
      hB hBA hBk
  · subst e
    exact caseB_IJ hnd hO hc hm htm hmV hcl h3 h2 hA (Or.inl ⟨hi, hj⟩) hij hiV hjV hB hBA hBk

end DC

end MetaComplexity.Stockmeyer
