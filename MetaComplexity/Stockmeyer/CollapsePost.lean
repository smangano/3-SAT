import MetaComplexity.Stockmeyer.CollapseProps

set_option linter.deprecated false

/-!
# The collapsed circuit has everything case (B) needs

`Post D V A I J N E`: `A = x_I ⊕ x_J`, `N = x_J ⊕ E` (both ⊕-type, reachable), `x_J` is read only
by `A` and `N`, no gate below `E` reads `x_I` or `x_J` except `A`, and `N` does not continue into
an ⊕-chain.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

/-- The setting after the collapse. -/
structure Post (D : DC) (V : List Nat) (A I J N : Nat) (E : Lit) : Prop where
  over : D.Over V
  clean : D.Clean
  IJ : I ≠ J
  hI : I ∈ V
  hJ : J ∈ V
  reachA : D.Reach A
  A_in : ((D.gates A).a.src = .var I ∧ (D.gates A).b.src = .var J) ∨
    ((D.gates A).a.src = .var J ∧ (D.gates A).b.src = .var I)
  xorA : XorType (D.gates A).op
  reachN : D.Reach N
  N_a : (D.gates N).a = ⟨.var J, false⟩
  N_b : (D.gates N).b = E
  xorN : XorType (D.gates N).op
  EI : E.src ≠ .var I
  EJ : E.src ≠ .var J
  EA : E.src ≠ .gate A
  onlyJ : ∀ g, D.Reach g → D.Reads g J → g = A ∨ g = N
  avoid : ∀ g, D.dep (.gate g) E.src = true → D.Reads g I ∨ D.Reads g J → g = A
  stop : D.out.src ≠ .gate N → ∀ G, D.Reach G → D.RN G (.gate N) →
    (∀ G', D.Reach G' → D.RN G' (.gate N) → G' = G) → ¬ XorType (D.gates G).op

/-- `u` is a variable. -/
def IsVar (u : Src) : Prop := ∃ k, u = .var k

theorem vv_le {G G' : Gate} (h : IsVar G.a.src → IsVar G.b.src → IsVar G'.a.src ∧ IsVar G'.b.src) :
    vv G ≤ vv G' := by
  unfold vv
  cases ha : G.a.src <;> cases hb : G.b.src <;> simp only [Nat.zero_le]
  obtain ⟨⟨k, e1⟩, ⟨l, e2⟩⟩ := h ⟨_, ha⟩ ⟨_, hb⟩
  rw [e1, e2]; exact Nat.le_refl _

theorem isVar_subLit {g N : Nat} {l : Lit} :
    IsVar (subLit (.gate g) ⟨.gate N, false⟩ l).src ↔ IsVar l.src := by
  rw [subLit_src]
  split
  · next e =>
    rw [e]
    constructor
    · intro ⟨_, h⟩; cases h
    · intro ⟨_, h⟩; cases h
  · exact Iff.rfl

theorem var_of_subLit {g N k : Nat} {l : Lit} (h : (subLit (.gate g) ⟨.gate N, false⟩ l).src = .var k) :
    l.src = .var k := by
  rw [subLit_src] at h; split at h
  · cases h
  · exact h

theorem subLit_var_lit {g N k : Nat} {n : Bool} :
    subLit (.gate g) ⟨.gate N, false⟩ ⟨.var k, n⟩ = ⟨.var k, n⟩ := subLit_src_ne (by simp)

variable {C : DC} {A I J q : Nat} {c : Nat → Nat}

section
variable (h : C.PreCollapse A I J q c) (κ : Bool)

/-- Size and wires do not grow. -/
theorem collapse_measure :
    (C.collapse J q c h.cchain κ).size ≤ C.size ∧ (C.collapse J q c h.cchain κ).wires ≤ C.wires := by
  have hC := h.toCChain
  have hpos := h.cchain.pos
  let φ : Nat → Nat := fun g => if C.slots ≤ g then c (g - C.slots) else g
  have hlt : ∀ g, (C.collapse J q c h.cchain κ).Reach g → g < C.slots + q := fun g hg => by
    have := (C.collapse J q c h.cchain κ).reach_lt hg; rwa [collapse_slots] at this
  have hr : ∀ g, (C.collapse J q c h.cchain κ).Reach g → C.Reach (φ g) := by
    intro g hg
    simp only [φ]; split
    · exact h.cchain.reach _ (by have := hlt g hg; omega)
    · exact collapse_reach_old hC κ (by omega) hg
  have hinj : ∀ g g', (C.collapse J q c h.cchain κ).Reach g →
      (C.collapse J q c h.cchain κ).Reach g' → φ g = φ g' → g = g' := by
    intro g g' hg hg' e
    have h1 := hlt g hg; have h2 := hlt g' hg'
    simp only [φ] at e
    split at e <;> split at e
    · have := h.cchain.inj (by omega) (by omega) e; omega
    · exact absurd hg' (e ▸ collapse_not_reach_chain hC κ _ (by omega))
    · exact absurd hg (e ▸ collapse_not_reach_chain hC κ _ (by omega))
    · exact e
  have hw : ∀ g, (C.collapse J q c h.cchain κ).Reach g →
      vv ((C.collapse J q c h.cchain κ).gates g) ≤ vv (C.gates (φ g)) := by
    intro g hg
    have h1 := hlt g hg
    rw [collapse_gates hC κ]
    apply vv_le
    simp only [isVar_subLit]
    simp only [φ]; split
    · next hs =>
      obtain ⟨j, rfl⟩ : ∃ j, g = C.slots + j := ⟨g - C.slots, by omega⟩
      rw [colExt_gates_new _ κ (by omega), show C.slots + j - C.slots = j by omega]
      have c0 : IsVar (C.eL J c 0).src → IsVar (C.gates (c 0)).a.src ∧ IsVar (C.gates (c 0)).b.src := by
        intro hv
        rcases otherLit_cases (hC.chainIn_RN hpos) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, show (C.gates (c 0)).b = C.eL J c 0 from e2]; exact ⟨⟨J, by simp [chainIn]⟩, hv⟩
        · rw [e1, show (C.gates (c 0)).a = C.eL J c 0 from e2]; exact ⟨hv, ⟨J, by simp [chainIn]⟩⟩
      unfold colG; split
      · simp only
        unfold Plit; split
        · intro ha _; have : j = 0 := by omega
          subst this; exact c0 ha
        · intro ha; obtain ⟨_, e⟩ := ha; cases e
      · simp only
        unfold Plit; split
        · intro _ hb; have : j = 0 := by omega
          subst this; exact c0 hb
        · intro _ hb; obtain ⟨_, e⟩ := hb; cases e
    · next hs =>
      rw [colExt_gates_old _ κ (by omega)]; exact fun a b => ⟨a, b⟩
  have := size_wires_le φ hr hinj hw
  exact ⟨this.1, this.2.1⟩

/-- The collapsed circuit reads only variables of `V`. -/
theorem collapse_over {V : List Nat} (hO : C.Over V) : (C.collapse J q c h.cchain κ).Over V := by
  have hC := h.toCChain
  have hpos := h.cchain.pos
  have eLV : ∀ r k, r < q → (C.eL J c r).src = .var k → k ∈ V := by
    intro r k hr e
    have := hC.eL_RN r; rw [e] at this
    rcases this with e' | e'
    · exact (hO.2 _ (h.cchain.reach r hr)).1 k e'
    · exact (hO.2 _ (h.cchain.reach r hr)).2 k e'
  have JV : J ∈ V := by
    rcases h.c0J with e | e
    · exact (hO.2 _ h.cchain.reach0).1 J e
    · exact (hO.2 _ h.cchain.reach0).2 J e
  have newV : ∀ j k, j < q → ((C.colG J q c κ j).a.src = .var k ∨ (C.colG J q c κ j).b.src = .var k) →
      k ∈ V := by
    intro j k hj e
    have PV : ∀ r, (C.Plit J c r).src = .var k → k ∈ V := by
      intro r e; unfold Plit at e; split at e
      · exact eLV 0 k hpos e
      · cases e
    unfold colG at e; split at e
    · rcases e with e | e
      · exact PV _ e
      · exact eLV _ k (by omega) e
    · rcases e with e | e
      · cases e; exact JV
      · exact PV _ e
  have hlt : ∀ g, (C.collapse J q c h.cchain κ).Reach g → g < C.slots + q := fun g hg => by
    have := (C.collapse J q c h.cchain κ).reach_lt hg; rwa [collapse_slots] at this
  refine ⟨?_, ?_⟩
  · intro k e
    rw [collapse_out hC κ] at e
    exact hO.1 k (var_of_subLit e)
  · intro g hg
    rw [collapse_gates hC κ]
    by_cases hs : g < C.slots
    · rw [colExt_gates_old _ κ hs]
      have := hO.2 g (collapse_reach_old hC κ hs hg)
      exact ⟨fun k e => this.1 k (var_of_subLit e), fun k e => this.2 k (var_of_subLit e)⟩
    · obtain ⟨j, rfl⟩ : ∃ j, g = C.slots + j := ⟨g - C.slots, by omega⟩
      have hj : j < q := by have := hlt _ hg; omega
      rw [colExt_gates_new _ κ hj]
      exact ⟨fun k e => newV j k hj (Or.inl (var_of_subLit e)),
        fun k e => newV j k hj (Or.inr (var_of_subLit e))⟩

end

theorem subLit_src_var {g k : Nat} {L l : Lit} (e : l.src = .var k) :
    (subLit (.gate g) L l).src = .var k := by rw [subLit_src_ne (by rw [e]; simp)]; exact e

theorem CChain.Plit_ne_chain (h : C.CChain A I J q c) {r : Nat} (hr : r < q) (r' : Nat) :
    (C.Plit J c r').src ≠ .gate (c r) := by
  unfold Plit; split
  · exact h.eL_ne_chain hr h.cchain.pos
  · intro e; simp at e; have := chain_lt h hr; omega

/-- The new gates other than `N` read neither `x_I` nor `x_J`. -/
theorem PreCollapse.P_not_reads (h : C.PreCollapse A I J q c) {j k : Nat} (hj : j + 1 < q)
    (hk : k = I ∨ k = J) (κ : Bool) :
    ¬ ((C.colG J q c κ j).a.src = .var k ∨ (C.colG J q c κ j).b.src = .var k) := by
  have hC := h.toCChain
  have eLk : ∀ r, r < q → (C.eL J c r).src ≠ .var k := by
    intro r hr e
    rcases hk with rfl | rfl
    · exact h.noI r hr e
    · have hrd := hC.eL_RN r; rw [e] at hrd
      rcases h.onlyJ (c r) (h.cchain.reach r hr) hrd with e' | e'
      · exact hC.c_ne_A hr e'
      · have := h.cchain.inj hr h.cchain.pos e'; subst this
        exact hC.eL_ne hr (by rw [e]; simp [chainIn])
  unfold colG; rw [if_pos hj]; simp only
  rintro (e | e)
  · unfold Plit at e; split at e
    · exact eLk 0 h.cchain.pos e
    · cases e
  · exact eLk _ hj e

section
variable (h : C.PreCollapse A I J q c) (κ : Bool)

theorem collapse_gates_old {g : Nat} (hg : g < C.slots) :
    (C.collapse J q c h.cchain κ).gates g =
      { op := (C.gates g).op,
        a := subLit (.gate (c (q - 1))) ⟨.gate (C.slots + (q - 1)), false⟩ (C.gates g).a,
        b := subLit (.gate (c (q - 1))) ⟨.gate (C.slots + (q - 1)), false⟩ (C.gates g).b } := by
  rw [collapse_gates h.toCChain κ, colExt_gates_old _ κ hg]

theorem collapse_reads_old {g k : Nat} (hg : g < C.slots) :
    (C.collapse J q c h.cchain κ).Reads g k ↔ C.Reads g k := by
  unfold Reads; rw [collapse_gates_old h κ hg]; simp only
  constructor
  · rintro (e | e)
    · exact Or.inl (var_of_subLit e)
    · exact Or.inr (var_of_subLit e)
  · rintro (e | e)
    · exact Or.inl (subLit_src_var e)
    · exact Or.inr (subLit_src_var e)

theorem collapse_gates_N : (C.collapse J q c h.cchain κ).gates (C.slots + (q - 1)) =
    ⟨fun p r => xor (xor p r) κ, ⟨.var J, false⟩, C.Plit J c q⟩ := by
  have hpos := h.cchain.pos
  rw [collapse_gates h.toCChain κ, colExt_gates_new _ κ (by omega)]
  unfold colG; rw [if_neg (by omega)]
  simp only [subLit_var_lit]
  rw [subLit_src_ne (h.toCChain.Plit_ne_chain (show q - 1 < q by omega) q)]

/-- **The collapsed circuit is in the `Post` setting.** -/
theorem collapse_post {V : List Nat} (hO : C.Over V) (hcl : (C.collapse J q c h.cchain κ).Clean)
    (hEA : (C.eL J c 0).src ≠ .gate A ∨ 2 ≤ q) :
    (C.collapse J q c h.cchain κ).Post V A I J (C.slots + (q - 1)) (C.Plit J c q) := by
  have hC := h.toCChain
  have hpos := h.cchain.pos
  have hAlt := C.reach_lt h.reachA
  have hA_in := h.A_in
  have hIV : I ∈ V := by
    rcases hA_in with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact (hO.2 A h.reachA).1 I e1
    · exact (hO.2 A h.reachA).2 I e2
  have hJV : J ∈ V := by
    rcases hA_in with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact (hO.2 A h.reachA).2 J e2
    · exact (hO.2 A h.reachA).1 J e1
  have hlt : ∀ g, (C.collapse J q c h.cchain κ).Reach g → g < C.slots + q := fun g hg => by
    have := (C.collapse J q c h.cchain κ).reach_lt hg; rwa [collapse_slots] at this
  have hEeq : ∀ g, (C.collapse J q c h.cchain κ).dep (.gate g) (C.Plit J c q).src =
      (C.colExt J q c h.cchain κ).dep (.gate g) (C.Plit J c q).src := fun g =>
    collapse_dep_N_eq hC κ _ _ (colExt_dep_end _ κ q (by omega) (Nat.le_refl _))
  refine
    { over := collapse_over h κ hO
      clean := hcl
      IJ := h.IJ
      hI := hIV
      hJ := hJV
      reachA := collapse_reach_of hC κ hAlt h.reachA (fun r hr e => hC.c_ne_A hr e.symm)
      A_in := ?_
      xorA := ?_
      reachN := collapse_reach_N hC κ
      N_a := by rw [collapse_gates_N h κ]
      N_b := by rw [collapse_gates_N h κ]
      xorN := ?_
      EI := ?_
      EJ := ?_
      EA := ?_
      onlyJ := ?_
      avoid := ?_
      stop := ?_ }
  · rw [collapse_gates_old h κ hAlt]; simp only
    rcases hA_in with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨subLit_src_var e1, subLit_src_var e2⟩
    · exact Or.inr ⟨subLit_src_var e1, subLit_src_var e2⟩
  · rw [collapse_gates_old h κ hAlt]; exact h.xorA
  · rw [collapse_gates_N h κ]; intro p r; cases p <;> cases r <;> cases κ <;> rfl
  · unfold Plit; split
    · exact h.noI 0 hpos
    · simp
  · unfold Plit; split
    · exact fun e => hC.eL_ne hpos (by rw [e]; simp [chainIn])
    · simp
  · unfold Plit; split
    · rcases hEA with e | e
      · exact e
      · omega
    · intro e; simp at e; omega
  · intro g hg hJ
    by_cases hs : g < C.slots
    · rw [collapse_reads_old h κ hs] at hJ
      rcases h.onlyJ g (collapse_reach_old hC κ hs hg) hJ with e | e
      · exact Or.inl e
      · subst e; exact absurd hg (collapse_not_reach_chain hC κ 0 hpos)
    · obtain ⟨j, rfl⟩ : ∃ j, g = C.slots + j := ⟨g - C.slots, by omega⟩
      have hj : j < q := by have := hlt _ hg; omega
      by_cases hj1 : j + 1 < q
      · exfalso
        unfold Reads at hJ
        rw [collapse_gates hC κ, colExt_gates_new _ κ hj] at hJ
        simp only at hJ
        apply h.P_not_reads hj1 (Or.inr rfl) κ
        rcases hJ with e | e
        · exact Or.inl (var_of_subLit e)
        · exact Or.inr (var_of_subLit e)
      · exact Or.inr (by congr 1; omega)
  · intro g hd hIJ
    rw [hEeq] at hd
    by_cases hs : g < C.slots
    · obtain ⟨r', h1, h2⟩ := conePlit_old hC κ hs q (by omega) (Nat.le_refl _) hd
      refine h.avoid r' h1 g h2 ?_
      rcases hIJ with e | e
      · exact Or.inl ((collapse_reads_old h κ hs).1 e)
      · exact Or.inr ((collapse_reads_old h κ hs).1 e)
    · exfalso
      have hgl := (C.colExt J q c h.cchain κ).dep_gate_lt _ hd (fun h' e => by
        unfold Plit at e; split at e
        · have := eL_lt e; rw [colExt_slots]; omega
        · simp at e; rw [colExt_slots]; omega)
      rw [colExt_slots] at hgl
      obtain ⟨j, rfl⟩ : ∃ j, g = C.slots + j := ⟨g - C.slots, by omega⟩
      by_cases hj1 : j + 1 < q
      · have hrd : (C.colG J q c κ j).a.src = .var I ∨ (C.colG J q c κ j).b.src = .var I ∨
            (C.colG J q c κ j).a.src = .var J ∨ (C.colG J q c κ j).b.src = .var J := by
          unfold Reads at hIJ
          rw [collapse_gates hC κ, colExt_gates_new _ κ (by omega)] at hIJ
          simp only at hIJ
          rcases hIJ with (e | e) | (e | e)
          · exact Or.inl (var_of_subLit e)
          · exact Or.inr (Or.inl (var_of_subLit e))
          · exact Or.inr (Or.inr (Or.inl (var_of_subLit e)))
          · exact Or.inr (Or.inr (Or.inr (var_of_subLit e)))
        rcases hrd with e | e | e | e
        · exact h.P_not_reads hj1 (Or.inl rfl) κ (Or.inl e)
        · exact h.P_not_reads hj1 (Or.inl rfl) κ (Or.inr e)
        · exact h.P_not_reads hj1 (Or.inr rfl) κ (Or.inl e)
        · exact h.P_not_reads hj1 (Or.inr rfl) κ (Or.inr e)
      · have hjq : j = q - 1 := by omega
        subst hjq
        have hN : (C.colExt J q c h.cchain κ).RN (C.slots + (q - 1)) (C.Plit J c q).src := by
          right; rw [colExt_gates_new _ κ (by omega)]; unfold colG; rw [if_neg (by omega)]
        have := (C.colExt J q c h.cchain κ).dep_false_of_srk_lt _ hN.srk_lt
        rw [this] at hd; exact Bool.noConfusion hd
  · intro hout G hG hrd huniq hx
    have hcq := chain_lt hC (show q - 1 < q by omega)
    -- `G` is an old gate that read the end of the chain
    have hGold : G < C.slots := by
      refine Classical.byContradiction fun hs => ?_
      obtain ⟨j, rfl⟩ : ∃ j, G = C.slots + j := ⟨G - C.slots, by omega⟩
      have hj : j < q := by have := hlt _ hG; omega
      unfold RN at hrd
      rw [collapse_gates hC κ, colExt_gates_new _ κ hj] at hrd
      simp only at hrd
      have notN : ∀ l : Lit, l.src ≠ .gate (c (q - 1)) →
          (∀ g', l.src = .gate g' → g' < C.slots + (q - 1)) →
          (subLit (.gate (c (q - 1))) ⟨.gate (C.slots + (q - 1)), false⟩ l).src ≠
            .gate (C.slots + (q - 1)) := by
        intro l hne hl e
        rw [subLit_src_ne hne] at e
        have := hl _ e; omega
      have hq1 : q - 1 < q := by omega
      have Pok : ∀ r, r ≤ q → ∀ g', (C.Plit J c r).src = .gate g' → g' < C.slots + (q - 1) := by
        intro r hr g' e; unfold Plit at e; split at e
        · have := eL_lt e; omega
        · simp at e; omega
      have eok : ∀ r g', (C.eL J c r).src = .gate g' → g' < C.slots + (q - 1) := by
        intro r g' e; have := eL_lt e; omega
      unfold colG at hrd; split at hrd
      · rcases hrd with e | e
        · exact notN _ (hC.Plit_ne_chain hq1 _) (Pok _ (by omega)) e
        · exact notN _ (hC.eL_ne_chain hq1 (by omega)) (eok _) e
      · rcases hrd with e | e
        · exact notN ⟨.var J, false⟩ (by simp) (fun _ e => by cases e) e
        · exact notN _ (hC.Plit_ne_chain hq1 _) (Pok q (Nat.le_refl _)) e
    have toC : ∀ G', G' < C.slots → (C.collapse J q c h.cchain κ).RN G' (.gate (C.slots + (q - 1))) →
        C.RN G' (.gate (c (q - 1))) := by
      intro G' hs e
      unfold RN at e; rw [collapse_gates_old h κ hs] at e; simp only at e
      rcases e with e | e
      · left; rw [subLit_src] at e; split at e
        · next e' => exact e'
        · next e' => have := C.bnda G' _ e; omega
      · right; rw [subLit_src] at e; split at e
        · next e' => exact e'
        · next e' => have := C.bndb G' _ e; omega
    apply hC.cchain.stop G
    refine ⟨?_, collapse_reach_old hC κ hGold hG, toC G hGold hrd, ?_, ?_⟩
    · intro e; apply hout; rw [collapse_out hC κ, subLit_src_eq e]
    · intro G' hG' hrd'
      have hG'lt := C.reach_lt hG'
      apply huniq G' _ _
      · apply collapse_reach_of hC κ hG'lt hG'
        intro r hr e; subst e
        have := hrd'.rank_lt
        have := hC.cchain.rank_le (show r ≤ q - 1 by omega) (by omega)
        omega
      · unfold RN; rw [collapse_gates_old h κ hG'lt]; simp only
        rcases hrd' with e | e
        · exact Or.inl (by rw [subLit_src_eq e])
        · exact Or.inr (by rw [subLit_src_eq e])
    · rw [collapse_gates_old h κ hGold] at hx; exact hx

end

end DC

end MetaComplexity.Stockmeyer
