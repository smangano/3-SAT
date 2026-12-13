import MetaComplexity.Stockmeyer.Collapse

set_option linter.deprecated false

/-!
# Properties of the collapsed circuit
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC} {A I J q : Nat} {c : Nat → Nat}

theorem CChain.eL_ne_chain (h : C.CChain A I J q c) {r r' : Nat} (hr : r < q) (hr' : r' < q) :
    (C.eL J c r').src ≠ .gate (c r) := by
  intro e
  have hrd := h.eL_RN r'
  rw [e] at hrd
  have hlt := hrd.rank_lt
  by_cases hr1 : r + 1 < q
  · have := h.cchain.uniq hr1 (h.cchain.reach r' hr') hrd
    have := h.cchain.inj hr' hr1 this
    subst this
    apply h.eL_ne hr'
    rw [e]; simp [chainIn]
  · have := h.cchain.rank_le (show r' ≤ r by omega) hr
    omega

/-- Gates below chain gate `c r`: chain gates or gates below a side input. -/
theorem CChain.cone_chain (h : C.CChain A I J q c) {g : Nat} :
    ∀ r, r < q → C.dep (.gate g) (.gate (c r)) = true →
      (∃ r', r' ≤ r ∧ g = c r') ∨ (∃ r', r' ≤ r ∧ C.dep (.gate g) (C.eL J c r').src = true) := by
  intro r hr hd
  induction r with
  | zero =>
    rw [dep_gate] at hd
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
    rcases otherLit_cases (h.chainIn_RN hr) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rw [e1] at hd <;> simp only [chainIn, ite_true, dep_var] at hd
    · rcases hd with (e | e) | e
      · exact Or.inl ⟨0, Nat.le_refl _, by cases e; rfl⟩
      · simp at e
      · rw [show (C.gates (c 0)).b = C.eL J c 0 from e2] at e; exact Or.inr ⟨0, Nat.le_refl _, e⟩
    · rcases hd with (e | e) | e
      · exact Or.inl ⟨0, Nat.le_refl _, by cases e; rfl⟩
      · rw [show (C.gates (c 0)).a = C.eL J c 0 from e2] at e; exact Or.inr ⟨0, Nat.le_refl _, e⟩
      · simp at e
  | succ r ih =>
    rw [dep_gate] at hd
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
    have up : C.dep (.gate g) (.gate (c r)) = true →
        (∃ r', r' ≤ r + 1 ∧ g = c r') ∨ (∃ r', r' ≤ r + 1 ∧ C.dep (.gate g) (C.eL J c r').src = true) := by
      intro e
      rcases ih (by omega) e with ⟨r', h1, h2⟩ | ⟨r', h1, h2⟩
      · exact Or.inl ⟨r', by omega, h2⟩
      · exact Or.inr ⟨r', by omega, h2⟩
    rcases otherLit_cases (h.chainIn_RN hr) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rw [e1] at hd <;> simp only [chainIn, show r + 1 ≠ 0 by omega, ite_false,
        Nat.add_sub_cancel] at hd
    · rcases hd with (e | e) | e
      · exact Or.inl ⟨r + 1, Nat.le_refl _, by cases e; rfl⟩
      · exact up e
      · rw [show (C.gates (c (r + 1))).b = C.eL J c (r + 1) from e2] at e
        exact Or.inr ⟨r + 1, Nat.le_refl _, e⟩
    · rcases hd with (e | e) | e
      · exact Or.inl ⟨r + 1, Nat.le_refl _, by cases e; rfl⟩
      · rw [show (C.gates (c (r + 1))).a = C.eL J c (r + 1) from e2] at e
        exact Or.inr ⟨r + 1, Nat.le_refl _, e⟩
      · exact up e

theorem chain_lt (h : C.CChain A I J q c) {r : Nat} (hr : r < q) : c r < C.slots :=
  C.reach_lt (h.cchain.reach r hr)

variable (h : C.CChain A I J q c) (κ : Bool)

/-- Old gates below `P_r` lie below some side input. -/
theorem conePlit_old {g : Nat} (hg : g < C.slots) :
    ∀ r, 1 ≤ r → r ≤ q → (C.colExt J q c h.cchain κ).dep (.gate g) (C.Plit J c r).src = true →
      ∃ r', r' < r ∧ C.dep (.gate g) (C.eL J c r').src = true := by
  intro r h1 h2 hd
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases r0 : r = 0
    · subst r0
      simp only [Plit, Nat.le_refl, ite_true] at hd
      rw [colExt_dep_old _ κ _ (eL_old 0)] at hd
      exact ⟨0, by omega, hd⟩
    · simp only [Plit, show ¬ (r + 1 ≤ 1) by omega, ite_false] at hd
      rw [show C.slots + (r + 1) - 2 = C.slots + (r - 1) by omega, dep_gate,
        colExt_gates_new _ κ (by omega)] at hd
      unfold colG at hd; rw [if_pos (by omega)] at hd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
      rcases hd with (e | e) | e
      · simp at e; omega
      · rw [show r - 1 + 1 = r by omega] at e
        obtain ⟨r', a, b⟩ := ih (by omega) (by omega) e
        exact ⟨r', by omega, b⟩
      · rw [show r - 1 + 1 = r by omega, colExt_dep_old _ κ _ (eL_old r)] at e
        exact ⟨r, by omega, e⟩

theorem coneN_old {g : Nat} (hg : g < C.slots)
    (hd : (C.colExt J q c h.cchain κ).dep (.gate g) (.gate (C.slots + (q - 1))) = true) :
    ∃ r', r' < q ∧ C.dep (.gate g) (C.eL J c r').src = true := by
  have hpos := h.cchain.pos
  rw [dep_gate, colExt_gates_new _ κ (by omega)] at hd
  unfold colG at hd; rw [if_neg (by omega)] at hd
  simp only [Bool.or_eq_true, decide_eq_true_eq, dep_var] at hd
  rcases hd with (e | e) | e
  · simp at e; omega
  · simp at e
  · exact conePlit_old h κ hg q (by omega) (Nat.le_refl _) e

/-- Every side input lies below `N`. -/
theorem eL_dep_N {r : Nat} (hr : r < q) :
    (C.colExt J q c h.cchain κ).dep (C.eL J c r).src (.gate (C.slots + (q - 1))) = true := by
  have hpos := h.cchain.pos
  have toP : ∀ r', 1 ≤ r' → r' ≤ q → r < r' →
      (C.colExt J q c h.cchain κ).dep (C.eL J c r).src (C.Plit J c r').src = true := by
    intro r' h1 h2 h3
    induction r' with
    | zero => omega
    | succ r' ih =>
      by_cases r0 : r' = 0
      · subst r0; have : r = 0 := by omega
        subst this; simp only [Plit, Nat.le_refl, ite_true]; exact dep_self _ _
      · simp only [Plit, show ¬ (r' + 1 ≤ 1) by omega, ite_false]
        rw [show C.slots + (r' + 1) - 2 = C.slots + (r' - 1) by omega, dep_gate,
          colExt_gates_new _ κ (by omega)]
        unfold colG; rw [if_pos (by omega)]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rw [show r' - 1 + 1 = r' by omega]
        by_cases e : r = r'
        · subst e; exact Or.inr (dep_self _ _)
        · exact Or.inl (Or.inr (ih (by omega) (by omega) (by omega)))
  rw [dep_gate, colExt_gates_new _ κ (by omega)]
  unfold colG; rw [if_neg (by omega)]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr (toP q (by omega) (Nat.le_refl _) hr)

theorem collapse_gates (g : Nat) : (C.collapse J q c h.cchain κ).gates g =
    { op := ((C.colExt J q c h.cchain κ).gates g).op,
      a := subLit (.gate (c (q - 1))) ⟨.gate (C.slots + (q - 1)), false⟩
        ((C.colExt J q c h.cchain κ).gates g).a,
      b := subLit (.gate (c (q - 1))) ⟨.gate (C.slots + (q - 1)), false⟩
        ((C.colExt J q c h.cchain κ).gates g).b } := rfl

theorem collapse_out : (C.collapse J q c h.cchain κ).out =
    subLit (.gate (c (q - 1))) ⟨.gate (C.slots + (q - 1)), false⟩ C.out := rfl

theorem collapse_slots : (C.collapse J q c h.cchain κ).slots = C.slots + q := rfl


/-- Reachable old gates were reachable before. -/
theorem collapse_reach_old {g : Nat} (hg : g < C.slots) (hr : (C.collapse J q c h.cchain κ).Reach g) :
    C.Reach g := by
  unfold collapse at hr
  unfold Reach at hr
  rw [replace_out] at hr
  have key : ∀ u, (C.colExt J q c h.cchain κ).dep (.gate g) u = true →
      (u = (C.colExt J q c h.cchain κ).out.src) → C.Reach g := by
    intro u hu e; subst e
    rw [colExt_out, colExt_dep_old _ κ _ (fun h e => C.bndo h e)] at hu; exact hu
  have viaN : (C.colExt J q c h.cchain κ).dep (.gate g) (.gate (C.slots + (q - 1))) = true →
      C.Reach g := by
    intro e
    obtain ⟨r', h1, h2⟩ := coneN_old h κ hg e
    exact h.eL_RC h1 g h2
  by_cases e : (C.colExt J q c h.cchain κ).out.src = .gate (c (q - 1))
  · rw [subLit_src_eq e] at hr
    rcases dep_replace _ _ hr with h1 | h1 <;> exact viaN h1
  · rw [subLit_src_ne e] at hr
    rcases dep_replace _ _ hr with h1 | h1
    · exact key _ h1 rfl
    · exact viaN h1

theorem collapse_reach_N : (C.collapse J q c h.cchain κ).Reach (C.slots + (q - 1)) := by
  have hpos := h.cchain.pos
  unfold collapse
  apply reach_replace_L _ rfl
  unfold colExt; rw [reach_append_old (chain_lt h (by omega))]
  exact h.cchain.reach _ (by omega)

theorem collapse_dep_N_eq (t : Src) (u : Src)
    (hu : (C.colExt J q c h.cchain κ).dep (.gate (c (q - 1))) u = false) :
    (C.collapse J q c h.cchain κ).dep t u = (C.colExt J q c h.cchain κ).dep t u := by
  unfold collapse; exact dep_replace_eq t u hu

/-- Reachable old gates off the chain stay reachable. -/
theorem collapse_reach_of {g : Nat} (_hg : g < C.slots) (hr : C.Reach g)
    (hnc : ∀ r, r < q → g ≠ c r) : (C.collapse J q c h.cchain κ).Reach g := by
  have hpos := h.cchain.pos
  by_cases hd : C.dep (.gate g) (.gate (c (q - 1))) = true
  · rcases h.cone_chain (q - 1) (by omega) hd with ⟨r', h1, h2⟩ | ⟨r', h1, h2⟩
    · exact absurd h2 (hnc r' (by omega))
    · have e1 : (C.colExt J q c h.cchain κ).dep (.gate g) (C.eL J c r').src = true := by
        rw [colExt_dep_old _ κ _ (eL_old r')]; exact h2
      have e2 := (C.colExt J q c h.cchain κ).dep_trans e1 _ (eL_dep_N h κ (by omega))
      have e3 : (C.collapse J q c h.cchain κ).dep (.gate g) (.gate (C.slots + (q - 1))) = true := by
        rw [collapse_dep_N_eq h κ _ _ (colExt_dep_N _ κ)]; exact e2
      exact (C.collapse J q c h.cchain κ).reach_of_dep (collapse_reach_N h κ) e3
  · simp only [Bool.not_eq_true] at hd
    have hcl := chain_lt h (show q - 1 < q by omega)
    have hd' : (C.colExt J q c h.cchain κ).dep (.gate g) (.gate (c (q - 1))) = false := by
      rw [colExt_dep_old _ κ _ (fun _ e => by cases e; exact hcl)]; exact hd
    unfold Reach
    rw [collapse_out h κ]
    have hne : C.out.src ≠ .gate (c (q - 1)) := fun e => by
      unfold Reach at hr; rw [e] at hr; rw [hr] at hd; exact Bool.noConfusion hd
    rw [subLit_src_ne hne]
    unfold collapse
    apply dep_replace_of_not_dep hd'
    rw [colExt_dep_old _ κ _ (fun h e => C.bndo h e)]; exact hr

/-- The chain gates are no longer reachable. -/
theorem collapse_not_reach_chain : ∀ r, r < q → ¬ (C.collapse J q c h.cchain κ).Reach (c r) := by
  have hpos := h.cchain.pos
  suffices H : ∀ n r, r + n + 1 = q → ¬ (C.collapse J q c h.cchain κ).Reach (c r) from
    fun r hr => H (q - 1 - r) r (by omega)
  intro n
  induction n with
  | zero =>
    intro r hr hR
    have : r = q - 1 := by omega
    subst this
    unfold collapse at hR; unfold Reach at hR
    have h2 := dep_replace_self (C := C.colExt J q c h.cchain κ) (s := .gate (c (q - 1)))
      (L := ⟨.gate (C.slots + (q - 1)), false⟩) (hL := colExt_dep_N _ κ)
      (hb := by intro h e; cases e; have := h.cchain.pos; rw [colExt_slots]; omega)
      _ (replace_out_ne (C := C.colExt J q c h.cchain κ) (L := ⟨.gate (C.slots + (q - 1)), false⟩)
        (colExt_dep_N _ κ))
    rw [replace_out, h2] at hR
    exact Bool.noConfusion hR
  | succ n ih =>
    intro r hr hR
    have hne : (C.collapse J q c h.cchain κ).out.src ≠ .gate (c r) := by
      rw [collapse_out h κ]
      by_cases e : C.out.src = .gate (c (q - 1))
      · rw [subLit_src_eq e]; simp; have := chain_lt h (show r < q by omega); omega
      · rw [subLit_src_ne e]
        exact (h.cchain.next r (by omega)).1
    obtain ⟨H, hH, hrd⟩ := exists_reader hR hne
    have hHlt := (C.collapse J q c h.cchain κ).reach_lt hH
    rw [collapse_slots h κ] at hHlt
    -- the reader read `c r` before the collapse
    have hrd' : (C.colExt J q c h.cchain κ).RN H (.gate (c r)) := by
      have hcr : (Src.gate (c r)) ≠ .gate (c (q - 1)) := by
        intro e; injection e with e
        exact absurd (h.cchain.inj (by omega) (by omega) e) (by omega)
      rcases hrd with e | e
      · left; rw [collapse_gates h κ] at e; simp only at e
        by_cases e' : ((C.colExt J q c h.cchain κ).gates H).a.src = .gate (c (q - 1))
        · rw [subLit_src_eq e'] at e; simp at e; have := chain_lt h (show r < q by omega); omega
        · rw [subLit_src_ne e'] at e; exact e
      · right; rw [collapse_gates h κ] at e; simp only at e
        by_cases e' : ((C.colExt J q c h.cchain κ).gates H).b.src = .gate (c (q - 1))
        · rw [subLit_src_eq e'] at e; simp at e; have := chain_lt h (show r < q by omega); omega
        · rw [subLit_src_ne e'] at e; exact e
    by_cases hold : H < C.slots
    · rw [show (C.colExt J q c h.cchain κ).RN H (.gate (c r)) = C.RN H (.gate (c r)) by
        unfold RN; rw [colExt_gates_old _ κ hold]] at hrd'
      have := h.cchain.uniq (show r + 1 < q by omega) (collapse_reach_old h κ hold hH) hrd'
      subst this
      exact ih (r + 1) (by omega) hH
    · -- new gates read only side inputs, prefix sums and `x_J`
      obtain ⟨j, rfl⟩ : ∃ j, H = C.slots + j := ⟨H - C.slots, by omega⟩
      unfold RN at hrd'
      rw [colExt_gates_new _ κ (by omega)] at hrd'
      unfold colG at hrd'
      have hP : ∀ r', 1 ≤ r' → (C.Plit J c r').src ≠ .gate (c r) := by
        intro r' h1 e
        unfold Plit at e
        split at e
        · exact h.eL_ne_chain (show r < q by omega) h.cchain.pos e
        · simp at e; have := chain_lt h (show r < q by omega); omega
      split at hrd'
      · rcases hrd' with e | e
        · exact hP _ (by omega) e
        · exact h.eL_ne_chain (show r < q by omega) (by omega) e
      · rcases hrd' with e | e
        · cases e
        · exact hP _ (by omega) e

end DC

end MetaComplexity.Stockmeyer
