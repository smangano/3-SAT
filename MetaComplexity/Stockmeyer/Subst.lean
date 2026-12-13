import MetaComplexity.Stockmeyer.CollapsePost

set_option linter.deprecated false

/-!
# The substitution `x_J := ¬x_I`, `x_I := E ⊕ e`

In the `Post` setting, `D1` substitutes `x_J := ¬x_I`, after which `A` is constant (`D2` removes
it); `D3` substitutes `x_I := E ⊕ e` (legal: `E` no longer depends on `x_I`), after which `N` is
constant (`D4` removes it). `D4` computes the symmetric function on `V ∖ {I, J}` with offset
`t + 1`, and every reader of `A` or `N` now reads a constant.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {D : DC}

/-- A ⊕-type gate reading one node twice is constant. -/
theorem sv_same_src {g : Nat} (e : (D.gates g).a.src = (D.gates g).b.src)
    (hx : XorType (D.gates g).op) (x : Nat → Bool) :
    D.sv x (.gate g) =
      xor (xor (D.gates g).a.neg (D.gates g).b.neg) ((D.gates g).op false false) := by
  rw [sv_gate, hx]; unfold lv; rw [e]
  cases (D.gates g).a.neg <;> cases (D.gates g).b.neg <;> cases D.sv x (D.gates g).b.src <;> rfl

/-- Paths between gates survive substituting a variable or constant. -/
theorem dep_gate_of_replace {s : Src} {L : Lit} {hL : D.dep s L.src = false}
    {hb : ∀ h, L.src = .gate h → h < D.slots} (hLg : ∀ h, L.src ≠ .gate h) {g : Nat} {u : Src}
    (hd : (D.replace s L hL hb).dep (.gate g) u = true) : D.dep (.gate g) u = true := by
  rcases dep_replace _ _ hd with h | h
  · exact h
  · exfalso
    cases e : L.src with
    | gate h' => exact hLg h' e
    | var k => rw [e, dep_var] at h; simp at h
    | const c => rw [e, dep_const] at h; simp at h

/-- Substituting a literal for a variable `x_k` removes `k` from the variables read. -/
theorem over_replace_var {V : List Nat} {k : Nat} {L : Lit} {hL : D.dep (.var k) L.src = false}
    {hb : ∀ h, L.src = .gate h → h < D.slots} (hO : D.Over V)
    (hLV : ∀ j, L.src = .var j → j ∈ V.erase k)
    (hLr : ∀ h, D.dep (.gate h) L.src = true → D.Reach h) :
    (D.replace (.var k) L hL hb).Over (V.erase k) := by
  have key : ∀ l : Lit, (∀ j, l.src = .var j → j ∈ V) →
      ∀ j, (subLit (.var k) L l).src = .var j → j ∈ V.erase k := by
    intro l hl j hj
    by_cases e : l.src = .var k
    · rw [subLit_src_eq e] at hj; exact hLV j hj
    · rw [subLit_src_ne e] at hj
      have hjk : j ≠ k := fun h => e (by rw [hj, h])
      exact (List.mem_erase_of_ne hjk).2 (hl j hj)
  refine ⟨key _ hO.1, fun g hg => ?_⟩
  have hg' := reach_replace hLr hg
  exact ⟨key _ (hO.2 g hg').1, key _ (hO.2 g hg').2⟩

variable {V : List Nat} {A I J N : Nat} {E : Lit}

/-- `x_J := ¬x_I`. -/
def sub1 (D : DC) (I J : Nat) (hIJ : I ≠ J) : DC :=
  D.replace (.var J) ⟨.var I, true⟩ (by rw [dep_var]; simp [hIJ]) (by intro h e; cases e)

section
variable (P : D.Post V A I J N E)
include P

theorem Post.A_ne_N : A ≠ N := by
  intro e; subst e
  have ha := P.N_a; have hb := P.N_b
  rcases P.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [ha] at e1; simp at e1; exact P.IJ e1.symm
  · rw [hb] at e2; exact P.EI e2

/-- The constant value of `A` after `x_J := ¬x_I`. -/
def cA (D : DC) (I J A : Nat) (hIJ : I ≠ J) : Bool :=
  xor (xor ((D.sub1 I J hIJ).gates A).a.neg ((D.sub1 I J hIJ).gates A).b.neg)
    ((D.gates A).op false false)

theorem sub1_A_const (x : Nat → Bool) :
    (D.sub1 I J P.IJ).sv x (.gate A) = D.cA I J A P.IJ := by
  have hs : ((D.sub1 I J P.IJ).gates A).a.src = ((D.sub1 I J P.IJ).gates A).b.src := by
    show (subLit (.var J) ⟨.var I, true⟩ (D.gates A).a).src =
      (subLit (.var J) ⟨.var I, true⟩ (D.gates A).b).src
    rcases P.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2]
  rw [sv_same_src hs (by exact P.xorA) x]; rfl

/-- `x_J := ¬x_I`, then remove `A`. -/
def sub2 (D : DC) (I J A : Nat) (hIJ : I ≠ J) : DC :=
  (D.sub1 I J hIJ).killConst A (D.cA I J A hIJ)

theorem sub2_gates (g : Nat) : (D.sub2 I J A P.IJ).gates g =
    ⟨(D.gates g).op,
     subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩ (subLit (.var J) ⟨.var I, true⟩ (D.gates g).a),
     subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩ (subLit (.var J) ⟨.var I, true⟩ (D.gates g).b)⟩ :=
  rfl

theorem sub2_dep {g : Nat} {u : Src} (hd : (D.sub2 I J A P.IJ).dep (.gate g) u = true) :
    D.dep (.gate g) u = true := by
  unfold sub2 killConst at hd
  have := dep_gate_of_replace (by intro h e; cases e) hd
  unfold sub1 at this
  exact dep_gate_of_replace (by intro h e; cases e) this

theorem sub2_reach {g : Nat} (hg : (D.sub2 I J A P.IJ).Reach g) : D.Reach g := by
  unfold sub2 at hg
  have := killConst_reach hg
  unfold sub1 at this
  exact reach_replace (by intro h e; rw [dep_var] at e; simp at e) this

theorem sub2_reach_N : (D.sub2 I J A P.IJ).Reach N := by
  have h1 : (D.sub1 I J P.IJ).Reach N := by unfold sub1; exact reach_replace_var P.reachN
  have hAN : (D.sub1 I J P.IJ).dep (.gate N) (.gate A) = false := by
    rw [dep_gate]
    show (decide (Src.gate A = .gate N) || (D.sub1 I J P.IJ).dep (.gate N)
      (subLit (.var J) ⟨.var I, true⟩ (D.gates A).a).src ||
      (D.sub1 I J P.IJ).dep (.gate N) (subLit (.var J) ⟨.var I, true⟩ (D.gates A).b).src) = false
    have := P.A_ne_N
    rcases P.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, dep_var, this]
  unfold sub2 killConst Reach
  rw [replace_out]
  have hne : (D.sub1 I J P.IJ).out.src ≠ .gate A := by
    intro e; unfold Reach at h1; rw [e, hAN] at h1; exact Bool.noConfusion h1
  rw [subLit_src_ne hne]
  exact dep_replace_of_not_dep hAN _ h1

theorem sub2_N_b : ((D.sub2 I J A P.IJ).gates N).b = E := by
  rw [sub2_gates P, P.N_b]; simp only
  rw [subLit_src_ne P.EJ, subLit_src_ne P.EA]

theorem sub2_N_a : ((D.sub2 I J A P.IJ).gates N).a = ⟨.var I, true⟩ := by
  rw [sub2_gates P, P.N_a]; simp [subLit]

/-- After removing `A`, nothing below `E` depends on `x_I`. -/
theorem sub2_dep_I : (D.sub2 I J A P.IJ).dep (.var I) E.src = false := by
  refine Classical.byContradiction fun hd => ?_
  simp only [Bool.not_eq_false] at hd
  obtain ⟨g, hrd, hg⟩ := dep_step _ hd P.EI
  have hgD := sub2_dep P hg
  have hIJ : D.Reads g I ∨ D.Reads g J := by
    unfold RN at hrd; rw [sub2_gates P] at hrd; simp only at hrd
    have red : ∀ l : Lit, (subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩
        (subLit (.var J) ⟨.var I, true⟩ l)).src = .var I → l.src = .var I ∨ l.src = .var J := by
      intro l e
      by_cases h1 : l.src = .var J
      · exact Or.inr h1
      · rw [subLit_src_ne h1] at e
        by_cases h2 : l.src = .gate A
        · rw [subLit_src_eq h2] at e; cases e
        · rw [subLit_src_ne h2] at e; exact Or.inl e
    rcases hrd with e | e
    · rcases red _ e with e' | e'
      · exact Or.inl (Or.inl e')
      · exact Or.inr (Or.inl e')
    · rcases red _ e with e' | e'
      · exact Or.inl (Or.inr e')
      · exact Or.inr (Or.inr e')
  have hgA := P.avoid g hgD hIJ
  rw [hgA] at hg
  have h0 : (D.sub2 I J A P.IJ).dep (.gate A) E.src = false := by
    unfold sub2 killConst; exact dep_replace_self _ P.EA
  rw [h0] at hg; exact Bool.noConfusion hg

theorem sub2_E_lt : ∀ h, E.src = .gate h → h < (D.sub2 I J A P.IJ).slots := by
  intro h e
  have := D.bndb N h (by rw [P.N_b]; exact e)
  exact this

/-- `x_I := E ⊕ e`. -/
def sub3 (e : Bool) : DC :=
  (D.sub2 I J A P.IJ).replace (.var I) ⟨E.src, xor E.neg e⟩ (sub2_dep_I P) (sub2_E_lt P)

theorem sub3_gates (e : Bool) (g : Nat) : (sub3 P e).gates g =
    ⟨(D.gates g).op,
      subLit (.var I) ⟨E.src, xor E.neg e⟩ ((D.sub2 I J A P.IJ).gates g).a,
      subLit (.var I) ⟨E.src, xor E.neg e⟩ ((D.sub2 I J A P.IJ).gates g).b⟩ := rfl

/-- The constant value of `N` after both substitutions. -/
def cN (e : Bool) : Bool := xor (!e) ((D.gates N).op false false)

theorem sub3_N_const (e : Bool) (x : Nat → Bool) : (sub3 P e).sv x (.gate N) = cN (D := D) (N := N) e := by
  have h1 : ((sub3 P e).gates N).a = ⟨E.src, xor true (xor E.neg e)⟩ := by
    rw [sub3_gates P]; simp only; rw [sub2_N_a P]; simp [subLit]
  have h2 : ((sub3 P e).gates N).b = E := by
    rw [sub3_gates P]; simp only; rw [sub2_N_b P, subLit_src_ne P.EI]
  rw [sv_same_src (by rw [h1, h2]) (by rw [sub3_gates P]; exact P.xorN) x, h1, h2]
  show xor (xor (xor true (xor E.neg e)) E.neg) ((D.gates N).op false false) = _
  unfold cN
  cases E.neg <;> cases e <;> rfl

theorem sub3_reach {e : Bool} {g : Nat} (hg : (sub3 P e).Reach g) : (D.sub2 I J A P.IJ).Reach g := by
  unfold sub3 at hg
  refine reach_replace ?_ hg
  intro h hh
  have := (D.sub2 I J A P.IJ).dep_trans hh _
    (show (D.sub2 I J A P.IJ).dep E.src (.gate N) = true from by
      apply dep_b; rw [sub2_N_b P]; exact dep_self _ _)
  exact (D.sub2 I J A P.IJ).reach_of_dep (sub2_reach_N P) this

/-- The final circuit. -/
def sub4 (e : Bool) : DC := (sub3 P e).killConst N (cN (D := D) (N := N) e)

theorem sub4_reach {e : Bool} {g : Nat} (hg : (sub4 P e).Reach g) : D.Reach g :=
  sub2_reach P (sub3_reach P (killConst_reach hg))

theorem sub4_not_reach_N (e : Bool) : ¬ (sub4 P e).Reach N := killConst_not_reach

theorem sub4_not_reach_A (e : Bool) : ¬ (sub4 P e).Reach A := by
  intro hA
  have h0 : (D.sub2 I J A P.IJ).dep (.gate A) E.src = false := by
    unfold sub2 killConst; exact dep_replace_self _ P.EA
  have h3 : (sub3 P e).Reach A := killConst_reach hA
  unfold Reach sub3 at h3
  rw [replace_out] at h3
  by_cases eo : (D.sub2 I J A P.IJ).out.src = .var I
  · rw [subLit_src_eq eo] at h3
    rcases dep_replace _ _ h3 with h | h <;> (simp only at h; rw [h0] at h; exact Bool.noConfusion h)
  · rw [subLit_src_ne eo] at h3
    rcases dep_replace _ _ h3 with h | h
    · exact killConst_not_reach (show (D.sub2 I J A P.IJ).Reach A from h)
    · simp only at h; rw [h0] at h; exact Bool.noConfusion h

/-- The literal map from `D` to `sub4`. -/
theorem sub4_gates (e : Bool) (g : Nat) : (sub4 P e).gates g =
    ⟨(D.gates g).op,
     subLit (.gate N) ⟨.const (cN (D := D) (N := N) e), false⟩
      (subLit (.var I) ⟨E.src, xor E.neg e⟩
        (subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩
          (subLit (.var J) ⟨.var I, true⟩ (D.gates g).a))),
     subLit (.gate N) ⟨.const (cN (D := D) (N := N) e), false⟩
      (subLit (.var I) ⟨E.src, xor E.neg e⟩
        (subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩
          (subLit (.var J) ⟨.var I, true⟩ (D.gates g).b)))⟩ := rfl

theorem sub4_out (e : Bool) : (sub4 P e).out =
    subLit (.gate N) ⟨.const (cN (D := D) (N := N) e), false⟩
      (subLit (.var I) ⟨E.src, xor E.neg e⟩
        (subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩
          (subLit (.var J) ⟨.var I, true⟩ D.out))) := rfl

/-- What a literal becomes. -/
theorem litmap_A {e : Bool} {l : Lit} (hl : l.src = .gate A) :
    subLit (.gate N) ⟨.const (cN (D := D) (N := N) e), false⟩
      (subLit (.var I) ⟨E.src, xor E.neg e⟩
        (subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩
          (subLit (.var J) ⟨.var I, true⟩ l))) = ⟨.const (D.cA I J A P.IJ), l.neg⟩ := by
  simp [subLit, hl]

theorem litmap_N {e : Bool} {l : Lit} (hl : l.src = .gate N) :
    subLit (.gate N) ⟨.const (cN (D := D) (N := N) e), false⟩
      (subLit (.var I) ⟨E.src, xor E.neg e⟩
        (subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩
          (subLit (.var J) ⟨.var I, true⟩ l))) = ⟨.const (cN (D := D) (N := N) e), l.neg⟩ := by
  have := P.A_ne_N
  simp [subLit, hl, Ne.symm this]

theorem litmap_gate {e : Bool} {l : Lit} {H : Nat} (hl : l.src = .gate H) (hA : H ≠ A) (hN : H ≠ N) :
    subLit (.gate N) ⟨.const (cN (D := D) (N := N) e), false⟩
      (subLit (.var I) ⟨E.src, xor E.neg e⟩
        (subLit (.gate A) ⟨.const (D.cA I J A P.IJ), false⟩
          (subLit (.var J) ⟨.var I, true⟩ l))) = l := by
  simp [subLit, hl, hA, hN]

theorem sub2_E_reach : ∀ h, (D.sub2 I J A P.IJ).dep (.gate h) E.src = true →
    (D.sub2 I J A P.IJ).Reach h := by
  intro h hh
  have := (D.sub2 I J A P.IJ).dep_trans hh _
    (show (D.sub2 I J A P.IJ).dep E.src (.gate N) = true from by
      apply dep_b; rw [sub2_N_b P]; exact dep_self _ _)
  exact (D.sub2 I J A P.IJ).reach_of_dep (sub2_reach_N P) this

/-- `sub4` computes the restriction: weight one on `{x_I, x_J}`. -/
theorem sub4_computes (hnd : V.Nodup) {v : Nat → Bool} {t : Nat} (hc : D.Computes V v t) (e : Bool) :
    (sub4 P e).Computes ((V.erase J).erase I) v (t + 1) := by
  intro x
  have e4 : (sub4 P e).eval x = (sub3 P e).eval x := killConst_eval (sub3_N_const P e) x
  rw [e4]
  unfold sub3; rw [eval_replace_var]
  unfold sub2; rw [killConst_eval (sub1_A_const P)]
  unfold sub1; rw [eval_replace_var, hc]
  suffices key : ∀ L, v (t + wt V (upd (upd x I L) J (D.lv (upd x I L) ⟨.var I, true⟩))) =
      v (t + 1 + wt ((V.erase J).erase I) x) from key _
  intro L
  congr 1
  have hI := P.hI; have hJ := P.hJ
  rw [wt_pair hJ hI (Ne.symm P.IJ)]
  have h1 : upd (upd x I L) J ((D.lv (upd x I L) ⟨.var I, true⟩)) J = !L := by
    simp [upd, lv]
  have h2 : upd (upd x I L) J ((D.lv (upd x I L) ⟨.var I, true⟩)) I = L := by
    simp [upd, P.IJ]
  rw [h1, h2]
  have h3 : wt ((V.erase J).erase I) (upd (upd x I L) J (D.lv (upd x I L) ⟨.var I, true⟩)) =
      wt ((V.erase J).erase I) x := by
    apply wt_congr
    intro k hk
    have hkI : k ≠ I := fun e => (hnd.erase J).not_mem_erase (e ▸ hk)
    have hkJ : k ≠ J := fun e => hnd.not_mem_erase (e ▸ List.mem_of_mem_erase hk)
    simp [upd, hkI, hkJ]
  rw [h3]
  cases L <;> simp <;> omega

/-- `sub4` reads only the remaining variables. -/
theorem sub4_over (e : Bool) : (sub4 P e).Over ((V.erase J).erase I) := by
  have hO := P.over
  have o1 : (D.sub1 I J P.IJ).Over (V.erase J) := by
    unfold sub1
    exact over_replace_var hO (fun j e => by cases e; exact (List.mem_erase_of_ne P.IJ).2 P.hI)
      (fun h e => by rw [dep_var] at e; simp at e)
  have o2 : (D.sub2 I J A P.IJ).Over (V.erase J) := killConst_over o1
  have o3 : (sub3 P e).Over ((V.erase J).erase I) := by
    unfold sub3
    refine over_replace_var o2 (fun l el => ?_) (sub2_E_reach P)
    have hlV : l ∈ V := (hO.2 N P.reachN).2 l (by rw [P.N_b]; exact el)
    have hlJ : l ≠ J := fun h => P.EJ (by rw [el, h])
    have hlI : l ≠ I := fun h => P.EI (by rw [el, h])
    exact (List.mem_erase_of_ne hlI).2 ((List.mem_erase_of_ne hlJ).2 hlV)
  exact killConst_over o3

end

end DC

end MetaComplexity.Stockmeyer
