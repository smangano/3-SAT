import MetaComplexity.Stockmeyer.Base

/-!
# The step of Stockmeyer's theorem: case (A)

A variable with three readers, or with two readers one of which is ∧-type, can be fixed so that
three gates disappear.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC}

instance (g k : Nat) : Decidable (C.Reads g k) := by unfold Reads; infer_instance

/-- A gate reading two variables counts 1. -/
def vv (G : Gate) : Nat :=
  match G.a.src, G.b.src with
  | .var _, .var _ => 1
  | _, _ => 0

/-- The number of reachable gates that read two variables (the tie-breaker of the induction). -/
def wires (C : DC) : Nat := (C.live.map fun g => vv (C.gates g)).sum

/-- A function with a window depends on every variable (semantic form). -/
theorem indep_contra_sem {V : List Nat} (hnd : V.Nodup) {v : Nat → Bool} {t m : Nat}
    (hc : C.Computes V v t) (hm : Win v m) (htm : t ≤ m) (hmV : m + 3 ≤ t + V.length)
    {l : Nat} (hl : l ∈ V) (hind : ∀ x y, (∀ j, j ≠ l → x j = y j) → C.eval x = C.eval y) :
    False := by
  have hlen := List.length_erase_of_mem hl
  have hpos := List.length_pos_of_mem hl
  have step : ∀ w, w + 1 ≤ V.length → v (t + w) = v (t + w + 1) := by
    intro w hw
    obtain ⟨x, hx, -⟩ := exists_wt (V.erase l) (hnd.erase l) w (by omega)
    have e := hind (upd x l false) (upd x l true) (fun j hj => by simp [upd, hj])
    rw [hc, hc, wt_erase hl, wt_erase hl, wt_upd_of_not_mem hnd.not_mem_erase,
      wt_upd_of_not_mem hnd.not_mem_erase, hx] at e
    simp only [upd, ite_true] at e
    rw [show t + w + 1 = t + (1 + w) by omega]; simpa using e
  apply win_not_const hm
  constructor
  · have := step (m - t) (by omega); rwa [show t + (m - t) = m by omega] at this
  · have := step (m - t + 1) (by omega); rwa [show t + (m - t + 1) = m + 1 by omega] at this

/-- A reachable gate that is not the output has a reachable reader. -/
theorem exists_reader {G : Nat} (hG : C.Reach G) (hout : C.out.src ≠ .gate G) :
    ∃ H, C.Reach H ∧ ((C.gates H).a.src = .gate G ∨ (C.gates H).b.src = .gate G) := by
  suffices key : ∀ u, C.dep (.gate G) u = true → u ≠ .gate G →
      (u = C.out.src ∨ ∃ g, C.Reach g ∧ u = .gate g) →
      ∃ H, C.Reach H ∧ ((C.gates H).a.src = .gate G ∨ (C.gates H).b.src = .gate G) from
    key _ hG hout (Or.inl rfl)
  intro u
  induction u using (measure C.srk).wf.induction with
  | h u ih =>
    intro hd hne hu
    match u, hd, hne, hu with
    | .var j, hd, _, _ => rw [dep_var] at hd; simp at hd
    | .const c, hd, _, _ => rw [dep_const] at hd; simp at hd
    | .gate g, hd, hne, hu =>
        have hr : C.Reach g := by
          rcases hu with hu | ⟨g', hg', e⟩
          · unfold Reach; rw [← hu]; exact C.dep_self _
          · cases e; exact hg'
        rw [dep_gate] at hd
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
        rcases hd with (h | h) | h
        · exact absurd h hne
        · by_cases ha : (C.gates g).a.src = .gate G
          · exact ⟨g, hr, Or.inl ha⟩
          · exact ih _ (C.srk_a g) h ha (Or.inr (by
              cases e : (C.gates g).a.src with
              | gate h' => exact ⟨h', C.reach_a hr (by rw [e]; exact C.dep_self _), rfl⟩
              | var j => rw [e, dep_var] at h; simp at h
              | const c => rw [e, dep_const] at h; simp at h))
        · by_cases ha : (C.gates g).b.src = .gate G
          · exact ⟨g, hr, Or.inr ha⟩
          · exact ih _ (C.srk_b g) h ha (Or.inr (by
              cases e : (C.gates g).b.src with
              | gate h' => exact ⟨h', C.reach_b hr (by rw [e]; exact C.dep_self _), rfl⟩
              | var j => rw [e, dep_var] at h; simp at h
              | const c => rw [e, dep_const] at h; simp at h))

/-- Replace a gate that computes a constant. -/
def killConst (C : DC) (G : Nat) (c : Bool) : DC :=
  C.replace (.gate G) ⟨.const c, false⟩ (by rw [dep_const]; simp) (by intro h hh; cases hh)

theorem killConst_eval {G : Nat} {c : Bool} (hG : ∀ x, C.sv x (.gate G) = c) (x : Nat → Bool) :
    (C.killConst G c).eval x = C.eval x :=
  eval_replace_gate (fun x => by rw [hG]; simp [lv]) x

theorem killConst_reach {G : Nat} {c : Bool} {g : Nat} (h : (C.killConst G c).Reach g) :
    C.Reach g := reach_replace (by intro h hh; rw [dep_const] at hh; simp at hh) h

theorem killConst_not_reach {G : Nat} {c : Bool} : ¬ (C.killConst G c).Reach G := by
  intro h; unfold Reach at h
  have h2 : (C.killConst G c).dep (.gate G) (C.killConst G c).out.src = false :=
    dep_replace_self _ (replace_out_ne (L := ⟨.const c, false⟩) (by rw [dep_const]; simp))
  rw [h2] at h; exact Bool.noConfusion h

theorem killConst_over {V : List Nat} {G : Nat} {c : Bool} (hO : C.Over V) :
    (C.killConst G c).Over V :=
  over_replace hO (by intro k hk; cases hk) (by intro h hh; rw [dep_const] at hh; simp at hh)

theorem killConst_readsConst {G : Nat} {c : Bool} {g : Nat}
    (h : (C.gates g).a.src = .gate G ∨ (C.gates g).b.src = .gate G ∨ C.ReadsConst g) :
    (C.killConst G c).ReadsConst g := by
  rcases h with h | h | h
  · exact Or.inl ⟨c, by simp [killConst, subLit_src_eq h]⟩
  · exact Or.inr ⟨c, by simp [killConst, subLit_src_eq h]⟩
  · exact readsConst_replace (by intro c e; cases e) h

/-- The value of a gate both of whose inputs are constants does not depend on the input. -/
theorem sv_const_const {g : Nat} {c d : Bool} (ha : (C.gates g).a.src = .const c)
    (hb : (C.gates g).b.src = .const d) (x y : Nat → Bool) :
    C.sv x (.gate g) = C.sv y (.gate g) := by
  rw [sv_gate, sv_gate]; unfold lv; rw [ha, hb]; simp

theorem subLit_src_of_ne {s u : Src} {L l : Lit} (h : (subLit s L l).src = u) (hL : L.src ≠ u) :
    l.src = u := by
  by_cases e : l.src = s
  · rw [subLit_src_eq e] at h; exact absurd h hL
  · rw [subLit_src_ne e] at h; exact h

theorem reads_ne_gate {g k G : Nat} (hk : C.Reads g k)
    (hG : (C.gates g).a.src = .gate G ∨ (C.gates g).b.src = .gate G) :
    ((C.gates g).a.src = .var k ∧ (C.gates g).b.src = .gate G) ∨
    ((C.gates g).a.src = .gate G ∧ (C.gates g).b.src = .var k) := by
  unfold Reads at hk
  rcases hk with h1 | h1 <;> rcases hG with h2 | h2
  · rw [h1] at h2; cases h2
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · rw [h1] at h2; cases h2

theorem reader_ne {g H : Nat} (h : (C.gates H).a.src = .gate g ∨ (C.gates H).b.src = .gate g) :
    H ≠ g := by
  rintro rfl
  rcases h with h | h
  · have := C.wfa H H h; omega
  · have := C.wfb H H h; omega

theorem not_dep_reader {g H : Nat} (h : (C.gates H).a.src = .gate g ∨ (C.gates H).b.src = .gate g) :
    C.dep (.gate H) (.gate g) = false := by
  apply C.dep_false_of_srk_lt
  rcases h with h | h
  · have := C.wfa H g h; simp [srk]; omega
  · have := C.wfb H g h; simp [srk]; omega

/-- Window bookkeeping: fixing one variable when both pads are at least `k + 1`. -/
theorem win_fix {t m k n : Nat} (htm : t + (k + 1) ≤ m) (hmV : m + 3 + (k + 1) ≤ t + n) (c : Bool) :
    (t + if c then 1 else 0) + k ≤ m ∧ m + 3 + k ≤ (t + if c then 1 else 0) + (n - 1) := by
  cases c <;> simp <;> omega

/-- **Case (A2).** A variable with two readers, one of them ∧-type: fixing it to that reader's
controlling value removes three gates. -/
theorem stepA2 {V : List Nat} (hnd : V.Nodup) (hO : C.Over V) {v : Nat → Bool} {t m k : Nat}
    (hc : C.Computes V v t) (hm : Win v m) (htm : t + (k + 1) ≤ m)
    (hmV : m + 3 + (k + 1) ≤ t + V.length) {i G1 G2 : Nat} (hiV : i ∈ V) (hG1 : C.Reach G1)
    (hG2 : C.Reach G2) (h12 : G1 ≠ G2) (hr1 : C.Reads G1 i) (hr2 : C.Reads G2 i)
    (hand : AndType (C.gates G1).op) :
    ∃ (c : Bool) (D : DC), D.Over (V.erase i) ∧ D.Computes (V.erase i) v (t + if c then 1 else 0) ∧
      D.size + 3 ≤ C.size := by
  obtain ⟨α, β, γ, hop⟩ := hand
  -- the controlling value
  obtain ⟨c, hconst⟩ : ∃ c, ∀ x, (C.substConst i c).sv x (.gate G1) = γ := by
    rcases hr1 with h | h
    · refine ⟨xor (C.gates G1).a.neg α, fun x => ?_⟩
      rw [sv_gate, substConst_gates]; unfold lv; rw [subLit_src_eq h, hop]
      simp
    · refine ⟨xor (C.gates G1).b.neg β, fun x => ?_⟩
      rw [sv_gate, substConst_gates]; unfold lv; rw [subLit_src_eq h, hop]
      simp
  let D0 := C.substConst i c
  have hD0O : D0.Over (V.erase i) := substConst_over hnd hO i c
  have hD0c : D0.Computes (V.erase i) v (t + if c then 1 else 0) := substConst_computes hnd hc hiV c
  have hlen : (V.erase i).length = V.length - 1 := List.length_erase_of_mem hiV
  obtain ⟨hw1, hw2⟩ := win_fix htm hmV c
  have hwin1 : (t + if c then 1 else 0) ≤ m := by omega
  have hwin2 : m + 3 ≤ (t + if c then 1 else 0) + (V.erase i).length := by rw [hlen]; omega
  -- a gate of `D0` (or a circuit computing the same function) cannot be a constant output
  have not_const_out : ∀ (D : DC), (∀ x, D.eval x = D0.eval x) → ∀ g b,
      (∀ x, D.sv x (.gate g) = b) → D.out.src ≠ .gate g := by
    intro D hD g b hb ho
    obtain ⟨l, hl, -⟩ := exists_ne_mem (hnd.erase i) (by rw [hlen]; omega) 0
    refine indep_contra_sem (hnd.erase i) (C := D) (fun x => (hD x).trans (hD0c x)) hm hwin1
      hwin2 hl (fun x y _ => ?_)
    unfold eval lv; rw [ho, hb, hb]
  have hG1' : D0.Reach G1 := substConst_reach_iff.2 hG1
  obtain ⟨H, hH, hHr⟩ := exists_reader hG1' (not_const_out D0 (fun _ => rfl) G1 γ hconst)
  have hHC : C.Reach H := substConst_reach_iff.1 hH
  let D1 := D0.killConst G1 γ
  have hD1e : ∀ x, D1.eval x = D0.eval x := killConst_eval hconst
  have hHG1 : H ≠ G1 := reader_ne hHr
  have hG2c0 : D0.ReadsConst G2 := by
    rcases hr2 with h | h
    · exact Or.inl ⟨c, by simp [D0, subLit_src_eq h]⟩
    · exact Or.inr ⟨c, by simp [D0, subLit_src_eq h]⟩
  by_cases hHG2 : H = G2
  · subst hHG2
    -- `H` reads `x_i` and `G1`: it is constant after both are fixed
    have hHreads : (C.gates H).a.src = .gate G1 ∨ (C.gates H).b.src = .gate G1 := by
      rcases hHr with h | h
      · exact Or.inl (subLit_src_of_ne h (by simp))
      · exact Or.inr (subLit_src_of_ne h (by simp))
    have hHc : ∀ x y, D1.sv x (.gate H) = D1.sv y (.gate H) := by
      intro x y
      rcases reads_ne_gate hr2 hHreads with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact sv_const_const (c := c) (d := γ) (by simp [D1, killConst, D0, ha])
          (by simp [D1, killConst, D0, hb]) x y
      · exact sv_const_const (c := γ) (d := c) (by simp [D1, killConst, D0, ha])
          (by simp [D1, killConst, D0, hb]) x y
    let b := D1.sv (fun _ => false) (.gate H)
    have hb : ∀ x, D1.sv x (.gate H) = b := fun x => hHc x _
    have hH1 : D1.Reach H := by
      unfold Reach
      have hd : D0.dep (.gate H) (.gate G1) = false := by
        have := not_dep_reader (C := D0) hHr; exact this
      have := hH; unfold Reach at this
      show (D0.replace _ _ _ _).dep (.gate H) (subLit (.gate G1) _ D0.out).src = true
      by_cases e : D0.out.src = .gate G1
      · exact absurd e (not_const_out D0 (fun _ => rfl) G1 γ hconst)
      · rw [subLit_src_ne e]; exact dep_replace_of_not_dep hd _ this
    obtain ⟨H', hH', hH'r⟩ := exists_reader hH1 (not_const_out D1 hD1e H b hb)
    let D2 := D1.killConst H b
    have hrc : D2.ReadsConst H' := killConst_readsConst (Or.inl hH'r |>.elim
      (fun h => h.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))) (fun h => h))
    obtain ⟨D, h1, h2, h3, h4⟩ := elim_list (V := V.erase i) [H'] D2 (by simpa using hrc)
      (killConst_over (killConst_over hD0O))
    refine ⟨c, D, h3, fun x => by rw [h4, killConst_eval hb, hD1e]; exact hD0c x, ?_⟩
    have hDr : ∀ g, D.Reach g → C.Reach g := fun g hg =>
      substConst_reach_iff.1 (killConst_reach (killConst_reach (h1 g hg)))
    have hH'G1 : H' ≠ G1 := fun e => by subst e; exact killConst_not_reach hH'
    have hH'H : H' ≠ H := reader_ne hH'r
    have := size_add_le (C := C) (D := D) [G1, H, H'] (by simp [h12, Ne.symm hH'G1, Ne.symm hH'H])
      hDr (by
        intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with e | e | e <;> subst e
        · exact hG1
        · exact hG2
        · exact substConst_reach_iff.1 (killConst_reach hH')) (by
        intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with e | e | e <;> subst e
        · exact fun h => killConst_not_reach (killConst_reach (h1 _ h))
        · exact fun h => killConst_not_reach (h1 _ h)
        · exact h2 _ (by simp))
    simpa using this
  · -- kill `G1`, `G2` and `H`
    have hK : ∀ g ∈ [G2, H], D1.ReadsConst g := by
      intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with e | e <;> subst e
      · exact killConst_readsConst (Or.inr (Or.inr hG2c0))
      · exact killConst_readsConst (hHr.elim Or.inl (fun h => Or.inr (Or.inl h)))
    obtain ⟨D, h1, h2, h3, h4⟩ := elim_list [G2, H] D1 hK (killConst_over hD0O)
    refine ⟨c, D, h3, fun x => by rw [h4, hD1e]; exact hD0c x, ?_⟩
    have hDr : ∀ g, D.Reach g → C.Reach g := fun g hg =>
      substConst_reach_iff.1 (killConst_reach (h1 g hg))
    have := size_add_le (C := C) (D := D) [G1, G2, H]
      (by simp [h12, Ne.symm hHG1, Ne.symm hHG2]) hDr (by
        intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with e | e | e <;> subst e <;> assumption) (by
        intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with e | e | e <;> subst e
        · exact fun h => killConst_not_reach (h1 _ h)
        · exact h2 _ (by simp)
        · exact h2 _ (by simp))
    simpa using this

end DC

end MetaComplexity.Stockmeyer
