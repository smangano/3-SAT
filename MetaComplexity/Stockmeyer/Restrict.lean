import MetaComplexity.Stockmeyer.Facts

/-!
# Restrictions and eliminations with explicit results

* `subst_const`: fixing `x_i := c` gives a circuit over `V.erase i` for the shifted function,
  with the same reachable gates;
* `elim_const`: a reachable gate reading a constant is replaced by a constant or by (the negation
  of) its other input, and the size drops by one;
* `dep_replace_of_not_dep`: replacing `s` keeps every path that does not go through `s`.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC}

/-- Paths that avoid `s` survive the replacement of `s`. -/
theorem dep_replace_of_not_dep {s : Src} {L : Lit} {hL : C.dep s L.src = false}
    {hb : ∀ h, L.src = .gate h → h < C.slots} {t : Src} (ht : C.dep t s = false) :
    ∀ u, C.dep t u = true → (C.replace s L hL hb).dep t u = true
  | u, hu => by
    match u with
    | .var j => rw [dep_var] at hu ⊢; exact hu
    | .const c => rw [dep_const] at hu ⊢; exact hu
    | .gate g =>
        rw [dep_gate] at hu
        rw [dep_gate, replace_gates]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hu ⊢
        rcases hu with (h | h) | h
        · exact Or.inl (Or.inl h)
        · have ha : (C.gates g).a.src ≠ s := fun e => by rw [e, ht] at h; exact Bool.noConfusion h
          rw [subLit_src_ne ha]
          have := C.srk_a g
          exact Or.inl (Or.inr (dep_replace_of_not_dep ht _ h))
        · have ha : (C.gates g).b.src ≠ s := fun e => by rw [e, ht] at h; exact Bool.noConfusion h
          rw [subLit_src_ne ha]
          have := C.srk_b g
          exact Or.inr (dep_replace_of_not_dep ht _ h)
termination_by u => C.srk u

/-- Replacing a variable keeps every gate-to-gate path. -/
theorem reach_replace_var {k : Nat} {L : Lit} {hL : C.dep (.var k) L.src = false}
    {hb : ∀ h, L.src = .gate h → h < C.slots} {g : Nat} (hg : C.Reach g) :
    (C.replace (.var k) L hL hb).Reach g := by
  have hgo := hg
  unfold Reach at hg ⊢
  rw [replace_out]
  by_cases e : C.out.src = .var k
  · rw [e, dep_var] at hg; simp at hg
  · rw [subLit_src_ne e]
    exact dep_replace_of_not_dep (by rw [dep_var]; simp) _ hg

/-- Fix the variable `x_i` to the constant `c`. -/
def substConst (C : DC) (i : Nat) (c : Bool) : DC :=
  C.replace (.var i) ⟨.const c, false⟩ (by rw [dep_const]; simp) (by intro h hh; cases hh)

theorem substConst_eval (i : Nat) (c : Bool) (x : Nat → Bool) :
    (C.substConst i c).eval x = C.eval (upd x i c) := by
  unfold substConst; rw [eval_replace_var]; simp [lv]

theorem substConst_reach_iff {i : Nat} {c : Bool} {g : Nat} :
    (C.substConst i c).Reach g ↔ C.Reach g :=
  ⟨fun h => reach_replace (by intro h hh; rw [dep_const] at hh; simp at hh) h,
   fun h => reach_replace_var h⟩

theorem substConst_size (i : Nat) (c : Bool) : (C.substConst i c).size ≤ C.size :=
  size_replace_le (by intro h hh; rw [dep_const] at hh; simp at hh)

@[simp] theorem substConst_gates (i : Nat) (c : Bool) (g : Nat) :
    (C.substConst i c).gates g = Gate.mk (C.gates g).op
      (subLit (Src.var i) (Lit.mk (Src.const c) false) (C.gates g).a)
      (subLit (Src.var i) (Lit.mk (Src.const c) false) (C.gates g).b) := rfl

@[simp] theorem substConst_out (i : Nat) (c : Bool) :
    (C.substConst i c).out = subLit (.var i) ⟨.const c, false⟩ C.out := rfl

theorem substConst_over {V : List Nat} (hnd : V.Nodup) (hO : C.Over V) (i : Nat) (c : Bool) :
    (C.substConst i c).Over (V.erase i) := by
  have key : ∀ l : Lit, (∀ k, l.src = .var k → k ∈ V) →
      ∀ k, (subLit (.var i) ⟨.const c, false⟩ l).src = .var k → k ∈ V.erase i := by
    intro l hl k hk
    by_cases e : l.src = .var i
    · rw [subLit_src_eq e] at hk; cases hk
    · rw [subLit_src_ne e] at hk
      have hki : k ≠ i := fun h => e (by rw [hk, h])
      exact (hnd.mem_erase_iff).2 ⟨hki, hl k hk⟩
  refine ⟨key _ hO.1, fun g hg => ?_⟩
  have hg' := substConst_reach_iff.1 hg
  exact ⟨key _ (hO.2 g hg').1, key _ (hO.2 g hg').2⟩

theorem substConst_computes {V : List Nat} (hnd : V.Nodup) {v : Nat → Bool} {t : Nat}
    (hc : C.Computes V v t) {i : Nat} (hi : i ∈ V) (c : Bool) :
    (C.substConst i c).Computes (V.erase i) v (t + if c then 1 else 0) := by
  intro x
  rw [substConst_eval, hc, wt_erase hi, wt_upd_of_not_mem hnd.not_mem_erase]
  simp only [upd, ite_true]
  congr 1; omega

/-- A reachable gate that reads a constant can be removed: it becomes a constant or (the negation
of) its other input. -/
theorem elim_const {V : List Nat} (hO : C.Over V) {G : Nat} (hG : C.Reach G)
    (hc : (∃ c, (C.gates G).a.src = .const c) ∨ (∃ c, (C.gates G).b.src = .const c)) :
    ∃ (L : Lit) (hL : C.dep (.gate G) L.src = false) (hb : ∀ h, L.src = .gate h → h < C.slots),
      ((∃ c, L.src = .const c) ∨
        ((∃ c, (C.gates G).a.src = .const c) ∧ L.src = (C.gates G).b.src) ∨
        ((∃ c, (C.gates G).b.src = .const c) ∧ L.src = (C.gates G).a.src)) ∧
      (C.replace (.gate G) L hL hb).size + 1 ≤ C.size ∧
      (C.replace (.gate G) L hL hb).Over V ∧
      ∀ x, (C.replace (.gate G) L hL hb).eval x = C.eval x := by
  -- the gate is a unary function `u` of its other input `l`
  have main : ∀ (l : Lit), C.dep (.gate G) l.src = false → (∀ h, l.src = .gate h → h < C.slots) →
      (∀ k, l.src = .var k → k ∈ V) → (∀ h, C.dep (.gate h) l.src = true → C.Reach h) →
      ∀ (u : Bool → Bool), (∀ x, C.sv x (.gate G) = u (C.lv x l)) →
      ∃ (L : Lit) (hL : C.dep (.gate G) L.src = false) (hb : ∀ h, L.src = .gate h → h < C.slots),
        ((∃ c, L.src = .const c) ∨ L.src = l.src) ∧
        (C.replace (.gate G) L hL hb).size + 1 ≤ C.size ∧
        (C.replace (.gate G) L hL hb).Over V ∧
        ∀ x, (C.replace (.gate G) L hL hb).eval x = C.eval x := by
    intro l hl hlb hlV hlr u hu
    have key : ∀ L : Lit, (L.src = l.src ∨ ∃ c, L.src = .const c) →
        (∀ x, C.sv x (.gate G) = C.lv x L) →
        ∃ (L : Lit) (hL : C.dep (.gate G) L.src = false) (hb : ∀ h, L.src = .gate h → h < C.slots),
          ((∃ c, L.src = .const c) ∨ L.src = l.src) ∧
          (C.replace (.gate G) L hL hb).size + 1 ≤ C.size ∧
          (C.replace (.gate G) L hL hb).Over V ∧
          ∀ x, (C.replace (.gate G) L hL hb).eval x = C.eval x := by
      intro L hLs hLv
      have hL : C.dep (.gate G) L.src = false := by
        rcases hLs with h | ⟨c, h⟩
        · rw [h]; exact hl
        · rw [h, dep_const]; simp
      have hb : ∀ h, L.src = .gate h → h < C.slots := by
        intro h hh
        rcases hLs with e | ⟨c, e⟩
        · rw [e] at hh; exact hlb h hh
        · rw [e] at hh; cases hh
      have hLr : ∀ h, C.dep (.gate h) L.src = true → C.Reach h := by
        intro h hh
        rcases hLs with e | ⟨c, e⟩
        · rw [e] at hh; exact hlr h hh
        · rw [e, dep_const] at hh; simp at hh
      refine ⟨L, hL, hb, hLs.symm, size_replace_gate hG hLr, over_replace hO ?_ hLr,
        fun x => eval_replace_gate hLv x⟩
      intro k hk
      rcases hLs with e | ⟨c, e⟩
      · rw [e] at hk; exact hlV k hk
      · rw [e] at hk; cases hk
    cases h0 : u false <;> cases h1 : u true
    · refine key ⟨.const false, false⟩ (Or.inr ⟨false, rfl⟩) (fun x => ?_)
      rw [hu]; unfold lv; simp only [sv_const]; cases C.sv x l.src <;> cases l.neg <;> simp_all
    · refine key l (Or.inl rfl) (fun x => ?_)
      rw [hu]; cases C.lv x l <;> simp_all
    · refine key ⟨l.src, !l.neg⟩ (Or.inl rfl) (fun x => ?_)
      rw [hu]; unfold lv; simp only; cases C.sv x l.src <;> cases l.neg <;> simp_all
    · refine key ⟨.const true, false⟩ (Or.inr ⟨true, rfl⟩) (fun x => ?_)
      rw [hu]; unfold lv; simp only [sv_const]; cases C.sv x l.src <;> cases l.neg <;> simp_all
  have fa := lit_facts_a hO hG
  have fb := lit_facts_b hO hG
  rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨L, hL, hb, hs, h1, h2, h3⟩ := main (C.gates G).b (C.dep_b_false G) fb.1 fb.2.1 fb.2.2
      (fun q => (C.gates G).op (xor (C.gates G).a.neg c) q)
      (fun x => by rw [sv_gate]; unfold lv; rw [hc, sv_const])
    refine ⟨L, hL, hb, ?_, h1, h2, h3⟩
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (Or.inl ⟨⟨c, hc⟩, hs⟩)
  · obtain ⟨L, hL, hb, hs, h1, h2, h3⟩ := main (C.gates G).a (C.dep_a_false G) fa.1 fa.2.1 fa.2.2
      (fun p => (C.gates G).op p (xor (C.gates G).b.neg c))
      (fun x => by rw [sv_gate]; unfold lv; rw [hc, sv_const])
    refine ⟨L, hL, hb, ?_, h1, h2, h3⟩
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (Or.inr ⟨⟨c, hc⟩, hs⟩)

/-- Gate `g` reads a constant. -/
def ReadsConst (C : DC) (g : Nat) : Prop :=
  (∃ c, (C.gates g).a.src = .const c) ∨ (∃ c, (C.gates g).b.src = .const c)

theorem readsConst_replace {s : Src} {L : Lit} {hL : C.dep s L.src = false}
    {hb : ∀ h, L.src = .gate h → h < C.slots} (hs : ∀ c, s ≠ .const c) {g : Nat}
    (h : C.ReadsConst g) : (C.replace s L hL hb).ReadsConst g := by
  unfold ReadsConst at h ⊢
  simp only [replace_gates]
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine Or.inl ⟨c, ?_⟩
    rw [subLit_src_ne (by rw [hc]; exact fun e => hs c e.symm)]; exact hc
  · refine Or.inr ⟨c, ?_⟩
    rw [subLit_src_ne (by rw [hc]; exact fun e => hs c e.symm)]; exact hc

/-- Remove every gate of `K` that reads a constant. -/
theorem elim_list {V : List Nat} : ∀ (K : List Nat) (D0 : DC), (∀ g ∈ K, D0.ReadsConst g) →
    D0.Over V → ∃ D : DC, (∀ g, D.Reach g → D0.Reach g) ∧ (∀ g ∈ K, ¬ D.Reach g) ∧
      D.Over V ∧ ∀ x, D.eval x = D0.eval x
  | [], D0, _, hO => ⟨D0, fun _ h => h, by simp, hO, fun _ => rfl⟩
  | g :: K, D0, hK, hO => by
    by_cases hg : D0.Reach g
    · obtain ⟨L, hL, hb, hs, -, hO1, he1⟩ := elim_const hO hg (hK g (by simp))
      let D1 := D0.replace (.gate g) L hL hb
      have hK1 : ∀ g' ∈ K, D1.ReadsConst g' :=
        fun g' hg' => readsConst_replace (by intro c e; cases e) (hK g' (by simp [hg']))
      obtain ⟨D, h1, h2, h3, h4⟩ := elim_list K D1 hK1 hO1
      have hLr : ∀ h, D0.dep (.gate h) L.src = true → D0.Reach h := by
        intro h hh
        rcases hs with ⟨c, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
        · rw [e, dep_const] at hh; simp at hh
        · rw [e] at hh; exact D0.reach_b hg hh
        · rw [e] at hh; exact D0.reach_a hg hh
      refine ⟨D, fun g' hg' => reach_replace hLr (h1 g' hg'), ?_, h3, fun x => (h4 x).trans (he1 x)⟩
      intro g' hg'
      rcases List.mem_cons.1 hg' with e | e
      · subst e
        intro hD
        have := h1 _ hD
        unfold Reach at this
        have h2' : D1.dep (.gate g') D1.out.src = false :=
          dep_replace_self _ (replace_out_ne (L := L) hL)
        rw [h2'] at this; exact Bool.noConfusion this
      · exact h2 g' e
    · obtain ⟨D, h1, h2, h3, h4⟩ := elim_list K D0 (fun g' hg' => hK g' (by simp [hg'])) hO
      refine ⟨D, h1, ?_, h3, h4⟩
      intro g' hg'
      rcases List.mem_cons.1 hg' with e | e
      · subst e; exact fun h => hg (h1 _ h)
      · exact h2 g' e

end DC

end MetaComplexity.Stockmeyer
