import MetaComplexity.Stockmeyer.Restrict

/-!
# Schnorr's `2n − 3` bound for functions with a window (the base case, `k = 0`)

If the value vector `v_t … v_{t+|V|}` of a symmetric function on `V` contains a window in `W`,
every circuit for it has at least `2|V| − 3` gates (Wegener, Thm 5.2.1 with Thm 5.4.1, `k = 0`).
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC}

/-- Gate `g` reads variable `k`. -/
def Reads (C : DC) (g k : Nat) : Prop := (C.gates g).a.src = .var k ∨ (C.gates g).b.src = .var k

/-- Fixing `x_i` removes every gate that reads it. -/
theorem fix_var {V : List Nat} (hnd : V.Nodup) (hO : C.Over V) {v : Nat → Bool} {t : Nat}
    (hc : C.Computes V v t) {i : Nat} (hi : i ∈ V) (c : Bool) (K : List Nat) (hK : K.Nodup)
    (hKr : ∀ g ∈ K, C.Reach g) (hKi : ∀ g ∈ K, C.Reads g i) :
    ∃ D : DC, D.Over (V.erase i) ∧ D.Computes (V.erase i) v (t + if c then 1 else 0) ∧
      D.size + K.length ≤ C.size := by
  have hrc : ∀ g ∈ K, (C.substConst i c).ReadsConst g := by
    intro g hg
    rcases hKi g hg with h | h
    · exact Or.inl ⟨c, by simp [subLit_src_eq h]⟩
    · exact Or.inr ⟨c, by simp [subLit_src_eq h]⟩
  obtain ⟨D, h1, h2, h3, h4⟩ := elim_list K (C.substConst i c) hrc (substConst_over hnd hO i c)
  refine ⟨D, h3, fun x => by rw [h4]; exact substConst_computes hnd hc hi c x, ?_⟩
  exact size_add_le K hK (fun g hg => substConst_reach_iff.1 (h1 g hg)) hKr h2

/-- Two equal pairs in a window are impossible; in particular `v` is not constant on it. -/
theorem win_not_const {v : Nat → Bool} {m : Nat} (hm : Win v m)
    (h : v m = v (m + 1) ∧ v (m + 1) = v (m + 2)) : False :=
  hm 0 1 (by omega) (by omega) (by omega) (by simp only [Nat.add_zero]; rw [h.1, h.2])

/-- A function with a window depends on every variable. -/
theorem indep_contra {V : List Nat} (hnd : V.Nodup) {v : Nat → Bool} {t m : Nat}
    (hc : C.Computes V v t) (hm : Win v m) (htm : t ≤ m) (hmV : m + 3 ≤ t + V.length)
    {l : Nat} (hl : l ∈ V) (hind : C.dep (.var l) C.out.src = false) : False := by
  have hlen := List.length_erase_of_mem hl
  have hpos := List.length_pos_of_mem hl
  have step : ∀ w, w + 1 ≤ V.length → v (t + w) = v (t + w + 1) := by
    intro w hw
    obtain ⟨x, hx, -⟩ := exists_wt (V.erase l) (hnd.erase l) w (by omega)
    have e := C.eval_congr_var hind (x := upd x l false) (y := upd x l true)
      (fun j hj => by simp [upd, hj])
    rw [hc, hc, wt_erase hl, wt_erase hl, wt_upd_of_not_mem hnd.not_mem_erase,
      wt_upd_of_not_mem hnd.not_mem_erase, hx] at e
    simp only [upd, ite_true] at e
    rw [show t + w + 1 = t + (1 + w) by omega]; simpa using e
  apply win_not_const hm
  constructor
  · have := step (m - t) (by omega); rwa [show t + (m - t) = m by omega] at this
  · have := step (m - t + 1) (by omega); rwa [show t + (m - t + 1) = m + 1 by omega] at this

theorem exists_ne_mem {V : List Nat} (hnd : V.Nodup) (h2 : 2 ≤ V.length) (k : Nat) :
    ∃ l ∈ V, l ≠ k := by
  match V, hnd, h2 with
  | a :: b :: _, hnd, _ =>
      have hab : a ≠ b := fun e => (List.nodup_cons.1 hnd).1 (by simp [e])
      by_cases ha : a = k
      · exact ⟨b, by simp, fun e => hab (ha.trans e.symm)⟩
      · exact ⟨a, by simp, ha⟩

/-- The output of a circuit for a function with a window is a gate. -/
theorem out_gate {V : List Nat} (hnd : V.Nodup) {v : Nat → Bool} {t m : Nat}
    (hc : C.Computes V v t) (hm : Win v m) (htm : t ≤ m) (hmV : m + 3 ≤ t + V.length) :
    ∃ g, C.out.src = .gate g := by
  cases ho : C.out.src with
  | gate g => exact ⟨g, rfl⟩
  | const b =>
      obtain ⟨l, hl, -⟩ := exists_ne_mem hnd (by omega) 0
      exact (indep_contra hnd hc hm htm hmV hl (by rw [ho, dep_const]; simp)).elim
  | var k =>
      obtain ⟨l, hl, hlk⟩ := exists_ne_mem hnd (by omega) k
      exact (indep_contra hnd hc hm htm hmV hl (by rw [ho, dep_var]; simp; exact fun e => hlk e.symm)).elim

/-- If the output gate reads two variables, it is the only reachable gate. -/
theorem reach_eq_of_out_top {g0 i j : Nat} (ho : C.out.src = .gate g0)
    (hi : (C.gates g0).a.src = .var i) (hj : (C.gates g0).b.src = .var j) {h : Nat}
    (hh : C.Reach h) : h = g0 := by
  unfold Reach at hh
  rw [ho, dep_gate, hi, hj, dep_var, dep_var] at hh
  simp at hh; exact hh.symm

/-- Three distinct reachable gates. -/
theorem three_le_size {a b c : Nat} (ha : C.Reach a) (hb : C.Reach b) (hc : C.Reach c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ C.size := by
  have := (show [a, b, c].Nodup by simp [hab, hac, hbc]).length_le_of_subset (l₂ := C.live) (by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with e | e | e <;> subst e <;> exact C.mem_live.2 ‹_›)
  simpa [size] using this

/-- In a clean circuit for a function with a window, some variable of a top gate `A` is read by a
second reachable gate. -/
theorem exists_second_reader {V : List Nat} (hnd : V.Nodup) (hO : C.Over V) {v : Nat → Bool}
    {t m : Nat} (hc : C.Computes V v t) (hm : Win v m) (htm : t ≤ m)
    (hmV : m + 3 ≤ t + V.length) {A i j : Nat} (hA : C.Reach A) (hi : (C.gates A).a.src = .var i)
    (hj : (C.gates A).b.src = .var j) (hij : i ≠ j) :
    ∃ k B, (k = i ∨ k = j) ∧ C.Reach B ∧ B ≠ A ∧ C.Reads B k := by
  refine Classical.byContradiction fun hno => ?_
  obtain ⟨g0, hg0⟩ := out_gate hnd hc hm htm hmV
  refine not_private hnd hO hc hm htm hmV hA hi hj hij (by rw [hg0]; simp) ?_
  intro g hg hgA
  have ri := fun h => hno ⟨i, g, Or.inl rfl, hg, hgA, h⟩
  have rj := fun h => hno ⟨j, g, Or.inr rfl, hg, hgA, h⟩
  unfold Reads at ri rj
  exact ⟨fun e => ri (Or.inl e), fun e => rj (Or.inl e), fun e => ri (Or.inr e),
    fun e => rj (Or.inr e)⟩

/-- **Schnorr's bound** for symmetric functions with a window: `2|V| − 3 ≤ size`. -/
theorem schnorr (V : List Nat) (hnd : V.Nodup) (v : Nat → Bool) (t m : Nat) (hm : Win v m)
    (htm : t ≤ m) (hmV : m + 3 ≤ t + V.length) (C : DC) (hO : C.Over V)
    (hc : C.Computes V v t) : 2 * V.length ≤ C.size + 3 := by
  by_cases hcl : C.Clean
  · obtain ⟨g0, hg0⟩ := out_gate hnd hc hm htm hmV
    have hr0 : C.Reach g0 := by unfold Reach; rw [hg0]; exact C.dep_self _
    obtain ⟨A, hA, ⟨i, hi⟩, ⟨j, hj⟩⟩ := exists_top hcl g0 hr0
    have hij : i ≠ j := fun e => (hcl A hA).2.2.1 (by rw [hi, hj, e])
    have hiV : i ∈ V := (hO.2 A hA).1 i hi
    have hjV : j ∈ V := (hO.2 A hA).2 j hj
    obtain ⟨k, B, hk, hB, hBA, hBk⟩ := exists_second_reader hnd hO hc hm htm hmV hA hi hj hij
    have hkV : k ∈ V := by rcases hk with e | e <;> (subst e; assumption)
    have hAk : C.Reads A k := by rcases hk with e | e <;> subst e <;> simp [Reads, hi, hj]
    by_cases h3 : V.length = 3
    · -- three variables: three gates
      obtain ⟨l, hlV, hli, hlj⟩ : ∃ l ∈ V, l ≠ i ∧ l ≠ j := by
        match V, hnd, h3 with
        | [a, b, c], hnd, _ =>
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
            by_cases ha : a ≠ i ∧ a ≠ j
            · exact ⟨a, by simp, ha⟩
            by_cases hb : b ≠ i ∧ b ≠ j
            · exact ⟨b, by simp, hb⟩
            refine ⟨c, by simp, ?_, ?_⟩ <;> omega
      -- someone reads `x_l`
      obtain ⟨G, hG, hGl⟩ : ∃ G, C.Reach G ∧ C.Reads G l := by
        refine Classical.byContradiction fun hno => indep_contra hnd hc hm htm hmV hlV ?_
        apply dep_var_false_of_unread
        · rw [hg0]; simp
        · intro g hg
          exact ⟨fun e => hno ⟨g, hg, Or.inl e⟩, fun e => hno ⟨g, hg, Or.inr e⟩⟩
      have hGA : G ≠ A := by
        rintro rfl; rcases hGl with e | e
        · rw [hi] at e; exact hli (by cases e; rfl)
        · rw [hj] at e; exact hlj (by cases e; rfl)
      by_cases hGB : G = B
      · subst hGB
        -- `G` reads the two variables `k` and `l`
        have hGtop : ((C.gates G).a.src = .var k ∧ (C.gates G).b.src = .var l) ∨
            ((C.gates G).a.src = .var l ∧ (C.gates G).b.src = .var k) := by
          have hcg := hcl G hG
          rcases hBk with e1 | e1 <;> rcases hGl with e2 | e2
          · rw [e1] at e2; cases e2
            rcases hk with e | e <;> subst e <;> first | exact absurd rfl hli | exact absurd rfl hlj
          · exact Or.inl ⟨e1, e2⟩
          · exact Or.inr ⟨e2, e1⟩
          · rw [e1] at e2; cases e2
            rcases hk with e | e <;> subst e <;> first | exact absurd rfl hli | exact absurd rfl hlj
        by_cases h0A : g0 = A
        · subst h0A; exact absurd (reach_eq_of_out_top hg0 hi hj hG) hGA
        by_cases h0G : g0 = G
        · subst h0G
          rcases hGtop with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact absurd (reach_eq_of_out_top hg0 e1 e2 hA) (Ne.symm hGA)
          · exact absurd (reach_eq_of_out_top hg0 e1 e2 hA) (Ne.symm hGA)
        have := three_le_size hA hG hr0 (Ne.symm hGA) (Ne.symm h0A) (Ne.symm h0G)
        omega
      · have := three_le_size hA hB hG (Ne.symm hBA) (Ne.symm hGA) (Ne.symm hGB)
        omega
    · -- fix `x_k` so that the window survives
      have hc' : ∃ c : Bool, t + (if c then 1 else 0) ≤ m ∧
          m + 3 ≤ t + (if c then 1 else 0) + (V.length - 1) := by
        by_cases h : m + 3 ≤ t + (V.length - 1)
        · exact ⟨false, by simp; omega, by simp; omega⟩
        · exact ⟨true, by simp; omega, by simp; omega⟩
      obtain ⟨c, hc1, hc2⟩ := hc'
      obtain ⟨D, hDO, hDc, hDs⟩ := fix_var hnd hO hc hkV c [A, B]
        (by simp [Ne.symm hBA]) (by simp [hA, hB]) (by simp [hAk, hBk])
      have hlen : (V.erase k).length = V.length - 1 := List.length_erase_of_mem hkV
      have := schnorr (V.erase k) (hnd.erase k) v _ m hm hc1 (by rw [hlen]; exact hc2) D hDO hDc
      simp at hDs
      have := List.length_pos_of_mem hkV
      omega
  · obtain ⟨D, hDs, hDO, hDe⟩ := exists_smaller hO hcl
    have := schnorr V hnd v t m hm htm hmV D hDO (fun x => by rw [hDe]; exact hc x)
    omega
termination_by (V.length, C.size)

end DC

end MetaComplexity.Stockmeyer
