import MetaComplexity.Stockmeyer.Step

/-!
# The flip lemma

If a set `S` of nodes contains the variables `x_i, x_j`, every gate of `S` is ⊕-type and reads
exactly one node of `S`, and every other reachable gate reads none or two nodes of `S` (and is
⊕-type in the latter case), then flipping `x_i` and `x_j` together flips exactly the nodes of `S`
and leaves the output unchanged. For a function with a window this is impossible: the weights
`w` and `w + 2` would always give the same value.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC}

/-- `x` with variables `i` and `j` flipped. -/
def flip2 (x : Nat → Bool) (i j : Nat) : Nat → Bool :=
  fun k => if k = i ∨ k = j then !x k else x k

theorem flip_values {S : Src → Prop} [DecidablePred S] {i j : Nat}
    (hvar : ∀ k, S (.var k) ↔ (k = i ∨ k = j)) (hconst : ∀ c, ¬ S (.const c))
    (x : Nat → Bool)
    (hin : ∀ g, C.Reach g → S (.gate g) →
      XorType (C.gates g).op ∧ (S (C.gates g).a.src ↔ ¬ S (C.gates g).b.src))
    (hout : ∀ g, C.Reach g → ¬ S (.gate g) →
      (S (C.gates g).a.src ↔ S (C.gates g).b.src) ∧
      (S (C.gates g).a.src → (C.gates g).op (!C.lv x (C.gates g).a) (!C.lv x (C.gates g).b) =
        (C.gates g).op (C.lv x (C.gates g).a) (C.lv x (C.gates g).b))) :
    ∀ u, (∀ g, u = .gate g → C.Reach g) →
      C.sv (flip2 x i j) u = xor (decide (S u)) (C.sv x u) := by
  intro u
  induction u using (measure C.srk).wf.induction with
  | h u ih =>
    intro hu
    match u, hu with
    | .var k, _ =>
        simp only [sv_var, flip2]
        by_cases hk : k = i ∨ k = j
        · simp [hk, (hvar k).2 hk]
        · simp [hk, show ¬ S (.var k) from fun h => hk ((hvar k).1 h)]
    | .const c, _ => simp [hconst c]
    | .gate g, hu =>
        have hg := hu g rfl
        have ia : ∀ g', (C.gates g).a.src = .gate g' → C.Reach g' :=
          fun g' e => C.reach_a hg (by rw [e]; exact C.dep_self _)
        have ib : ∀ g', (C.gates g).b.src = .gate g' → C.Reach g' :=
          fun g' e => C.reach_b hg (by rw [e]; exact C.dep_self _)
        have ha := ih _ (C.srk_a g) (fun g' e => ia g' e)
        have hb := ih _ (C.srk_b g) (fun g' e => ib g' e)
        rw [sv_gate, sv_gate]
        have la : C.lv (flip2 x i j) (C.gates g).a =
            xor (decide (S (C.gates g).a.src)) (C.lv x (C.gates g).a) := by
          unfold lv; rw [ha]; cases decide (S (C.gates g).a.src) <;> simp
        have lb : C.lv (flip2 x i j) (C.gates g).b =
            xor (decide (S (C.gates g).b.src)) (C.lv x (C.gates g).b) := by
          unfold lv; rw [hb]; cases decide (S (C.gates g).b.src) <;> simp
        rw [la, lb]
        by_cases hS : S (.gate g)
        · obtain ⟨hx, hab⟩ := hin g hg hS
          rw [hx, hx (C.lv x _)]
          by_cases hsa : S (C.gates g).a.src
          · have hsb : ¬ S (C.gates g).b.src := hab.1 hsa
            simp [hS, hsa, hsb]
          · have hsb : S (C.gates g).b.src := Classical.byContradiction fun h => hsa (hab.2 h)
            simp [hS, hsa, hsb]
        · obtain ⟨hab, hx⟩ := hout g hg hS
          by_cases hsa : S (C.gates g).a.src
          · have hsb := hab.1 hsa
            simp only [hS, hsa, hsb, decide_true, decide_false, Bool.true_xor, Bool.false_xor]
            exact hx hsa
          · have hsb : ¬ S (C.gates g).b.src := fun h => hsa (hab.2 h)
            simp [hS, hsa, hsb]

theorem xor_flip_inv {op : Bool → Bool → Bool} (h : XorType op) (p q : Bool) :
    op (!p) (!q) = op p q := by
  rw [h, h p q]; cases p <;> cases q <;> rfl

/-- **Flip lemma.** Under the hypotheses above (and if the output is not in `S`), a function with
a window is impossible. -/
theorem flip_contra {V : List Nat} (hnd : V.Nodup) {v : Nat → Bool} {t m : Nat}
    (hc : C.Computes V v t) (hm : Win v m) (htm : t ≤ m) (hmV : m + 3 ≤ t + V.length)
    {S : Src → Prop} [DecidablePred S] {i j : Nat} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j)
    (hvar : ∀ k, S (.var k) ↔ (k = i ∨ k = j)) (hconst : ∀ c, ¬ S (.const c))
    (hin : ∀ g, C.Reach g → S (.gate g) →
      XorType (C.gates g).op ∧ (S (C.gates g).a.src ↔ ¬ S (C.gates g).b.src))
    (hout : ∀ g, C.Reach g → ¬ S (.gate g) →
      (S (C.gates g).a.src ↔ S (C.gates g).b.src) ∧
      (S (C.gates g).a.src → XorType (C.gates g).op))
    (hoS : ¬ S C.out.src) : False := by
  have hev : ∀ x, C.eval (flip2 x i j) = C.eval x := by
    intro x; unfold eval lv
    rw [flip_values hvar hconst x hin (fun g hg hS => ⟨(hout g hg hS).1,
      fun ha => xor_flip_inv ((hout g hg hS).2 ha) _ _⟩) _ (fun g e => by
      unfold Reach; rw [e]; exact C.dep_self _)]
    simp [hoS]
  let V' := (V.erase i).erase j
  have hV'nd : V'.Nodup := (hnd.erase i).erase j
  have hiV' : i ∉ V' := fun h => hnd.not_mem_erase ((List.mem_erase_of_ne hij).1 h)
  have hjV' : j ∉ V' := (hnd.erase i).not_mem_erase
  have hlen : V'.length + 2 = V.length := by
    have h1 := List.length_erase_of_mem hi
    have h2 := List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm hij)).2 hj)
    have := List.length_pos_of_mem hi
    have := List.length_pos_of_mem ((List.mem_erase_of_ne (Ne.symm hij)).2 hj)
    simp only [V']; omega
  have step : ∀ w, w ≤ V'.length → v (t + w) = v (t + w + 2) := by
    intro w hw
    obtain ⟨r, hr, -⟩ := exists_wt V' hV'nd w hw
    let x := upd (upd r i false) j false
    have e := hev x
    rw [hc, hc, wt_pair hi hj hij, wt_pair hi hj hij] at e
    have h1 : wt V' (flip2 x i j) = w := by
      rw [← hr]; exact wt_congr fun k hk => by
        have hki : k ≠ i := fun e => hiV' (e ▸ hk)
        have hkj : k ≠ j := fun e => hjV' (e ▸ hk)
        simp [flip2, x, upd, hki, hkj]
    have h2 : wt V' x = w := by
      rw [← hr]; exact wt_congr fun k hk => by
        have hki : k ≠ i := fun e => hiV' (e ▸ hk)
        have hkj : k ≠ j := fun e => hjV' (e ▸ hk)
        simp [x, upd, hki, hkj]
    rw [h1, h2] at e
    simp [flip2, x, upd, hij, Ne.symm hij] at e
    rw [show t + w + 2 = t + (1 + 1 + w) by omega]
    rw [show t + w = t + (0 + 0 + w) by omega]
    simpa using e.symm
  apply hm 0 2 (by omega) (by omega) (by omega)
  have e1 := step (m - t) (by omega)
  have e2 := step (m - t + 1) (by omega)
  rw [show t + (m - t) = m by omega, show m + 2 = m + 2 by rfl] at e1
  rw [show t + (m - t + 1) = m + 1 by omega] at e2
  simp only [Nat.add_zero]
  rw [e1, e2]

end DC

end MetaComplexity.Stockmeyer
