import MetaComplexity.Stockmeyer.Normal

/-!
# Basic facts for gate elimination on symmetric functions

* weights after removing a variable (`wt_erase`) and assignments of any weight (`exists_wt`);
* clean gates are ∧-type or ⊕-type (`op_cases`);
* a clean circuit whose output is a gate has a *top gate*, reading two variables (`exists_top`);
* if the two variables of a top gate are read by nothing else, the output depends on them only
  through that gate (`eval_eq_of_top_private`).
-/

namespace MetaComplexity.Stockmeyer

theorem wt_erase {i : Nat} {x : Nat → Bool} :
    ∀ {V : List Nat}, i ∈ V → wt V x = (if x i then 1 else 0) + wt (V.erase i) x
  | [], h => by simp at h
  | k :: V, h => by
    by_cases e : k = i
    · subst e; simp [wt]
    · have hi : i ∈ V := by simp at h; rcases h with h | h; exact absurd h.symm e; exact h
      rw [List.erase_cons_tail (by simpa using e)]
      simp only [wt]
      rw [wt_erase hi]; omega

theorem wt_upd_of_not_mem {V : List Nat} {i : Nat} (h : i ∉ V) (x : Nat → Bool) (b : Bool) :
    wt V (DC.upd x i b) = wt V x :=
  wt_congr fun k hk => by simp [DC.upd, show k ≠ i from fun e => h (e ▸ hk)]

theorem wt_false (V : List Nat) : wt V (fun _ => false) = 0 := by
  induction V with
  | nil => rfl
  | cons k V ih => simp [wt, ih]

/-- Every weight up to `|V|` is attained (by an assignment that is false outside `V`). -/
theorem exists_wt : ∀ (V : List Nat), V.Nodup → ∀ w, w ≤ V.length →
    ∃ x : Nat → Bool, wt V x = w ∧ ∀ k, k ∉ V → x k = false
  | [], _, w, h => ⟨fun _ => false, by simp at h; simp [wt, h], fun _ _ => rfl⟩
  | k :: V, hnd, w, h => by
    have hk : k ∉ V := (List.nodup_cons.1 hnd).1
    have hnd' : V.Nodup := (List.nodup_cons.1 hnd).2
    by_cases hw : w = 0
    · subst hw; exact ⟨fun _ => false, wt_false _, fun _ _ => rfl⟩
    · obtain ⟨x, hx, hx0⟩ := exists_wt V hnd' (w - 1) (by simp at h; omega)
      refine ⟨DC.upd x k true, ?_, fun j hj => ?_⟩
      · simp only [wt]
        rw [wt_upd_of_not_mem hk, hx]; simp [DC.upd]; omega
      · have : j ≠ k := fun e => hj (by simp [e])
        simp only [DC.upd, this, ite_false]; exact hx0 j (fun h' => hj (by simp [h']))

/-! ## Gate types -/

/-- `op` is ⊕-type: `p ⊕ q ⊕ γ`. -/
def XorType (op : Bool → Bool → Bool) : Prop := ∀ p q, op p q = xor (xor p q) (op false false)

/-- `op` is ∧-type: `((p ⊕ α) ∧ (q ⊕ β)) ⊕ γ`. -/
def AndType (op : Bool → Bool → Bool) : Prop :=
  ∃ α β γ : Bool, ∀ p q, op p q = xor ((xor p α) && (xor q β)) γ

/-- A binary operation that depends on both arguments is ∧-type or ⊕-type. -/
theorem op_cases (op : Bool → Bool → Bool) (h1 : ∃ q, op false q ≠ op true q)
    (h2 : ∃ p, op p false ≠ op p true) : XorType op ∨ AndType op := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨p2, hp2⟩ := h2
  cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;>
    cases h11 : op true true <;>
    first
    | (exfalso; cases q1 <;> cases p2 <;> simp_all <;> done)
    | (left; intro p q; cases p <;> cases q <;> simp_all <;> done)
    | (right; first
        | (refine ⟨false, false, false, ?_⟩; intro p q; cases p <;> cases q <;> simp_all <;> done)
        | (refine ⟨false, false, true, ?_⟩; intro p q; cases p <;> cases q <;> simp_all <;> done)
        | (refine ⟨false, true, false, ?_⟩; intro p q; cases p <;> cases q <;> simp_all <;> done)
        | (refine ⟨false, true, true, ?_⟩; intro p q; cases p <;> cases q <;> simp_all <;> done)
        | (refine ⟨true, false, false, ?_⟩; intro p q; cases p <;> cases q <;> simp_all <;> done)
        | (refine ⟨true, false, true, ?_⟩; intro p q; cases p <;> cases q <;> simp_all <;> done)
        | (refine ⟨true, true, false, ?_⟩; intro p q; cases p <;> cases q <;> simp_all <;> done)
        | (refine ⟨true, true, true, ?_⟩; intro p q; cases p <;> cases q <;> simp_all <;> done))

namespace DC

variable {C : DC}

/-- Below any reachable gate of a clean circuit there is a reachable gate reading two variables. -/
theorem exists_top (hc : C.Clean) : ∀ g, C.Reach g →
    ∃ A, C.Reach A ∧ (∃ i, (C.gates A).a.src = .var i) ∧ (∃ j, (C.gates A).b.src = .var j)
  | g, hg => by
    have hcg := hc g hg
    cases ha : (C.gates g).a.src with
    | const c => exact absurd ha (hcg.1 c)
    | gate h =>
        have := C.wfa g h ha
        exact exists_top hc h (C.reach_a hg (by rw [ha]; exact C.dep_self _))
    | var i =>
      cases hb : (C.gates g).b.src with
      | const c => exact absurd hb (hcg.2.1 c)
      | gate h =>
          have := C.wfb g h hb
          exact exists_top hc h (C.reach_b hg (by rw [hb]; exact C.dep_self _))
      | var j => exact ⟨g, hg, ⟨i, ha⟩, ⟨j, hb⟩⟩
termination_by g => C.rank g

end DC

/-! ## Windows -/

/-- The window `v_m … v_{m+3}` has three distinct length-2 subwords (`w ∈ W` in Wegener). -/
def Win (v : Nat → Bool) (m : Nat) : Prop :=
  ∀ s s', s < 3 → s' < 3 → s ≠ s' → (v (m + s), v (m + s + 1)) ≠ (v (m + s'), v (m + s' + 1))

/-- A number larger than every element of `V`. -/
def fresh (V : List Nat) : Nat := V.foldr (· + ·) 0 + 1

theorem lt_fresh {V : List Nat} {k : Nat} (h : k ∈ V) : k < fresh V := by
  unfold fresh
  induction V with
  | nil => simp at h
  | cons a V ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 h with e | e
      · subst e; omega
      · have := ih e; omega

namespace DC

variable {C : DC}

/-- If the two variables of a top gate `A` are read by nothing but `A`, then the output can be
computed from `A`'s value and the other variables: two inputs that differ only in `x_i, x_j` and
on which `A` agrees give the same output. -/
theorem eval_eq_of_private {V : List Nat} (hO : C.Over V) {A i j : Nat} (hA : C.Reach A)
    (hi : (C.gates A).a.src = .var i) (hj : (C.gates A).b.src = .var j)
    (hout : C.out.src ≠ .var i ∧ C.out.src ≠ .var j)
    (hpriv : ∀ g, C.Reach g → g ≠ A →
      (C.gates g).a.src ≠ .var i ∧ (C.gates g).a.src ≠ .var j ∧
      (C.gates g).b.src ≠ .var i ∧ (C.gates g).b.src ≠ .var j)
    {x y : Nat → Bool} (hxy : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (hA' : C.sv x (.gate A) = C.sv y (.gate A)) : C.eval x = C.eval y := by
  let z := fresh V
  have hiV : i ∈ V := (hO.2 A hA).1 i hi
  have hjV : j ∈ V := (hO.2 A hA).2 j hj
  have hzi : z ≠ i := by have := lt_fresh hiV; omega
  have hzj : z ≠ j := by have := lt_fresh hjV; omega
  have hzV : z ∉ V := fun h => by have := lt_fresh h; omega
  have hL : C.dep (.gate A) (Src.var z) = false := by rw [dep_var]; simp
  -- `C` never reads `x_z`
  have hCz : C.dep (.var z) C.out.src = false := by
    apply dep_var_false_of_unread
    · intro e; exact hzV (hO.1 z e)
    · intro g hg
      exact ⟨fun e => hzV ((hO.2 g hg).1 z e), fun e => hzV ((hO.2 g hg).2 z e)⟩
  have hAz : C.dep (.var z) (.gate A) = false := by
    rw [dep_gate]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · rw [hi, dep_var]; simp; exact fun e => hzi e.symm
    · rw [hj, dep_var]; simp; exact fun e => hzj e.symm
  let D := C.replace (.gate A) ⟨.var z, false⟩ hL (by intro h hh; cases hh)
  have hDx : ∀ w : Nat → Bool, D.eval (upd w z (C.sv w (.gate A))) = C.eval w := by
    intro w
    have h1 : D.eval (upd w z (C.sv w (.gate A))) = C.eval (upd w z (C.sv w (.gate A))) :=
      eval_replace (by intros; rfl) (by
        simp only [lv, sv_var, upd, ite_true, Bool.false_xor]
        exact C.sv_congr_var (k := z) (fun k hk => by simp [upd, hk]) _ hAz)
    rw [h1]
    exact C.eval_congr_var hCz (fun k hk => by simp [upd, hk])
  -- `D` reads neither `x_i` nor `x_j`
  have hDr : ∀ g, D.Reach g → C.Reach g ∧ g ≠ A := by
    intro g hg
    refine ⟨reach_replace (by intro h hh; rw [dep_var] at hh; simp at hh) hg, ?_⟩
    intro e; subst e
    unfold Reach at hg
    have h2 : D.dep (.gate g) D.out.src = false :=
      dep_replace_self _ (replace_out_ne (L := ⟨.var z, false⟩) hL)
    rw [h2] at hg; exact Bool.noConfusion hg
  have hnot : ∀ k, (k = i ∨ k = j) → D.dep (.var k) D.out.src = false := by
    intro k hk
    have hzk : z ≠ k := by rcases hk with e | e <;> (subst e; assumption)
    apply dep_var_false_of_unread
    · show (subLit (.gate A) ⟨.var z, false⟩ C.out).src ≠ .var k
      by_cases e : C.out.src = .gate A
      · rw [subLit_src_eq e]; simpa using hzk
      · rw [subLit_src_ne e]; rcases hk with e' | e' <;> subst e' <;> simp [hout]
    · intro g hg
      obtain ⟨hgC, hgA⟩ := hDr g hg
      have hp := hpriv g hgC hgA
      show (subLit (.gate A) ⟨.var z, false⟩ (C.gates g).a).src ≠ .var k ∧
        (subLit (.gate A) ⟨.var z, false⟩ (C.gates g).b).src ≠ .var k
      constructor
      · by_cases e : (C.gates g).a.src = .gate A
        · rw [subLit_src_eq e]; simpa using hzk
        · rw [subLit_src_ne e]; rcases hk with e' | e' <;> subst e' <;> simp [hp]
      · by_cases e : (C.gates g).b.src = .gate A
        · rw [subLit_src_eq e]; simpa using hzk
        · rw [subLit_src_ne e]; rcases hk with e' | e' <;> subst e' <;> simp [hp]
  rw [← hDx x, ← hDx y, hA']
  let x' := upd x z (C.sv y (.gate A))
  let y' := upd y z (C.sv y (.gate A))
  let m : Nat → Bool := fun k => if k = i then y' k else x' k
  have e1 : D.eval x' = D.eval m :=
    D.eval_congr_var (hnot i (Or.inl rfl)) (fun k hk => by simp [m, hk])
  have e2 : D.eval m = D.eval y' :=
    D.eval_congr_var (hnot j (Or.inr rfl)) (fun k hk => by
      simp only [m]
      by_cases hki : k = i
      · simp [hki]
      · simp only [hki, ite_false, x', y', upd]
        by_cases hkz : k = z
        · simp [hkz]
        · simp [hkz, hxy k hki hk])
  exact e1.trans e2

theorem wt_pair {V : List Nat} {i j : Nat} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j)
    (x : Nat → Bool) :
    wt V x = (if x i then 1 else 0) + (if x j then 1 else 0) + wt ((V.erase i).erase j) x := by
  rw [wt_erase hi, wt_erase ((List.mem_erase_of_ne (Ne.symm hij)).2 hj)]; omega

/-- The value of a gate reading two variables. -/
theorem sv_top {A i j : Nat} (hi : (C.gates A).a.src = .var i) (hj : (C.gates A).b.src = .var j)
    (x : Nat → Bool) :
    C.sv x (.gate A) = (C.gates A).op (xor (C.gates A).a.neg (x i)) (xor (C.gates A).b.neg (x j)) := by
  rw [sv_gate]; unfold lv; rw [hi, hj, sv_var, sv_var]

/-- **Two private variables are impossible.** If a top gate's variables are read by nothing else,
the window gives two weights that the output must tell apart but cannot. -/
theorem not_private {V : List Nat} (hnd : V.Nodup) (hO : C.Over V) {v : Nat → Bool} {t m : Nat}
    (hcomp : C.Computes V v t) (hm : Win v m) (htm : t ≤ m) (hmV : m + 3 ≤ t + V.length)
    {A i j : Nat} (hA : C.Reach A) (hi : (C.gates A).a.src = .var i)
    (hj : (C.gates A).b.src = .var j) (hij : i ≠ j)
    (hout : C.out.src ≠ .var i ∧ C.out.src ≠ .var j)
    (hpriv : ∀ g, C.Reach g → g ≠ A →
      (C.gates g).a.src ≠ .var i ∧ (C.gates g).a.src ≠ .var j ∧
      (C.gates g).b.src ≠ .var i ∧ (C.gates g).b.src ≠ .var j) : False := by
  have hiV : i ∈ V := (hO.2 A hA).1 i hi
  have hjV : j ∈ V := (hO.2 A hA).2 j hj
  let V' := (V.erase i).erase j
  have hV'nd : V'.Nodup := (hnd.erase i).erase j
  have hiV' : i ∉ V' := by
    intro h
    have := (List.mem_erase_of_ne hij).1 h
    exact (hnd.not_mem_erase) this
  have hjV' : j ∉ V' := (hnd.erase i).not_mem_erase
  have hlen : V'.length + 2 = V.length := by
    have h1 := List.length_erase_of_mem hiV
    have h2 := List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm hij)).2 hjV)
    have := List.length_pos_of_mem hiV
    have := List.length_pos_of_mem ((List.mem_erase_of_ne (Ne.symm hij)).2 hjV)
    simp only [V']; omega
  -- assignments with prescribed `(x_i, x_j)` and weight `w` on the rest
  let asg (r : Nat → Bool) (p q : Bool) : Nat → Bool := upd (upd r i p) j q
  have asg_i : ∀ r p q, asg r p q i = p := by intro r p q; simp [asg, upd, hij]
  have asg_j : ∀ r p q, asg r p q j = q := by intro r p q; simp [asg, upd]
  have asg_wt : ∀ r p q, wt V (asg r p q) = (if p then 1 else 0) + (if q then 1 else 0) + wt V' r := by
    intro r p q
    rw [wt_pair hiV hjV hij, asg_i, asg_j]
    congr 1
    exact wt_congr fun k hk => by
      have hki : k ≠ i := fun e => hiV' (e ▸ hk)
      have hkj : k ≠ j := fun e => hjV' (e ▸ hk)
      simp [asg, upd, hki, hkj]
  have asg_A : ∀ r p q, C.sv (asg r p q) (.gate A) =
      (C.gates A).op (xor (C.gates A).a.neg p) (xor (C.gates A).b.neg q) := by
    intro r p q; rw [sv_top hi hj, asg_i, asg_j]
  have asg_eq : ∀ r p q p' q', C.sv (asg r p q) (.gate A) = C.sv (asg r p' q') (.gate A) →
      C.eval (asg r p q) = C.eval (asg r p' q') := by
    intro r p q p' q' h
    exact eval_eq_of_private hO hA hi hj hout hpriv (fun k hki hkj => by
      simp [asg, upd, hki, hkj]) h
  -- the pair of weights that `A` cannot separate
  let pt : Nat → Bool × Bool := fun s => if s = 0 then (false, false) else if s = 1 then (false, true)
    else (true, true)
  have pt_w : ∀ s, s < 3 → (if (pt s).1 then 1 else 0) + (if (pt s).2 then 1 else 0) = s := by
    intro s hs; simp only [pt]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with e | e | e <;> subst e <;> simp
  let φ : Nat → Bool := fun s => (C.gates A).op (xor (C.gates A).a.neg (pt s).1)
    (xor (C.gates A).b.neg (pt s).2)
  obtain ⟨s, s', hs, hs', hss, hφ⟩ : ∃ s s', s < 3 ∧ s' < 3 ∧ s ≠ s' ∧ φ s = φ s' := by
    cases h0 : φ 0 <;> cases h1 : φ 1 <;> cases h2 : φ 2 <;>
      first
      | (refine ⟨0, 1, by omega, by omega, by omega, ?_⟩; rw [h0, h1]; done)
      | (refine ⟨0, 2, by omega, by omega, by omega, ?_⟩; rw [h0, h2]; done)
      | (refine ⟨1, 2, by omega, by omega, by omega, ?_⟩; rw [h1, h2]; done)
  have hv : ∀ w, w ≤ V'.length → v (t + s + w) = v (t + s' + w) := by
    intro w hw
    obtain ⟨r, hr, -⟩ := exists_wt V' hV'nd w hw
    have := asg_eq r (pt s).1 (pt s).2 (pt s').1 (pt s').2 (by rw [asg_A, asg_A]; exact hφ)
    rw [hcomp, hcomp, asg_wt, asg_wt, pt_w s hs, pt_w s' hs', hr] at this
    rw [show t + s + w = t + (s + w) by omega, show t + s' + w = t + (s' + w) by omega]
    exact this
  apply hm s s' hs hs' hss
  have e1 := hv (m - t) (by omega)
  have e2 := hv (m - t + 1) (by omega)
  rw [show t + s + (m - t) = m + s by omega, show t + s' + (m - t) = m + s' by omega] at e1
  rw [show t + s + (m - t + 1) = m + s + 1 by omega,
    show t + s' + (m - t + 1) = m + s' + 1 by omega] at e2
  rw [e1, e2]

end DC

end MetaComplexity.Stockmeyer
