import MetaComplexity.Stockmeyer.Rewire

set_option linter.deprecated false

/-!
# Case 3.1: `E` is a variable

If `G` is the only reader of `A = x_I ⊕ x_J` and of `N = x_J ⊕ x_l`, then for a suitable value of
`x_I ⊕ x_l` the gate `G` does not notice a flip of `x_J`, so neither does the output: the weights
`w` and `w + 1` give the same value over a range that covers the window. Contradiction.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

/-- A binary operation that depends on both arguments is invariant under flipping both arguments
somewhere. -/
theorem exists_flip_inv (op : Bool → Bool → Bool) (h1 : ∃ q, op false q ≠ op true q)
    (h2 : ∃ p, op p false ≠ op p true) : ∃ p q, op (!p) (!q) = op p q := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨p2, hp2⟩ := h2
  cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;>
    cases h11 : op true true <;>
    first
    | (exfalso; cases q1 <;> cases p2 <;> simp_all <;> done)
    | (refine ⟨false, false, ?_⟩; simp [h00, h11] <;> done)
    | (refine ⟨false, true, ?_⟩; simp [h01, h10] <;> done)

variable {D : DC} {V : List Nat} {A I J N : Nat} {E : Lit}

section
variable (P : D.Post V A I J N E)
include P

/-- **Case 3.1** is impossible. -/
theorem Post.var_contra (hnd : V.Nodup) {v : Nat → Bool} {t m k : Nat} (hc : D.Computes V v t)
    (hm : Win v m) (htm : t + (k + 1) ≤ m) (hmV : m + 3 + (k + 1) ≤ t + V.length)
    {G l : Nat} (hG : D.Rd A N G) (hGA : D.RN G (.gate A)) (hGN : D.RN G (.gate N))
    (huniq : ∀ X, D.Rd A N X → X = G) (hE : E.src = .var l) : False := by
  have hAN := P.A_ne_N
  have hab := two_inputs (P.clean G hG.1).2.2.1 hGA hGN (by simp [hAN])
  have hlV : l ∈ V := (P.over.2 N P.reachN).2 l (by rw [P.N_b]; exact hE)
  have hlI : l ≠ I := fun e => P.EI (by rw [hE, e])
  have hlJ : l ≠ J := fun e => P.EJ (by rw [hE, e])
  obtain ⟨hAo, hNo⟩ := P.out_ne hnd hc hm htm hmV
  obtain ⟨g0, hg0⟩ := out_gate hnd hc hm (by omega) (by omega)
  obtain ⟨p0, q0, hpq⟩ := exists_flip_inv (D.gates G).op (P.clean G hG.1).2.2.2.1
    (P.clean G hG.1).2.2.2.2
  -- the values of the two inputs of `G`
  have lvA : ∀ x, D.sv x (.gate A) = xor (xor (x I) (x J))
      (xor (xor (D.gates A).a.neg (D.gates A).b.neg) ((D.gates A).op false false)) := P.sv_A
  have lvN : ∀ x, D.sv x (.gate N) = xor (xor (x J) (xor E.neg (x l))) ((D.gates N).op false false) := by
    intro x; rw [P.sv_N]; unfold lv; rw [hE, sv_var]
  -- the parity `x_I ⊕ x_l` that makes `G` blind to `x_J`
  let ρ : Bool := xor (xor p0 q0) (xor (xor (xor (D.gates G).a.neg (D.gates G).b.neg)
    (xor (xor (D.gates A).a.neg (D.gates A).b.neg) ((D.gates A).op false false)))
    (xor E.neg ((D.gates N).op false false)))
  have blind : ∀ x, xor (x I) (x l) = ρ →
      (D.gates G).op (!D.lv x (D.gates G).a) (!D.lv x (D.gates G).b) =
        (D.gates G).op (D.lv x (D.gates G).a) (D.lv x (D.gates G).b) := by
    intro x hx
    have key : ∀ a b : Bool, xor a b = xor p0 q0 →
        (D.gates G).op (!a) (!b) = (D.gates G).op a b := by
      intro a b hab'
      by_cases ha : a = p0
      · have : b = q0 := by subst ha; cases a <;> cases b <;> cases q0 <;> simp_all
        subst ha; subst this; exact hpq
      · have ha' : a = !p0 := by cases a <;> cases p0 <;> simp_all
        have hb' : b = !q0 := by subst ha'; cases b <;> cases p0 <;> cases q0 <;> simp_all
        rw [ha', hb']; simp only [Bool.not_not]; exact hpq.symm
    apply key
    unfold lv
    rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, lvA, lvN] <;> simp only [ρ] at hx <;>
      revert hx <;>
      generalize (D.gates G).a.neg = n1 <;> generalize (D.gates G).b.neg = n2 <;>
      generalize (D.gates A).a.neg = n3 <;> generalize (D.gates A).b.neg = n4 <;>
      generalize (D.gates A).op false false = o1 <;> generalize (D.gates N).op false false = o2 <;>
      generalize E.neg = n5 <;> generalize x I = xi <;> generalize x l = xl <;> generalize x J = xj <;>
      cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> cases o1 <;> cases o2 <;> cases n5 <;>
      cases xi <;> cases xl <;> cases xj <;> cases p0 <;> cases q0 <;> decide
  -- flipping `x_J` changes nothing when `x_I ⊕ x_l = ρ`
  let S : Src → Prop := fun u => u = .var J ∨ u = .gate A ∨ u = .gate N
  haveI hdec : DecidablePred S := fun _ => Classical.propDecidable _
  have flipJ : ∀ x, xor (x I) (x l) = ρ → D.eval (flip2 x J J) = D.eval x := by
    intro x hx
    have hfv := flip_values (C := D) (S := S) (i := J) (j := J) (by intro k; simp [S])
      (by intro c' hS; rcases hS with e | e | e <;> cases e) x
      (by
        intro g hg hS
        rcases hS with e | e | e
        · cases e
        · cases e
          refine ⟨P.xorA, ?_⟩
          rcases P.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> simp [S, P.IJ]
        · cases e
          refine ⟨P.xorN, ?_⟩
          rw [P.N_a, P.N_b, hE]; simp [S, hlJ])
      (by
        intro g hg hS
        by_cases hgG : g = G
        · subst hgG
          have hSa : S (D.gates g).a.src := by
            rcases hab with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rw [e1] <;> simp [S]
          have hSb : S (D.gates g).b.src := by
            rcases hab with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e2] <;> simp [S]
          exact ⟨⟨fun _ => hSb, fun _ => hSa⟩, fun _ => blind x hx⟩
        · have notS : ∀ u, ((D.gates g).a.src = u ∨ (D.gates g).b.src = u) → ¬ S u := by
            intro u hu hSu
            rcases hSu with e | e | e <;> subst e
            · rcases P.onlyJ g hg hu with e | e <;> subst e <;> simp [S] at hS
            · exact hgG (huniq g ⟨hg, Or.inl hu⟩)
            · exact hgG (huniq g ⟨hg, Or.inr hu⟩)
          exact ⟨⟨fun h => absurd h (notS _ (Or.inl rfl)), fun h => absurd h (notS _ (Or.inr rfl))⟩,
            fun h => absurd h (notS _ (Or.inl rfl))⟩)
      D.out.src (fun g e => by unfold Reach; rw [e]; exact D.dep_self _)
    have hS0 : ¬ S D.out.src := by
      rw [hg0]; intro h
      rcases h with e | e | e
      · cases e
      · exact hAo (by rw [hg0, e])
      · exact hNo (by rw [hg0, e])
    unfold eval lv; rw [hfv]; simp [hS0]
  -- weights
  let V3 := ((V.erase J).erase I).erase l
  have hI' : I ∈ V.erase J := (List.mem_erase_of_ne P.IJ).2 P.hI
  have hl' : l ∈ (V.erase J).erase I := (List.mem_erase_of_ne hlI).2 ((List.mem_erase_of_ne hlJ).2 hlV)
  have hnd3 : V3.Nodup := ((hnd.erase J).erase I).erase l
  have hlen3 : V3.length + 3 = V.length := by
    have h1 := List.length_erase_of_mem P.hJ
    have h2 := List.length_erase_of_mem hI'
    have h3 := List.length_erase_of_mem hl'
    have := List.length_pos_of_mem P.hJ
    have := List.length_pos_of_mem hI'
    have := List.length_pos_of_mem hl'
    simp only [V3]; omega
  have notin3 : ∀ k, k ∈ V3 → k ≠ J ∧ k ≠ I ∧ k ≠ l := by
    intro k hk
    refine ⟨fun e => hnd.not_mem_erase (e ▸ List.mem_of_mem_erase (List.mem_of_mem_erase hk)),
      fun e => (hnd.erase J).not_mem_erase (e ▸ List.mem_of_mem_erase hk),
      fun e => ((hnd.erase J).erase I).not_mem_erase (e ▸ hk)⟩
  have wtV : ∀ y : Nat → Bool, wt V y = (if y J then 1 else 0) + (if y I then 1 else 0) +
      (if y l then 1 else 0) + wt V3 y := by
    intro y
    rw [wt_erase P.hJ, wt_erase hI', wt_erase hl']; simp only [V3]; omega
  have step : ∀ w, w ≤ V3.length →
      v (t + (if ρ then 1 else 0) + w) = v (t + (if ρ then 1 else 0) + w + 1) := by
    intro w hw
    obtain ⟨x0, hx0, hout0⟩ := exists_wt V3 hnd3 w hw
    let x := upd x0 I ρ
    have hxJ : x J = false := by
      simp only [x, upd, Ne.symm P.IJ, ite_false]
      exact hout0 J (fun h => (notin3 J h).1 rfl)
    have hxl : x l = false := by
      simp only [x, upd, hlI, ite_false]
      exact hout0 l (fun h => (notin3 l h).2.2 rfl)
    have hxI : x I = ρ := by simp [x, upd]
    have e := flipJ x (by rw [hxI, hxl]; simp)
    rw [hc, hc, wtV, wtV] at e
    have w1 : wt V3 (flip2 x J J) = w := by
      rw [← hx0]; apply wt_congr; intro k hk
      obtain ⟨n1, n2, _⟩ := notin3 k hk
      simp [flip2, x, upd, n1, n2]
    have w2 : wt V3 x = w := by
      rw [← hx0]; apply wt_congr; intro k hk
      obtain ⟨_, n2, _⟩ := notin3 k hk
      simp [x, upd, n2]
    rw [w1, w2] at e
    have f1 : flip2 x J J J = true := by simp [flip2, hxJ]
    have f2 : flip2 x J J I = ρ := by simp [flip2, P.IJ, hxI]
    have f3 : flip2 x J J l = false := by simp [flip2, hlJ, hxl]
    rw [f1, f2, f3, hxJ, hxI, hxl] at e
    simp only [ite_true, ite_false, Bool.false_eq_true] at e
    rw [show t + (if ρ then 1 else 0) + w + 1 = t + (1 + (if ρ = true then 1 else 0) + 0 + w) by
      split <;> omega]
    rw [show t + (if ρ then 1 else 0) + w = t + (0 + (if ρ = true then 1 else 0) + 0 + w) by
      split <;> omega]
    exact e.symm
  have hr : (if ρ then 1 else 0) ≤ 1 := by split <;> omega
  apply win_not_const hm
  constructor
  · have := step (m - t - (if ρ then 1 else 0)) (by omega)
    rwa [show t + (if ρ then 1 else 0) + (m - t - (if ρ then 1 else 0)) = m by omega] at this
  · have := step (m - t - (if ρ then 1 else 0) + 1) (by omega)
    rwa [show t + (if ρ then 1 else 0) + (m - t - (if ρ then 1 else 0) + 1) = m + 1 by omega] at this

end

end DC

end MetaComplexity.Stockmeyer
