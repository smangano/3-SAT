import MetaComplexity.Stockmeyer.Endgame

set_option linter.deprecated false

/-!
# Case 3.2: rewiring

If `G` is the only reader of `A = x_I ⊕ x_J` and of `N = x_J ⊕ E`, and `E` is a gate, then
`A' = x_I ⊕ E` can replace `A`: `A = A' ⊕ N ⊕ const`, so `G` is a function `G'` of `A'` and `N`.
Same size, one gate fewer reading two variables.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {D : DC} {V : List Nat} {A I J N : Nat} {E : Lit}

/-- `A' = x_I ⊕ P`. -/
def rwA (I Pg : Nat) : Gate := ⟨fun p r => xor p r, ⟨.var I, false⟩, ⟨.gate Pg, false⟩⟩

/-- `G'`, reading `A'` (in slot `n0`) instead of `A`. -/
def rwG (D : DC) (A G n0 : Nat) (c' : Bool) : Gate :=
  if (D.gates G).a.src = .gate A then
    ⟨fun u w => (D.gates G).op (xor u w) w, ⟨.gate n0, c'⟩, (D.gates G).b⟩
  else ⟨fun w u => (D.gates G).op w (xor u w), (D.gates G).a, ⟨.gate n0, c'⟩⟩

def rwGates (D : DC) (A I G Pg : Nat) (c' : Bool) (j : Nat) : Gate :=
  if j = 0 then rwA I Pg else D.rwG A G D.slots c'

def rwR (D : DC) (N Pg : Nat) (j : Nat) : Nat :=
  if j = 0 then D.rank Pg + 1 else max (D.rank Pg + 1) (D.rank N) + 1

theorem rw_ok {G Pg : Nat} (c' : Bool)
    (hab : ((D.gates G).a.src = .gate A ∧ (D.gates G).b.src = .gate N) ∨
      ((D.gates G).a.src = .gate N ∧ (D.gates G).b.src = .gate A))
    (hPg : Pg < D.slots) (hN : N < D.slots) (hAN : A ≠ N) (j h : Nat) (hj : j < 2)
    (e : (D.rwGates A I G Pg c' j).a.src = .gate h ∨ (D.rwGates A I G Pg c' j).b.src = .gate h) :
    h < D.slots + 2 ∧ D.appRank 2 (D.rwR N Pg) h < D.rwR N Pg j := by
  unfold rwGates at e
  by_cases j0 : j = 0
  · subst j0
    simp only [ite_true, rwA] at e
    rcases e with e | e
    · cases e
    · cases e
      refine ⟨by omega, ?_⟩
      rw [appRank_old hPg]; simp [rwR]
  · rw [if_neg j0] at e
    have j1 : j = 1 := by omega
    subst j1
    have r0 : D.appRank 2 (D.rwR N Pg) D.slots = D.rank Pg + 1 := by
      unfold appRank; rw [if_pos (by omega)]; simp [rwR]
    have rN : D.appRank 2 (D.rwR N Pg) N = D.rank N := appRank_old hN
    have r1 : D.rwR N Pg 1 = max (D.rank Pg + 1) (D.rank N) + 1 := by simp [rwR]
    unfold rwG at e
    split at e
    · next ha =>
      have hb : (D.gates G).b.src = .gate N := by
        rcases hab with ⟨_, e2⟩ | ⟨e1, _⟩
        · exact e2
        · rw [ha] at e1; cases e1; exact absurd rfl hAN
      rcases e with e | e
      · cases e; refine ⟨by omega, ?_⟩; rw [r0, r1]; omega
      · rw [hb] at e; cases e; refine ⟨by omega, ?_⟩; rw [rN, r1]; omega
    · next ha =>
      have ha' : (D.gates G).a.src = .gate N := by
        rcases hab with ⟨e1, _⟩ | ⟨e1, _⟩
        · exact absurd e1 ha
        · exact e1
      rcases e with e | e
      · rw [ha'] at e; cases e; refine ⟨by omega, ?_⟩; rw [rN, r1]; omega
      · cases e; refine ⟨by omega, ?_⟩; rw [r0, r1]; omega

/-- The circuit with `A'` and `G'` appended. -/
def rwExt (D : DC) (A I N G Pg : Nat) (c' : Bool)
    (hab : ((D.gates G).a.src = .gate A ∧ (D.gates G).b.src = .gate N) ∨
      ((D.gates G).a.src = .gate N ∧ (D.gates G).b.src = .gate A))
    (hPg : Pg < D.slots) (hN : N < D.slots) (hAN : A ≠ N) : DC :=
  D.append 2 (D.rwGates A I G Pg c') (D.rwR N Pg)
    (fun j h hj e => rw_ok c' hab hPg hN hAN j h hj (Or.inl e))
    (fun j h hj e => rw_ok c' hab hPg hN hAN j h hj (Or.inr e))

section
variable (P : D.Post V A I J N E)
include P

theorem Post.sv_A (x : Nat → Bool) : D.sv x (.gate A) =
    xor (xor (x I) (x J)) (xor (xor (D.gates A).a.neg (D.gates A).b.neg) ((D.gates A).op false false)) := by
  rw [sv_gate, P.xorA]; unfold lv
  rcases P.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, sv_var, sv_var] <;>
    cases (D.gates A).a.neg <;> cases (D.gates A).b.neg <;> cases x I <;> cases x J <;>
    cases (D.gates A).op false false <;> rfl

theorem Post.sv_N (x : Nat → Bool) : D.sv x (.gate N) =
    xor (xor (x J) (D.lv x E)) ((D.gates N).op false false) := by
  rw [sv_gate, P.xorN, P.N_a, P.N_b]; simp [lv]

end

section
variable {G Pg : Nat} {c' : Bool}
  {hab : ((D.gates G).a.src = .gate A ∧ (D.gates G).b.src = .gate N) ∨
      ((D.gates G).a.src = .gate N ∧ (D.gates G).b.src = .gate A)}
  {hPg : Pg < D.slots} {hN : N < D.slots} {hAN : A ≠ N}

theorem rwExt_old {g : Nat} (hg : g < D.slots) :
    (D.rwExt A I N G Pg c' hab hPg hN hAN).gates g = D.gates g := by
  unfold rwExt; exact append_gates_old hg

theorem rwExt_n0 : (D.rwExt A I N G Pg c' hab hPg hN hAN).gates D.slots = rwA I Pg := by
  unfold rwExt
  have := append_gates_new (C := D) (K := 2) (G := D.rwGates A I G Pg c') (R := D.rwR N Pg)
    (ha := fun j h hj e => rw_ok c' hab hPg hN hAN j h hj (Or.inl e))
    (hb := fun j h hj e => rw_ok c' hab hPg hN hAN j h hj (Or.inr e)) (j := 0) (by omega)
  simpa [rwGates] using this

theorem rwExt_n1 : (D.rwExt A I N G Pg c' hab hPg hN hAN).gates (D.slots + 1) = D.rwG A G D.slots c' := by
  unfold rwExt
  have := append_gates_new (C := D) (K := 2) (G := D.rwGates A I G Pg c') (R := D.rwR N Pg)
    (ha := fun j h hj e => rw_ok c' hab hPg hN hAN j h hj (Or.inl e))
    (hb := fun j h hj e => rw_ok c' hab hPg hN hAN j h hj (Or.inr e)) (j := 1) (by omega)
  simpa [rwGates] using this

theorem rwExt_sv_old (x : Nat → Bool) {u : Src} (hu : D.Old u) :
    (D.rwExt A I N G Pg c' hab hPg hN hAN).sv x u = D.sv x u := by
  unfold rwExt; exact sv_append_old x u hu

theorem rwExt_dep_old (s : Src) {u : Src} (hu : D.Old u) :
    (D.rwExt A I N G Pg c' hab hPg hN hAN).dep s u = D.dep s u := by
  unfold rwExt; exact dep_append_old s u hu

theorem rwExt_slots : (D.rwExt A I N G Pg c' hab hPg hN hAN).slots = D.slots + 2 := rfl
theorem rwExt_out : (D.rwExt A I N G Pg c' hab hPg hN hAN).out = D.out := rfl

end

section
variable (P : D.Post V A I J N E)
include P

/-- **Case 3.2.** -/
theorem Post.rewire {G Pg : Nat} (hG : D.Rd A N G) (hGA : D.RN G (.gate A))
    (hGN : D.RN G (.gate N)) (huniq : ∀ X, D.Rd A N X → X = G) (hE : E.src = .gate Pg)
    (hout : D.out.src ≠ .gate A) :
    ∃ D' : DC, D'.Over V ∧ (∀ x, D'.eval x = D.eval x) ∧ D'.size ≤ D.size ∧ D'.wires < D.wires := by
  have hAN := P.A_ne_N
  have hab := two_inputs (P.clean G hG.1).2.2.1 hGA hGN (by simp [hAN])
  have hPg : Pg < D.slots := D.bndb N Pg (by rw [P.N_b]; exact hE)
  have hN : N < D.slots := D.reach_lt P.reachN
  have hGlt : G < D.slots := D.reach_lt hG.1
  have hAlt : A < D.slots := D.reach_lt P.reachA
  let κA := xor (xor (D.gates A).a.neg (D.gates A).b.neg) ((D.gates A).op false false)
  let oN := (D.gates N).op false false
  let c' : Bool := if (D.gates G).a.src = .gate A then
      xor (xor (D.gates G).a.neg κA) (xor (xor (D.gates G).b.neg E.neg) oN)
    else xor (xor (D.gates G).b.neg κA) (xor (xor (D.gates G).a.neg E.neg) oN)
  let Dx := D.rwExt A I N G Pg c' hab hPg hN hAN
  have hold : ∀ x u, D.Old u → Dx.sv x u = D.sv x u := fun x u hu => rwExt_sv_old x hu
  have svA' : ∀ x, Dx.sv x (.gate D.slots) = xor (x I) (D.sv x (.gate Pg)) := by
    intro x; rw [sv_gate, rwExt_n0]; simp only [rwA]; unfold lv
    rw [sv_var, hold x _ (fun _ e => by cases e; exact hPg)]; simp
  have hlvE : ∀ x, D.lv x E = xor E.neg (D.sv x (.gate Pg)) := by intro x; unfold lv; rw [hE]
  have hlit : ∀ x (l : Lit), D.Old l.src → Dx.lv x l = D.lv x l := by
    intro x l hl; unfold lv; rw [hold x _ hl]
  -- `G'` computes `G`
  have hval : ∀ x, Dx.sv x (.gate (D.slots + 1)) = Dx.sv x (.gate G) := by
    intro x
    rw [show Dx.sv x (.gate G) = D.sv x (.gate G) from hold x _ (fun _ e => by cases e; exact hGlt),
      sv_gate, sv_gate]
    rw [show Dx.gates (D.slots + 1) = D.rwG A G D.slots c' from rwExt_n1]
    unfold rwG
    have oldA : D.Old (D.gates G).a.src := Old.a hGlt
    have oldB : D.Old (D.gates G).b.src := Old.b hGlt
    split
    · next ha =>
      have hb : (D.gates G).b.src = .gate N := by
        rcases hab with ⟨_, e2⟩ | ⟨e1, _⟩
        · exact e2
        · rw [ha] at e1; cases e1; exact absurd rfl hAN
      simp only
      rw [hlit x _ oldB]
      have e1 : Dx.lv x ⟨.gate D.slots, c'⟩ = xor c' (xor (x I) (D.sv x (.gate Pg))) := by
        unfold lv; rw [svA']
      rw [e1]
      congr 1
      have la : D.lv x (D.gates G).a = xor (D.gates G).a.neg (D.sv x (.gate A)) := by
        unfold lv; rw [ha]
      have lb : D.lv x (D.gates G).b = xor (D.gates G).b.neg (D.sv x (.gate N)) := by
        unfold lv; rw [hb]
      rw [la, lb, P.sv_A, P.sv_N, hlvE]
      simp only [c', ha, ite_true, κA, oN]
      generalize (D.gates G).a.neg = n1
      generalize (D.gates G).b.neg = n2
      generalize D.sv x (.gate Pg) = p
      generalize (D.gates A).a.neg = n3
      generalize (D.gates A).b.neg = n4
      generalize (D.gates A).op false false = o1
      generalize (D.gates N).op false false = o2
      generalize E.neg = n5
      cases n1 <;> cases n2 <;> cases p <;> cases n3 <;> cases n4 <;> cases o1 <;> cases o2 <;>
        cases n5 <;> cases x I <;> cases x J <;> rfl
    · next ha =>
      have ha' : (D.gates G).a.src = .gate N := by
        rcases hab with ⟨e1, _⟩ | ⟨e1, _⟩
        · exact absurd e1 ha
        · exact e1
      have hb : (D.gates G).b.src = .gate A := by
        rcases hab with ⟨e1, _⟩ | ⟨_, e2⟩
        · exact absurd e1 ha
        · exact e2
      simp only
      rw [hlit x _ oldA]
      have e1 : Dx.lv x ⟨.gate D.slots, c'⟩ = xor c' (xor (x I) (D.sv x (.gate Pg))) := by
        unfold lv; rw [svA']
      rw [e1]
      congr 1
      have la : D.lv x (D.gates G).a = xor (D.gates G).a.neg (D.sv x (.gate N)) := by
        unfold lv; rw [ha']
      have lb : D.lv x (D.gates G).b = xor (D.gates G).b.neg (D.sv x (.gate A)) := by
        unfold lv; rw [hb]
      rw [la, lb, P.sv_A, P.sv_N, hlvE]
      simp only [c', ha, ite_false, κA, oN]
      generalize (D.gates G).a.neg = n1
      generalize (D.gates G).b.neg = n2
      generalize D.sv x (.gate Pg) = p
      generalize (D.gates A).a.neg = n3
      generalize (D.gates A).b.neg = n4
      generalize (D.gates A).op false false = o1
      generalize (D.gates N).op false false = o2
      generalize E.neg = n5
      cases n1 <;> cases n2 <;> cases p <;> cases n3 <;> cases n4 <;> cases o1 <;> cases o2 <;>
        cases n5 <;> cases x I <;> cases x J <;> rfl
  -- the inputs of `G'` are `A'` and `N`
  have hG'in : ∀ u, ((Dx.gates (D.slots + 1)).a.src = u ∨ (Dx.gates (D.slots + 1)).b.src = u) →
      u = .gate D.slots ∨ u = .gate N := by
    intro u hu
    rw [show Dx.gates (D.slots + 1) = D.rwG A G D.slots c' from rwExt_n1] at hu
    unfold rwG at hu
    split at hu
    · next ha =>
      rcases hab with ⟨_, e2⟩ | ⟨e1, _⟩
      · rcases hu with e | e
        · exact Or.inl e.symm
        · exact Or.inr (e2 ▸ e).symm
      · rw [ha] at e1; cases e1; exact absurd rfl hAN
    · next ha =>
      rcases hab with ⟨e1, _⟩ | ⟨e1, _⟩
      · exact absurd e1 ha
      · rcases hu with e | e
        · exact Or.inr (e1 ▸ e).symm
        · exact Or.inl e.symm
  have hGrN := hGN.rank_lt
  have hPgN : D.rank Pg < D.rank N := RN.rank_lt (show D.RN N (.gate Pg) from Or.inr (by rw [P.N_b]; exact hE))
  have hdA' : ∀ g, g < D.slots → Dx.dep (.gate g) (.gate D.slots) = D.dep (.gate g) (.gate Pg) := by
    intro g hg
    rw [dep_gate, show Dx.gates D.slots = rwA I Pg from rwExt_n0]
    simp only [rwA, dep_var]
    rw [rwExt_dep_old (u := .gate Pg) _ (fun _ e => by cases e; exact hPg)]
    simp
    intro e; omega
  have hdG' : ∀ g, g < D.slots → Dx.dep (.gate g) (.gate (D.slots + 1)) = true →
      D.dep (.gate g) (.gate Pg) = true ∨ D.dep (.gate g) (.gate N) = true := by
    intro g hg hd
    rw [dep_gate] at hd
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
    rcases hd with (e | e) | e
    · simp at e; omega
    · rcases hG'in _ (Or.inl rfl) with e' | e' <;> rw [e'] at e
      · rw [hdA' g hg] at e; exact Or.inl e
      · rw [rwExt_dep_old (u := .gate N) _ (fun _ e => by cases e; exact hN)] at e; exact Or.inr e
    · rcases hG'in _ (Or.inr rfl) with e' | e' <;> rw [e'] at e
      · rw [hdA' g hg] at e; exact Or.inl e
      · rw [rwExt_dep_old (u := .gate N) _ (fun _ e => by cases e; exact hN)] at e; exact Or.inr e
  have hL : Dx.dep (.gate G) (.gate (D.slots + 1)) = false := by
    refine Classical.byContradiction fun hd => ?_
    simp only [Bool.not_eq_false] at hd
    rcases hdG' G hGlt hd with e | e
    · have := D.dep_false_of_srk_lt (g := G) (.gate Pg) (by simp [srk]; omega)
      rw [this] at e; exact Bool.noConfusion e
    · have := D.dep_false_of_srk_lt (g := G) (.gate N) (by simp [srk]; omega)
      rw [this] at e; exact Bool.noConfusion e
  let D' := Dx.replace (.gate G) ⟨.gate (D.slots + 1), false⟩ hL
    (by intro h e; cases e; rw [rwExt_slots]; omega)
  have hev : ∀ x, D'.eval x = D.eval x := by
    intro x
    rw [eval_replace_gate (fun y => by rw [← hval y]; simp [lv]) x]
    unfold eval; rw [rwExt_out]; unfold lv; rw [hold x _ (fun h e => D.bndo h e)]
  have hPgR : D.Reach Pg := RC.of_RN P.reachN (show D.RN N (.gate Pg) from Or.inr (by rw [P.N_b]; exact hE))
    Pg (dep_self _ _)
  have viaG' : ∀ g, g < D.slots → Dx.dep (.gate g) (.gate (D.slots + 1)) = true → D.Reach g := by
    intro g hg hd
    rcases hdG' g hg hd with e | e
    · exact D.reach_of_dep hPgR e
    · exact D.reach_of_dep P.reachN e
  have hD'slots : D'.slots = D.slots + 2 := rfl
  have hreach : ∀ g, D'.Reach g → g < D.slots → D.Reach g := by
    intro g hg hlt
    unfold Reach at hg
    rw [replace_out] at hg
    by_cases eo : Dx.out.src = .gate G
    · rw [subLit_src_eq eo] at hg
      rcases dep_replace _ _ hg with h1 | h1 <;> exact viaG' g hlt h1
    · rw [subLit_src_ne eo] at hg
      rcases dep_replace _ _ hg with h1 | h1
      · rw [rwExt_out, rwExt_dep_old _ (fun h e => D.bndo h e)] at h1; exact h1
      · exact viaG' g hlt h1
  have nG : ¬ D'.Reach G := by
    intro hg; unfold Reach at hg
    have h2 := dep_replace_self (C := Dx) (s := .gate G) (L := ⟨.gate (D.slots + 1), false⟩) (hL := hL)
      (hb := by intro h e; cases e; rw [rwExt_slots]; omega) _
      (replace_out_ne (C := Dx) (L := ⟨.gate (D.slots + 1), false⟩) hL)
    rw [replace_out] at hg
    rw [h2] at hg; exact Bool.noConfusion hg
  have hD'gates : ∀ g, D'.gates g = ⟨(Dx.gates g).op,
      subLit (.gate G) ⟨.gate (D.slots + 1), false⟩ (Dx.gates g).a,
      subLit (.gate G) ⟨.gate (D.slots + 1), false⟩ (Dx.gates g).b⟩ := fun g => rfl
  have nA : ¬ D'.Reach A := by
    intro hA
    have hAout : D'.out.src ≠ .gate A := by
      show (subLit (.gate G) _ Dx.out).src ≠ _
      rw [rwExt_out]
      by_cases eo : D.out.src = .gate G
      · rw [subLit_src_eq eo]; simp; omega
      · rw [subLit_src_ne eo]; exact hout
    obtain ⟨h, hh, hrd⟩ := exists_reader hA hAout
    have hlt : h < D.slots + 2 := by have := D'.reach_lt hh; rwa [hD'slots] at this
    have hold' : h < D.slots := by
      refine Classical.byContradiction fun hn => ?_
      rcases (show h = D.slots ∨ h = D.slots + 1 by omega) with rfl | rfl
      · rw [hD'gates, show Dx.gates D.slots = rwA I Pg from rwExt_n0] at hrd
        simp only [rwA] at hrd
        rcases hrd with e | e
        · simp at e
        · rw [subLit_src] at e; split at e
          · simp at e; omega
          · simp at e; exact P.EA (by rw [hE, e])
      · rw [hD'gates] at hrd; simp only at hrd
        have toA : ∀ u, (u = .gate D.slots ∨ u = .gate N) →
            (subLit (.gate G) ⟨.gate (D.slots + 1), false⟩ ⟨u, false⟩).src ≠ .gate A := by
          intro u hu e
          rw [subLit_src] at e; split at e
          · simp at e; omega
          · rcases hu with rfl | rfl
            · simp at e; omega
            · simp at e; exact hAN e.symm
        rcases hrd with e | e
        · have := hG'in _ (Or.inl rfl)
          exact toA _ this (by simpa using e)
        · have := hG'in _ (Or.inr rfl)
          exact toA _ this (by simpa using e)
    have hrdD : D.RN h (.gate A) := by
      rw [hD'gates, rwExt_old hold'] at hrd; simp only at hrd
      rcases hrd with e | e
      · left; rw [subLit_src] at e; split at e
        · simp at e; omega
        · exact e
      · right; rw [subLit_src] at e; split at e
        · simp at e; omega
        · exact e
    have := huniq h ⟨hreach h hh hold', Or.inl hrdD⟩
    subst this; exact nG hh
  -- the comparison
  let φ : Nat → Nat := fun g => if g = D.slots then A else if g = D.slots + 1 then G else g
  have hr : ∀ g, D'.Reach g → D.Reach (φ g) := by
    intro g hg
    have hlt : g < D.slots + 2 := by have := D'.reach_lt hg; rwa [hD'slots] at this
    simp only [φ]
    split
    · exact P.reachA
    · split
      · exact hG.1
      · exact hreach g hg (by omega)
  have hinj : ∀ g g', D'.Reach g → D'.Reach g' → φ g = φ g' → g = g' := by
    intro g g' hg hg' e
    have l1 : g < D.slots + 2 := by have := D'.reach_lt hg; rwa [hD'slots] at this
    have l2 : g' < D.slots + 2 := by have := D'.reach_lt hg'; rwa [hD'slots] at this
    simp only [φ] at e
    split at e <;> split at e <;> (try split at e) <;> (try split at e) <;> (try omega) <;>
      (try (subst e; first | exact absurd hg' nA | exact absurd hg nA | exact absurd hg' nG |
        exact absurd hg nG)) <;> (try (exact absurd e hAN.symm)) <;> (try (exact absurd e.symm hAN.symm))
    all_goals first
      | (exfalso; have := hG.1; have := P.rd_ne hG; omega)
      | (exfalso; rcases P.rd_ne hG with ⟨h1, _⟩; exact h1 (by omega))
  have hw : ∀ g, D'.Reach g → vv (D'.gates g) ≤ vv (D.gates (φ g)) := by
    intro g hg
    have hlt : g < D.slots + 2 := by have := D'.reach_lt hg; rwa [hD'slots] at this
    rw [hD'gates]
    apply vv_le
    simp only [isVar_subLit]
    simp only [φ]
    split
    · next e => subst e; rw [show Dx.gates D.slots = rwA I Pg from rwExt_n0]
                intro _ hb; obtain ⟨_, e⟩ := hb; cases e
    · split
      · next e1 e2 =>
        subst e2
        intro ha hb
        obtain ⟨k, ek⟩ := ha
        rcases hG'in _ (Or.inl rfl) with e | e <;> rw [e] at ek <;> cases ek
      · next e1 e2 => rw [rwExt_old (by omega)]; exact fun a b => ⟨a, b⟩
  have vvA : vv (D.gates A) = 1 := by
    unfold vv; rcases P.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  have hR1 : D'.Reach (D.slots + 1) := by
    apply reach_replace_L _ rfl
    exact (reach_append_old (C := D) hGlt).2 hG.1
  have hR0 : D'.Reach D.slots := by
    have hin : ∃ l, (l = (Dx.gates (D.slots + 1)).a ∨ l = (Dx.gates (D.slots + 1)).b) ∧
        l.src = .gate D.slots := by
      rw [show Dx.gates (D.slots + 1) = D.rwG A G D.slots c' from rwExt_n1]
      by_cases ha : (D.gates G).a.src = .gate A
      · simp only [rwG, ha, ite_true]; exact ⟨⟨.gate D.slots, c'⟩, Or.inl rfl, rfl⟩
      · simp only [rwG, ha, ite_false]; exact ⟨⟨.gate D.slots, c'⟩, Or.inr rfl, rfl⟩
    obtain ⟨l, hl, hls⟩ := hin
    have hsub : (subLit (.gate G) ⟨.gate (D.slots + 1), false⟩ l).src = .gate D.slots := by
      rw [subLit_src_ne (by rw [hls]; simp; omega)]; exact hls
    rcases hl with rfl | rfl
    · exact D'.reach_a hR1 (by rw [hD'gates]; simp only; rw [hsub]; exact dep_self _ _)
    · exact D'.reach_b hR1 (by rw [hD'gates]; simp only; rw [hsub]; exact dep_self _ _)
  have hstrict : ∃ g, D'.Reach g ∧ vv (D'.gates g) < vv (D.gates (φ g)) := by
    refine ⟨D.slots, hR0, ?_⟩
    simp only [φ, ite_true]
    rw [vvA, hD'gates, show Dx.gates D.slots = rwA I Pg from rwExt_n0]
    simp only [rwA]
    have hb : ∃ h, (subLit (.gate G) ⟨.gate (D.slots + 1), false⟩ ⟨.gate Pg, false⟩).src = .gate h := by
      rw [subLit_src]; split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨h, hh⟩ := hb
    unfold vv
    rw [subLit_src_ne (show (Src.var I) ≠ .gate G by simp), hh]
    simp
  have hmeas := size_wires_le φ hr hinj hw
  refine ⟨D', ?_, hev, hmeas.1, hmeas.2.2 hstrict⟩
  -- `D'` reads only variables of `V`
  have hO := P.over
  refine ⟨?_, fun g hg => ?_⟩
  · intro k e
    have : Dx.out.src = .var k := var_of_subLit e
    rw [rwExt_out] at this; exact hO.1 k this
  · have hlt : g < D.slots + 2 := by have := D'.reach_lt hg; rwa [hD'slots] at this
    rw [hD'gates]; simp only
    by_cases hs : g < D.slots
    · rw [rwExt_old hs]
      have := hO.2 g (hreach g hg hs)
      exact ⟨fun k e => this.1 k (var_of_subLit e), fun k e => this.2 k (var_of_subLit e)⟩
    · rcases (show g = D.slots ∨ g = D.slots + 1 by omega) with rfl | rfl
      · rw [show Dx.gates D.slots = rwA I Pg from rwExt_n0]
        simp only [rwA]
        refine ⟨fun k e => ?_, fun k e => ?_⟩
        · have := var_of_subLit e; simp at this; subst this; exact P.hI
        · have := var_of_subLit e; simp at this
      · refine ⟨fun k e => ?_, fun k e => ?_⟩
        · rcases hG'in _ (Or.inl rfl) with e' | e' <;> rw [var_of_subLit e] at e' <;> cases e'
        · rcases hG'in _ (Or.inr rfl) with e' | e' <;> rw [var_of_subLit e] at e' <;> cases e'

end

end DC

end MetaComplexity.Stockmeyer
