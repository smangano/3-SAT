import MetaComplexity.Stockmeyer.Measure

/-!
# Paths

* `dep_step`: a path out of gate `g` leaves through a reader of `g`;
* `IsChain.walk`: a path out of a chain gate follows the chain until it ends or reaches its target;
* paths after a replacement.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC}

/-- `h` reads node `X`. -/
def RN (C : DC) (h : Nat) (X : Src) : Prop := (C.gates h).a.src = X ∨ (C.gates h).b.src = X

theorem RN.rank_lt {h g : Nat} (hr : C.RN h (.gate g)) : C.rank g < C.rank h := by
  rcases hr with e | e
  · exact C.wfa h g e
  · exact C.wfb h g e

theorem RN.srk_lt {h : Nat} {X : Src} (hr : C.RN h X) : C.srk X < C.srk (.gate h) := by
  rcases hr with e | e
  · rw [← e]; exact C.srk_a h
  · rw [← e]; exact C.srk_b h

theorem RN.dep {h : Nat} {X : Src} (hr : C.RN h X) : C.dep X (.gate h) = true := by
  rcases hr with e | e
  · exact C.dep_a (by rw [e]; exact C.dep_self _)
  · exact C.dep_b (by rw [e]; exact C.dep_self _)

theorem dep_srk_le {s : Src} : ∀ u, C.dep s u = true → C.srk s ≤ C.srk u
  | u, hu => by
    match u with
    | .var j => rw [dep_var] at hu; simp at hu; subst hu; exact Nat.le_refl _
    | .const c => rw [dep_const] at hu; simp at hu; subst hu; exact Nat.le_refl _
    | .gate h =>
        rw [dep_gate] at hu
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hu
        rcases hu with (e | e) | e
        · rw [e]; exact Nat.le_refl _
        · have := dep_srk_le _ e; have := C.srk_a h; omega
        · have := dep_srk_le _ e; have := C.srk_b h; omega
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a h
  · exact C.srk_b h

/-- A path out of `X` (to some other node) leaves through a reader of `X`. -/
theorem dep_step {X : Src} : ∀ u, C.dep X u = true → u ≠ X → ∃ h, C.RN h X ∧ C.dep (.gate h) u = true
  | u, hu, hne => by
    match u with
    | .var j => rw [dep_var] at hu; simp at hu; exact absurd hu hne
    | .const c => rw [dep_const] at hu; simp at hu; exact absurd hu hne
    | .gate g =>
        rw [dep_gate] at hu
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hu
        rcases hu with (e | e) | e
        · exact absurd e hne
        · by_cases ha : (C.gates g).a.src = X
          · exact ⟨g, Or.inl ha, C.dep_self _⟩
          · obtain ⟨h, h1, h2⟩ := dep_step _ e ha
            exact ⟨h, h1, C.dep_a h2⟩
        · by_cases ha : (C.gates g).b.src = X
          · exact ⟨g, Or.inr ha, C.dep_self _⟩
          · obtain ⟨h, h1, h2⟩ := dep_step _ e ha
            exact ⟨h, h1, C.dep_b h2⟩
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a g
  · exact C.srk_b g

/-- `u` reads only reachable gates. -/
def RC (C : DC) (u : Src) : Prop := ∀ h, C.dep (.gate h) u = true → C.Reach h

theorem RC.of_reach {g : Nat} (hg : C.Reach g) : C.RC (.gate g) := fun _ hh => C.reach_of_dep hg hh

theorem RC.of_RN {g : Nat} {X : Src} (hg : C.Reach g) (hr : C.RN g X) : C.RC X := by
  intro h hh
  rcases hr with e | e
  · exact C.reach_a hg (by rw [e]; exact hh)
  · exact C.reach_b hg (by rw [e]; exact hh)

theorem IsChain.dep_le {q : Nat} {c : Nat → Nat} (hc : C.IsChain q c) {r : Nat} :
    ∀ r', r ≤ r' → r' < q → C.dep (.gate (c r)) (.gate (c r')) = true := by
  intro r' h1 h2
  induction r' with
  | zero => have : r = 0 := by omega
            subst this; exact C.dep_self _
  | succ r' ih =>
    by_cases e : r = r' + 1
    · subst e; exact C.dep_self _
    · have hn := (hc.next r' (by omega)).2.2.1
      exact C.dep_trans (ih (by omega) (by omega)) _ hn.dep

/-- A path from a chain gate to `u` (whose cone is reachable) follows the chain. -/
theorem IsChain.walk {q : Nat} {c : Nat → Nat} (hc : C.IsChain q c) {u : Src} (hu : C.RC u) :
    ∀ n r, r + n + 1 = q → C.dep (.gate (c r)) u = true →
      ∃ r', r ≤ r' ∧ r' < q ∧ C.dep (.gate (c r')) u = true ∧ (u = .gate (c r') ∨ r' + 1 = q)
  | 0, r, hn, hd => ⟨r, Nat.le_refl _, by omega, hd, Or.inr (by omega)⟩
  | n + 1, r, hn, hd => by
    by_cases e : u = .gate (c r)
    · exact ⟨r, Nat.le_refl _, by omega, hd, Or.inl e⟩
    · obtain ⟨h, h1, h2⟩ := dep_step _ hd e
      have := hc.uniq (by omega : r + 1 < q) (hu h h2) h1
      subst this
      obtain ⟨r', a, b, d, f⟩ := IsChain.walk hc hu n (r + 1) (by omega) h2
      exact ⟨r', by omega, b, d, f⟩

/-! ## Paths after a replacement -/

variable {s : Src} {L : Lit} {hL : C.dep s L.src = false} {hb : ∀ h, L.src = .gate h → h < C.slots}

/-- Paths that avoid `s` are unchanged. -/
theorem dep_replace_eq (t : Src) : ∀ u, C.dep s u = false →
    (C.replace s L hL hb).dep t u = C.dep t u
  | u, hu => by
    match u with
    | .var j => rw [dep_var, dep_var]
    | .const c => rw [dep_const, dep_const]
    | .gate g =>
        rw [dep_gate] at hu
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu
        have ha : (C.gates g).a.src ≠ s := fun e => by rw [e, C.dep_self] at hu; simp at hu
        have hb' : (C.gates g).b.src ≠ s := fun e => by rw [e, C.dep_self] at hu; simp at hu
        rw [dep_gate, dep_gate, replace_gates]
        simp only
        rw [subLit_src_ne ha, subLit_src_ne hb', dep_replace_eq t _ hu.1.2, dep_replace_eq t _ hu.2]
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a g
  · exact C.srk_b g

/-- Whatever read `s` now reads `L`. -/
theorem dep_replace_L : ∀ u, u ≠ s → C.dep s u = true → (C.replace s L hL hb).dep L.src u = true
  | u, hne, hu => by
    match u with
    | .var j => rw [dep_var] at hu; simp at hu; exact absurd hu hne
    | .const c => rw [dep_const] at hu; simp at hu; exact absurd hu hne
    | .gate g =>
        rw [dep_gate] at hu
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hu
        rcases hu with (e | e) | e
        · exact absurd e hne
        · apply dep_a; rw [replace_gates]; simp only
          by_cases ha : (C.gates g).a.src = s
          · rw [subLit_src_eq ha]; exact dep_self _ _
          · rw [subLit_src_ne ha]; exact dep_replace_L _ ha e
        · apply dep_b; rw [replace_gates]; simp only
          by_cases ha : (C.gates g).b.src = s
          · rw [subLit_src_eq ha]; exact dep_self _ _
          · rw [subLit_src_ne ha]; exact dep_replace_L _ ha e
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a g
  · exact C.srk_b g

/-- After replacing a gate `s` by a literal `L`, `L` is reachable if `s` was. -/
theorem reach_replace_L {G h : Nat} {hL : C.dep (.gate G) L.src = false}
    {hb : ∀ h, L.src = .gate h → h < C.slots} (hG : C.Reach G) (hL' : L.src = .gate h) :
    (C.replace (.gate G) L hL hb).Reach h := by
  unfold Reach
  rw [replace_out, ← hL']
  by_cases e : C.out.src = .gate G
  · rw [subLit_src_eq e]; exact dep_self _ _
  · rw [subLit_src_ne e]; exact dep_replace_L _ e hG

end DC

end MetaComplexity.Stockmeyer
