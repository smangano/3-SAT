import MetaComplexity.Stockmeyer.Avoid

set_option linter.deprecated false

/-!
# Appending gates

`C.append K G R` adds the gates `G 0, …, G (K-1)` in fresh slots `C.slots, …, C.slots + K - 1`
with ranks `R j`. Nothing old reads them, so old nodes keep their values and paths.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

/-- Ranks after appending. -/
def appRank (C : DC) (K : Nat) (R : Nat → Nat) (h : Nat) : Nat :=
  if C.slots ≤ h ∧ h < C.slots + K then R (h - C.slots) else C.rank h

/-- Gates after appending. -/
def appGate (C : DC) (K : Nat) (G : Nat → Gate) (g : Nat) : Gate :=
  if C.slots ≤ g ∧ g < C.slots + K then G (g - C.slots) else C.gates g

theorem appRank_old {C : DC} {K : Nat} {R : Nat → Nat} {h : Nat} (hh : h < C.slots) :
    C.appRank K R h = C.rank h := by
  unfold appRank; rw [if_neg (by omega)]

theorem appGate_old {C : DC} {K : Nat} {G : Nat → Gate} {h : Nat} (hh : h < C.slots) :
    C.appGate K G h = C.gates h := by
  unfold appGate; rw [if_neg (by omega)]

/-- Append `K` gates. -/
def append (C : DC) (K : Nat) (G : Nat → Gate) (R : Nat → Nat)
    (ha : ∀ j h, j < K → (G j).a.src = .gate h → h < C.slots + K ∧ C.appRank K R h < R j)
    (hb : ∀ j h, j < K → (G j).b.src = .gate h → h < C.slots + K ∧ C.appRank K R h < R j) :
    DC where
  slots := C.slots + K
  gates := C.appGate K G
  rank := C.appRank K R
  out := C.out
  wfa g h hh := by
    unfold appGate at hh
    by_cases e : C.slots ≤ g ∧ g < C.slots + K
    · rw [if_pos e] at hh
      have := (ha _ h (by omega) hh).2
      unfold appRank at this ⊢; rw [if_pos e]; exact this
    · rw [if_neg e] at hh
      have h1 := C.bnda g h hh
      rw [appRank_old h1]; unfold appRank; rw [if_neg e]; exact C.wfa g h hh
  wfb g h hh := by
    unfold appGate at hh
    by_cases e : C.slots ≤ g ∧ g < C.slots + K
    · rw [if_pos e] at hh
      have := (hb _ h (by omega) hh).2
      unfold appRank at this ⊢; rw [if_pos e]; exact this
    · rw [if_neg e] at hh
      have h1 := C.bndb g h hh
      rw [appRank_old h1]; unfold appRank; rw [if_neg e]; exact C.wfb g h hh
  bnda g h hh := by
    unfold appGate at hh
    by_cases e : C.slots ≤ g ∧ g < C.slots + K
    · rw [if_pos e] at hh; exact (ha _ h (by omega) hh).1
    · rw [if_neg e] at hh; have := C.bnda g h hh; omega
  bndb g h hh := by
    unfold appGate at hh
    by_cases e : C.slots ≤ g ∧ g < C.slots + K
    · rw [if_pos e] at hh; exact (hb _ h (by omega) hh).1
    · rw [if_neg e] at hh; have := C.bndb g h hh; omega
  bndo h hh := by have := C.bndo h hh; omega

variable {C : DC} {K : Nat} {G : Nat → Gate} {R : Nat → Nat}
  {ha : ∀ j h, j < K → (G j).a.src = .gate h → h < C.slots + K ∧ C.appRank K R h < R j}
  {hb : ∀ j h, j < K → (G j).b.src = .gate h → h < C.slots + K ∧ C.appRank K R h < R j}

@[simp] theorem append_slots : (C.append K G R ha hb).slots = C.slots + K := rfl
@[simp] theorem append_out : (C.append K G R ha hb).out = C.out := rfl

theorem append_gates_old {g : Nat} (hg : g < C.slots) : (C.append K G R ha hb).gates g = C.gates g :=
  appGate_old hg

theorem append_gates_new {j : Nat} (hj : j < K) :
    (C.append K G R ha hb).gates (C.slots + j) = G j := by
  show C.appGate K G _ = _
  unfold appGate; rw [if_pos (by omega)]; congr 1; omega

theorem append_rank_old {g : Nat} (hg : g < C.slots) : (C.append K G R ha hb).rank g = C.rank g :=
  appRank_old hg

theorem append_rank_new {j : Nat} (hj : j < K) :
    (C.append K G R ha hb).rank (C.slots + j) = R j := by
  show C.appRank K R _ = _
  unfold appRank; rw [if_pos (by omega)]; congr 1; omega

/-- A node of the old circuit. -/
def Old (C : DC) (u : Src) : Prop := ∀ h, u = .gate h → h < C.slots

theorem Old.a {g : Nat} (_ : g < C.slots) : C.Old (C.gates g).a.src := fun h e => C.bnda g h e
theorem Old.b {g : Nat} (_ : g < C.slots) : C.Old (C.gates g).b.src := fun h e => C.bndb g h e

theorem append_srk_old {u : Src} (hu : C.Old u) : (C.append K G R ha hb).srk u = C.srk u := by
  cases u with
  | gate h => simp only [srk]; rw [append_rank_old (hu h rfl)]
  | _ => rfl

theorem sv_append_old (x : Nat → Bool) : ∀ u, C.Old u → (C.append K G R ha hb).sv x u = C.sv x u
  | u, hu => by
    match u with
    | .var k => simp
    | .const c => simp
    | .gate g =>
        have hg := hu g rfl
        rw [sv_gate, sv_gate, append_gates_old hg]
        unfold lv
        rw [sv_append_old x _ (Old.a hg), sv_append_old x _ (Old.b hg)]
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a g
  · exact C.srk_b g

theorem lv_append_old (x : Nat → Bool) {l : Lit} (hl : C.Old l.src) :
    (C.append K G R ha hb).lv x l = C.lv x l := by
  unfold lv; rw [sv_append_old x _ hl]

theorem dep_append_old (s : Src) : ∀ u, C.Old u → (C.append K G R ha hb).dep s u = C.dep s u
  | u, hu => by
    match u with
    | .var k => rw [dep_var, dep_var]
    | .const c => rw [dep_const, dep_const]
    | .gate g =>
        have hg := hu g rfl
        rw [dep_gate, dep_gate, append_gates_old hg, dep_append_old s _ (Old.a hg),
          dep_append_old s _ (Old.b hg)]
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a g
  · exact C.srk_b g

theorem eval_append (x : Nat → Bool) : (C.append K G R ha hb).eval x = C.eval x := by
  unfold eval; rw [append_out, lv_append_old x (fun h e => C.bndo h e)]

theorem reach_append_old {g : Nat} (hg : g < C.slots) :
    (C.append K G R ha hb).Reach g ↔ C.Reach g := by
  unfold Reach; rw [append_out, dep_append_old _ _ (fun h e => C.bndo h e)]

end DC

end MetaComplexity.Stockmeyer
