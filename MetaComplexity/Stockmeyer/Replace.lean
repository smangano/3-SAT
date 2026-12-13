import MetaComplexity.Stockmeyer.Basic

/-!
# Replacing a node by a literal

`C.replace s L` redirects every reference to the node `s` (a variable or a gate) to the literal
`L`, keeping polarities. It is the one surgery the gate-elimination proofs use:

* with `s` a variable, it is a substitution `x_k := L` (`eval_replace_var`);
* with `s` a gate that computes the same function as `L`, it removes that gate without changing
  what the circuit computes (`eval_replace_gate`, `size_replace_gate`).

`L` must not depend on `s`, so the result is still acyclic: the ranks of the nodes that depend on
`s` are raised above the rank of `L`.
-/

namespace MetaComplexity.Stockmeyer

/-- `l` after redirecting references to `s` to `L`. -/
def subLit (s : Src) (L : Lit) (l : Lit) : Lit :=
  if l.src = s then ⟨L.src, xor l.neg L.neg⟩ else l

theorem subLit_src_eq {s : Src} {L l : Lit} (h : l.src = s) :
    subLit s L l = ⟨L.src, xor l.neg L.neg⟩ := by simp [subLit, h]

theorem subLit_src_ne {s : Src} {L l : Lit} (h : l.src ≠ s) : subLit s L l = l := by
  simp [subLit, h]

@[simp] theorem subLit_src (s : Src) (L l : Lit) :
    (subLit s L l).src = if l.src = s then L.src else l.src := by
  by_cases h : l.src = s <;> simp [subLit, h]

namespace DC

variable (C : DC)

theorem dep_ne_of_dep_false {s u : Src} (h : C.dep s u = false) : u ≠ s := by
  intro hu; subst hu; rw [C.dep_self] at h; exact Bool.noConfusion h

/-- Redirect every reference to `s` to the literal `L`. -/
def replace (s : Src) (L : Lit) (hL : C.dep s L.src = false)
    (hb : ∀ h, L.src = .gate h → h < C.slots) : DC where
  slots := C.slots
  gates g := { op := (C.gates g).op, a := subLit s L (C.gates g).a, b := subLit s L (C.gates g).b }
  rank g := C.rank g + (if C.dep s (.gate g) then C.srk L.src + 1 else 0)
  out := subLit s L C.out
  wfa g h hh := by
    simp only at hh ⊢
    by_cases ha : (C.gates g).a.src = s
    · rw [subLit_src_eq ha] at hh
      simp only at hh
      have hdg : C.dep s (.gate g) = true := C.dep_a (by rw [ha]; exact C.dep_self s)
      have hdh : C.dep s (.gate h) = false := by rw [← hh]; exact hL
      simp only [hdg, hdh, srk, hh, Bool.false_eq_true, ite_false, ite_true]
      omega
    · rw [subLit_src_ne ha] at hh
      have hlt := C.wfa g h hh
      by_cases hdh : C.dep s (.gate h) = true
      · have hdg : C.dep s (.gate g) = true := C.dep_a (by rw [hh]; exact hdh)
        simp only [hdh, hdg, ite_true]; omega
      · simp only [Bool.not_eq_true] at hdh
        simp only [hdh, Bool.false_eq_true, ite_false]; split <;> omega
  wfb g h hh := by
    simp only at hh ⊢
    by_cases ha : (C.gates g).b.src = s
    · rw [subLit_src_eq ha] at hh
      simp only at hh
      have hdg : C.dep s (.gate g) = true := C.dep_b (by rw [ha]; exact C.dep_self s)
      have hdh : C.dep s (.gate h) = false := by rw [← hh]; exact hL
      simp only [hdg, hdh, srk, hh, Bool.false_eq_true, ite_false, ite_true]
      omega
    · rw [subLit_src_ne ha] at hh
      have hlt := C.wfb g h hh
      by_cases hdh : C.dep s (.gate h) = true
      · have hdg : C.dep s (.gate g) = true := C.dep_b (by rw [hh]; exact hdh)
        simp only [hdh, hdg, ite_true]; omega
      · simp only [Bool.not_eq_true] at hdh
        simp only [hdh, Bool.false_eq_true, ite_false]; split <;> omega
  bnda g h hh := by
    simp only at hh
    by_cases ha : (C.gates g).a.src = s
    · rw [subLit_src_eq ha] at hh; exact hb h hh
    · rw [subLit_src_ne ha] at hh; exact C.bnda g h hh
  bndb g h hh := by
    simp only at hh
    by_cases ha : (C.gates g).b.src = s
    · rw [subLit_src_eq ha] at hh; exact hb h hh
    · rw [subLit_src_ne ha] at hh; exact C.bndb g h hh
  bndo h hh := by
    by_cases ha : C.out.src = s
    · rw [subLit_src_eq ha] at hh; exact hb h hh
    · rw [subLit_src_ne ha] at hh; exact C.bndo h hh

variable {C} {s : Src} {L : Lit} {hL : C.dep s L.src = false}
  {hb : ∀ h, L.src = .gate h → h < C.slots}

@[simp] theorem replace_gates (g : Nat) : (C.replace s L hL hb).gates g =
    { op := (C.gates g).op, a := subLit s L (C.gates g).a, b := subLit s L (C.gates g).b } := rfl

@[simp] theorem replace_out : (C.replace s L hL hb).out = subLit s L C.out := rfl

@[simp] theorem replace_slots : (C.replace s L hL hb).slots = C.slots := rfl

theorem srk_L_a {g : Nat} (h : (C.gates g).a.src = s) :
    (C.replace s L hL hb).srk L.src < (C.replace s L hL hb).srk (.gate g) := by
  have := (C.replace s L hL hb).srk_a g
  simp only [replace_gates, subLit_src_eq h] at this; exact this

theorem srk_L_b {g : Nat} (h : (C.gates g).b.src = s) :
    (C.replace s L hL hb).srk L.src < (C.replace s L hL hb).srk (.gate g) := by
  have := (C.replace s L hL hb).srk_b g
  simp only [replace_gates, subLit_src_eq h] at this; exact this

theorem srk_ne_a {g : Nat} (h : (C.gates g).a.src ≠ s) :
    (C.replace s L hL hb).srk (C.gates g).a.src < (C.replace s L hL hb).srk (.gate g) := by
  have := (C.replace s L hL hb).srk_a g
  simp only [replace_gates, subLit_src_ne h] at this; exact this

theorem srk_ne_b {g : Nat} (h : (C.gates g).b.src ≠ s) :
    (C.replace s L hL hb).srk (C.gates g).b.src < (C.replace s L hL hb).srk (.gate g) := by
  have := (C.replace s L hL hb).srk_b g
  simp only [replace_gates, subLit_src_ne h] at this; exact this

theorem lv_subLit_eq {D : DC} {x y : Nat → Bool} {l : Lit} (hs : C.sv y s = C.lv y L)
    (h : l.src = s) (hLv : D.sv x L.src = C.sv y L.src) :
    D.lv x (subLit s L l) = C.lv y l := by
  rw [subLit_src_eq h]; unfold lv; simp only
  rw [hLv, h, hs]; unfold lv; cases l.neg <;> cases L.neg <;> simp

theorem lv_subLit_ne {D : DC} {x y : Nat → Bool} {l : Lit}
    (h : l.src ≠ s) (hl : D.sv x l.src = C.sv y l.src) :
    D.lv x (subLit s L l) = C.lv y l := by
  rw [subLit_src_ne h]; unfold lv; rw [hl]

/-- Semantics of `replace`: the new circuit at `x` behaves like the old one at `y`, provided `x`
and `y` agree on every variable other than `s` and `s` has the value of `L` at `y`. -/
theorem sv_replace {x y : Nat → Bool} (hvar : ∀ j, Src.var j ≠ s → x j = y j)
    (hs : C.sv y s = C.lv y L) :
    ∀ u, u ≠ s → (C.replace s L hL hb).sv x u = C.sv y u
  | u, hu => by
    match u with
    | .var j => simp only [sv_var]; exact hvar j hu
    | .const c => simp
    | .gate g =>
        rw [sv_gate, sv_gate, replace_gates]
        simp only
        have hLs : L.src ≠ s := C.dep_ne_of_dep_false hL
        have ka : (C.replace s L hL hb).lv x (subLit s L (C.gates g).a) = C.lv y (C.gates g).a := by
          by_cases h : (C.gates g).a.src = s
          · exact lv_subLit_eq hs h (sv_replace hvar hs L.src hLs)
          · exact lv_subLit_ne h (sv_replace hvar hs _ h)
        have kb : (C.replace s L hL hb).lv x (subLit s L (C.gates g).b) = C.lv y (C.gates g).b := by
          by_cases h : (C.gates g).b.src = s
          · exact lv_subLit_eq hs h (sv_replace hvar hs L.src hLs)
          · exact lv_subLit_ne h (sv_replace hvar hs _ h)
        rw [ka, kb]
termination_by u => (C.replace s L hL hb).srk u
decreasing_by
  · exact srk_L_a h
  · exact srk_ne_a h
  · exact srk_L_b h
  · exact srk_ne_b h

/-- The output after replacement. -/
theorem eval_replace {x y : Nat → Bool} (hvar : ∀ j, Src.var j ≠ s → x j = y j)
    (hs : C.sv y s = C.lv y L) : (C.replace s L hL hb).eval x = C.eval y := by
  unfold eval
  rw [replace_out]
  by_cases h : C.out.src = s
  · exact lv_subLit_eq hs h (sv_replace hvar hs L.src (C.dep_ne_of_dep_false hL))
  · exact lv_subLit_ne h (sv_replace hvar hs _ h)

/-- Removing a gate that computes the same function as `L` changes nothing. -/
theorem eval_replace_gate {G : Nat} {hL : C.dep (.gate G) L.src = false}
    {hb : ∀ h, L.src = .gate h → h < C.slots} (hG : ∀ x, C.sv x (.gate G) = C.lv x L) (x) :
    (C.replace (.gate G) L hL hb).eval x = C.eval x :=
  eval_replace (by intros; rfl) (hG x)

/-- `x` with variable `k` set to `b`. -/
def upd (x : Nat → Bool) (k : Nat) (b : Bool) : Nat → Bool := fun j => if j = k then b else x j

/-- Substituting the literal `L` for the variable `x_k`. -/
theorem eval_replace_var {k : Nat} {hL : C.dep (.var k) L.src = false}
    {hb : ∀ h, L.src = .gate h → h < C.slots} (x) :
    (C.replace (.var k) L hL hb).eval x = C.eval (upd x k (C.lv x L)) := by
  apply eval_replace
  · intro j hj; simp only [upd]
    have : j ≠ k := fun h => hj (by rw [h])
    simp [this]
  · simp only [sv_var, upd, ite_true]
    unfold lv
    rw [C.sv_congr_var (k := k) (x := upd x k _) (y := x) (fun j hj => by simp [upd, hj]) _ hL]

/-! ## Dependence and reachability after replacement -/

/-- A path in the new circuit is a path in the old one, possibly through `L`. -/
theorem dep_replace (t : Src) :
    ∀ u, (C.replace s L hL hb).dep t u = true → C.dep t u = true ∨ C.dep t L.src = true
  | u, hu => by
    match u with
    | .var j => rw [dep_var] at hu; left; rw [dep_var]; exact hu
    | .const c => rw [dep_const] at hu; left; rw [dep_const]; exact hu
    | .gate g =>
        rw [dep_gate, replace_gates] at hu
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hu
        rcases hu with (h | h) | h
        · left; rw [dep_gate]; simp [h]
        · by_cases ha : (C.gates g).a.src = s
          · rw [subLit_src_eq ha] at h
            rcases dep_replace t L.src h with h' | h' <;> exact Or.inr h'
          · rw [subLit_src_ne ha] at h
            rcases dep_replace t _ h with h' | h'
            · exact Or.inl (C.dep_a h')
            · exact Or.inr h'
        · by_cases ha : (C.gates g).b.src = s
          · rw [subLit_src_eq ha] at h
            rcases dep_replace t L.src h with h' | h' <;> exact Or.inr h'
          · rw [subLit_src_ne ha] at h
            rcases dep_replace t _ h with h' | h'
            · exact Or.inl (C.dep_b h')
            · exact Or.inr h'
termination_by u => (C.replace s L hL hb).srk u
decreasing_by
  · exact srk_L_a ha
  · exact srk_ne_a ha
  · exact srk_L_b ha
  · exact srk_ne_b ha

/-- Nothing depends on `s` after it is replaced. -/
theorem dep_replace_self : ∀ u, u ≠ s → (C.replace s L hL hb).dep s u = false
  | u, hu => by
    match u with
    | .var j => rw [dep_var]; simpa using hu
    | .const c => rw [dep_const]; simpa using hu
    | .gate g =>
        rw [dep_gate, replace_gates]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        have hLs : L.src ≠ s := C.dep_ne_of_dep_false hL
        refine ⟨⟨hu, ?_⟩, ?_⟩
        · by_cases ha : (C.gates g).a.src = s
          · rw [subLit_src_eq ha]; exact dep_replace_self L.src hLs
          · rw [subLit_src_ne ha]; exact dep_replace_self _ ha
        · by_cases ha : (C.gates g).b.src = s
          · rw [subLit_src_eq ha]; exact dep_replace_self L.src hLs
          · rw [subLit_src_ne ha]; exact dep_replace_self _ ha
termination_by u => (C.replace s L hL hb).srk u
decreasing_by
  · exact srk_L_a ha
  · exact srk_ne_a ha
  · exact srk_L_b ha
  · exact srk_ne_b ha

theorem replace_out_ne (hL : C.dep s L.src = false) : (subLit s L C.out).src ≠ s := by
  by_cases h : C.out.src = s
  · rw [subLit_src_eq h]; exact C.dep_ne_of_dep_false hL
  · rw [subLit_src_ne h]; exact h

/-- Reachable gates stay reachable-before, provided everything `L` reads was reachable. -/
theorem reach_replace (hLr : ∀ h, C.dep (.gate h) L.src = true → C.Reach h) {g : Nat}
    (hg : (C.replace s L hL hb).Reach g) : C.Reach g := by
  unfold Reach at hg
  rw [replace_out] at hg
  by_cases h : C.out.src = s
  · rw [subLit_src_eq h] at hg
    rcases dep_replace _ _ hg with h' | h' <;> exact hLr g h'
  · rw [subLit_src_ne h] at hg
    rcases dep_replace _ _ hg with h' | h'
    · exact h'
    · exact hLr g h'

/-- Removing a reachable gate lowers the size by one. -/
theorem size_replace_gate {G : Nat} {hL : C.dep (.gate G) L.src = false}
    {hb : ∀ h, L.src = .gate h → h < C.slots} (hG : C.Reach G)
    (hLr : ∀ h, C.dep (.gate h) L.src = true → C.Reach h) :
    (C.replace (.gate G) L hL hb).size + 1 ≤ C.size := by
  have := size_add_le (C := C) (D := C.replace (.gate G) L hL hb) [G] (by simp)
    (fun g hg => reach_replace hLr hg) (by simpa using hG) (by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg
      unfold Reach; rw [replace_out]
      rw [dep_replace_self _ (replace_out_ne hL)]; simp)
  simpa using this

/-- A substitution never makes a circuit larger. -/
theorem size_replace_le (hLr : ∀ h, C.dep (.gate h) L.src = true → C.Reach h) :
    (C.replace s L hL hb).size ≤ C.size := by
  have := size_add_le (C := C) (D := C.replace s L hL hb) [] (by simp)
    (fun g hg => reach_replace hLr hg) (by simp) (by simp)
  simpa using this

end DC

end MetaComplexity.Stockmeyer
