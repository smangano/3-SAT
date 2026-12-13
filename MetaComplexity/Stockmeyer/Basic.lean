/-!
# Circuits as ranked DAGs

Circuits for the gate-elimination proofs. Gates live in slots `0, …, slots - 1`; each gate applies
an arbitrary binary Boolean function to two *literals*: a variable, a gate or a constant, possibly
negated. Acyclicity is witnessed by a rank function rather than by the order of the slots, so a
gate may read a gate in a later slot. This makes substitutions (`DC.replace`) easy: replacing a
node by a literal only changes references and ranks, never the slots.

The size of a circuit is the number of gates the output depends on (`DC.size`); unused slots are
free. A gate is eliminated by redirecting every reference to it.
-/

namespace MetaComplexity.Stockmeyer

/-- A node a gate can read. -/
inductive Src where
  | var (k : Nat)
  | gate (g : Nat)
  | const (b : Bool)
deriving DecidableEq, Repr

/-- A node, possibly negated. -/
structure Lit where
  src : Src
  neg : Bool
deriving DecidableEq, Repr

/-- A fan-in-2 gate over the full binary basis. -/
structure Gate where
  op : Bool → Bool → Bool
  a : Lit
  b : Lit

/-- A circuit as a ranked DAG. -/
structure DC where
  slots : Nat
  gates : Nat → Gate
  rank : Nat → Nat
  out : Lit
  wfa : ∀ g h, (gates g).a.src = .gate h → rank h < rank g
  wfb : ∀ g h, (gates g).b.src = .gate h → rank h < rank g
  bnda : ∀ g h, (gates g).a.src = .gate h → h < slots
  bndb : ∀ g h, (gates g).b.src = .gate h → h < slots
  bndo : ∀ h, out.src = .gate h → h < slots

namespace DC

variable (C : DC)

/-- Rank of a node: gates sit above variables and constants. -/
def srk : Src → Nat
  | .gate h => C.rank h + 1
  | _ => 0

theorem srk_a (g : Nat) : C.srk (C.gates g).a.src < C.srk (.gate g) := by
  unfold srk
  cases h : (C.gates g).a.src with
  | gate h' => have := C.wfa g h' h; simp only; omega
  | _ => simp

theorem srk_b (g : Nat) : C.srk (C.gates g).b.src < C.srk (.gate g) := by
  unfold srk
  cases h : (C.gates g).b.src with
  | gate h' => have := C.wfb g h' h; simp only; omega
  | _ => simp

/-- The value of a node on input `x`. -/
def sv (x : Nat → Bool) (s : Src) : Bool :=
  match s with
  | .var k => x k
  | .const b => b
  | .gate g =>
      (C.gates g).op (xor (C.gates g).a.neg (sv x (C.gates g).a.src))
        (xor (C.gates g).b.neg (sv x (C.gates g).b.src))
termination_by C.srk s
decreasing_by
  · exact C.srk_a g
  · exact C.srk_b g

/-- The value of a literal. -/
def lv (x : Nat → Bool) (l : Lit) : Bool := xor l.neg (C.sv x l.src)

theorem sv_gate (x : Nat → Bool) (g : Nat) :
    C.sv x (.gate g) = (C.gates g).op (C.lv x (C.gates g).a) (C.lv x (C.gates g).b) := by
  rw [sv]; rfl

@[simp] theorem sv_var (x : Nat → Bool) (k : Nat) : C.sv x (.var k) = x k := by rw [sv]
@[simp] theorem sv_const (x : Nat → Bool) (b : Bool) : C.sv x (.const b) = b := by rw [sv]

/-- The function the circuit computes. -/
def eval (x : Nat → Bool) : Bool := C.lv x C.out

/-- `C.dep s u`: node `u` is `s` or reads `s` through some path. -/
def dep (s : Src) : Src → Bool
  | .gate g => decide (Src.gate g = s) || dep s (C.gates g).a.src || dep s (C.gates g).b.src
  | .var k => decide (Src.var k = s)
  | .const b => decide (Src.const b = s)
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a g
  · exact C.srk_b g

theorem dep_gate (s : Src) (g : Nat) :
    C.dep s (.gate g) =
      (decide (Src.gate g = s) || C.dep s (C.gates g).a.src || C.dep s (C.gates g).b.src) := by
  rw [dep]

theorem dep_var (s : Src) (k : Nat) : C.dep s (.var k) = decide (Src.var k = s) := by
  rw [dep]

theorem dep_const (s : Src) (b : Bool) : C.dep s (.const b) = decide (Src.const b = s) := by
  rw [dep]

theorem dep_self (s : Src) : C.dep s s = true := by
  cases s <;> simp [dep_gate, dep_var, dep_const]

theorem dep_a {s : Src} {g : Nat} (h : C.dep s (C.gates g).a.src = true) :
    C.dep s (.gate g) = true := by
  rw [dep_gate]; simp [h]

theorem dep_b {s : Src} {g : Nat} (h : C.dep s (C.gates g).b.src = true) :
    C.dep s (.gate g) = true := by
  rw [dep_gate]; simp [h]

/-- Dependence is transitive. -/
theorem dep_trans {s t : Src} (hst : C.dep s t = true) : ∀ u, C.dep t u = true → C.dep s u = true
  | u, htu => by
    match u with
    | .var k =>
        rw [dep_var] at htu; simp at htu; subst htu; exact hst
    | .const b =>
        rw [dep_const] at htu; simp at htu; subst htu; exact hst
    | .gate g =>
        rw [dep_gate] at htu
        simp only [Bool.or_eq_true, decide_eq_true_eq] at htu
        rcases htu with (h | h) | h
        · subst h; exact hst
        · exact C.dep_a (dep_trans hst _ h)
        · exact C.dep_b (dep_trans hst _ h)
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a g
  · exact C.srk_b g

/-- If `u` does not depend on variable `k`, its value ignores `x k`. -/
theorem sv_congr_var {k : Nat} {x y : Nat → Bool} (hxy : ∀ j, j ≠ k → x j = y j) :
    ∀ u, C.dep (.var k) u = false → C.sv x u = C.sv y u
  | u, hu => by
    match u with
    | .var j =>
        rw [dep_var] at hu; simp at hu
        simp only [sv_var]; exact hxy j (fun h => hu h)
    | .const b => simp
    | .gate g =>
        rw [dep_gate] at hu
        simp only [Bool.or_eq_false_iff] at hu
        rw [sv_gate, sv_gate]; unfold lv
        rw [sv_congr_var hxy _ hu.1.2, sv_congr_var hxy _ hu.2]
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a g
  · exact C.srk_b g

/-- Gate `g` is *reachable*: the output depends on it. -/
def Reach (g : Nat) : Prop := C.dep (.gate g) C.out.src = true

instance (g : Nat) : Decidable (C.Reach g) := inferInstanceAs (Decidable (_ = true))

/-- The reachable gates. -/
def live : List Nat := (List.range C.slots).filter (fun g => C.dep (.gate g) C.out.src)

/-- Circuit size: the number of gates the output depends on. -/
def size : Nat := C.live.length

theorem dep_gate_lt {h : Nat} : ∀ u, C.dep (.gate h) u = true →
    (∀ g, u = .gate g → g < C.slots) → h < C.slots
  | u, hu, hb => by
    match u with
    | .var k => rw [dep_var] at hu; simp at hu
    | .const b => rw [dep_const] at hu; simp at hu
    | .gate g =>
        rw [dep_gate] at hu
        simp only [Bool.or_eq_true, decide_eq_true_eq, Src.gate.injEq] at hu
        rcases hu with (h' | h') | h'
        · subst h'; exact hb _ rfl
        · exact dep_gate_lt _ h' (fun g' hg' => C.bnda g g' hg')
        · exact dep_gate_lt _ h' (fun g' hg' => C.bndb g g' hg')
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a g
  · exact C.srk_b g

theorem reach_lt {g : Nat} (h : C.Reach g) : g < C.slots :=
  C.dep_gate_lt _ h C.bndo

theorem mem_live {g : Nat} : g ∈ C.live ↔ C.Reach g := by
  unfold live Reach
  simp only [List.mem_filter, List.mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨C.reach_lt h, h⟩

theorem live_nodup : C.live.Nodup := (List.nodup_range).filter _

end DC

/-- If every gate reachable in `D` is reachable in `C`, and the gates of `K` (distinct) are
reachable in `C` but not in `D`, then `D` is smaller by at least `K.length`. -/
theorem size_add_le {C D : DC} (K : List Nat) (hK : K.Nodup) (hsub : ∀ g, D.Reach g → C.Reach g)
    (hin : ∀ g ∈ K, C.Reach g) (hout : ∀ g ∈ K, ¬ D.Reach g) :
    D.size + K.length ≤ C.size := by
  have hnd : (D.live ++ K).Nodup := by
    rw [List.nodup_append]
    refine ⟨D.live_nodup, hK, ?_⟩
    intro a ha b hb hab
    subst hab
    exact hout a hb (D.mem_live.1 ha)
  have := hnd.length_le_of_subset (l₂ := C.live) (by
    intro g hg
    rcases List.mem_append.1 hg with h | h
    · exact C.mem_live.2 (hsub g (D.mem_live.1 h))
    · exact C.mem_live.2 (hin g h))
  simpa [DC.size, List.length_append] using this

end MetaComplexity.Stockmeyer
