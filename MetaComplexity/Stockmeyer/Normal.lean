import MetaComplexity.Stockmeyer.Spec

/-!
# Normalization: gates of a smallest circuit are genuinely binary

A reachable gate that reads a constant, reads one node twice, or ignores an argument computes a
unary function of a single node, so it can be replaced by a constant or a literal and the circuit
gets smaller (`DC.exists_smaller`). Smallest circuits are therefore `Clean`.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC}

/-- Replacing keeps a circuit inside `V` if `L` reads only reachable gates and variables of `V`. -/
theorem over_replace {V : List Nat} {s : Src} {L : Lit} {hL : C.dep s L.src = false}
    {hb : ∀ h, L.src = .gate h → h < C.slots} (hO : C.Over V)
    (hLV : ∀ k, L.src = .var k → k ∈ V) (hLr : ∀ h, C.dep (.gate h) L.src = true → C.Reach h) :
    (C.replace s L hL hb).Over V := by
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [replace_out] at hk
    by_cases h : C.out.src = s
    · rw [subLit_src_eq h] at hk; exact hLV k hk
    · rw [subLit_src_ne h] at hk; exact hO.1 k hk
  · intro g hg
    have hg' := reach_replace hLr hg
    simp only [replace_gates]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · by_cases h : (C.gates g).a.src = s
      · rw [subLit_src_eq h] at hk; exact hLV k hk
      · rw [subLit_src_ne h] at hk; exact (hO.2 g hg').1 k hk
    · by_cases h : (C.gates g).b.src = s
      · rw [subLit_src_eq h] at hk; exact hLV k hk
      · rw [subLit_src_ne h] at hk; exact (hO.2 g hg').2 k hk

/-- A reachable gate computing a unary function of a node it reads can be eliminated. -/
theorem elim_unary {V : List Nat} (hO : C.Over V) {G : Nat} (hG : C.Reach G) (l : Lit)
    (hl : C.dep (.gate G) l.src = false) (hlb : ∀ h, l.src = .gate h → h < C.slots)
    (hlV : ∀ k, l.src = .var k → k ∈ V) (hlr : ∀ h, C.dep (.gate h) l.src = true → C.Reach h)
    (u : Bool → Bool) (hu : ∀ x, C.sv x (.gate G) = u (C.lv x l)) :
    ∃ D : DC, D.size + 1 ≤ C.size ∧ D.Over V ∧ ∀ x, D.eval x = C.eval x := by
  -- the replacing literal: a constant, `l` or `¬l`
  have key : ∀ L : Lit, (L.src = l.src ∨ ∃ c, L.src = .const c) →
      (∀ x, C.sv x (.gate G) = C.lv x L) →
      ∃ D : DC, D.size + 1 ≤ C.size ∧ D.Over V ∧ ∀ x, D.eval x = C.eval x := by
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
    refine ⟨C.replace (.gate G) L hL hb, size_replace_gate hG hLr, over_replace hO ?_ hLr,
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

/-- A gate is *clean*: it reads two distinct non-constant nodes and depends on both arguments. -/
def CleanGate (C : DC) (g : Nat) : Prop :=
  (∀ c, (C.gates g).a.src ≠ .const c) ∧ (∀ c, (C.gates g).b.src ≠ .const c) ∧
  (C.gates g).a.src ≠ (C.gates g).b.src ∧
  (∃ q, (C.gates g).op false q ≠ (C.gates g).op true q) ∧
  (∃ p, (C.gates g).op p false ≠ (C.gates g).op p true)

/-- Every reachable gate is clean. -/
def Clean (C : DC) : Prop := ∀ g, C.Reach g → C.CleanGate g

theorem lit_facts_a {V : List Nat} (hO : C.Over V) {G : Nat} (hG : C.Reach G) :
    (∀ h, (C.gates G).a.src = .gate h → h < C.slots) ∧
    (∀ k, (C.gates G).a.src = .var k → k ∈ V) ∧
    (∀ h, C.dep (.gate h) (C.gates G).a.src = true → C.Reach h) :=
  ⟨C.bnda G, (hO.2 G hG).1, fun _ hh => C.reach_a hG hh⟩

theorem lit_facts_b {V : List Nat} (hO : C.Over V) {G : Nat} (hG : C.Reach G) :
    (∀ h, (C.gates G).b.src = .gate h → h < C.slots) ∧
    (∀ k, (C.gates G).b.src = .var k → k ∈ V) ∧
    (∀ h, C.dep (.gate h) (C.gates G).b.src = true → C.Reach h) :=
  ⟨C.bndb G, (hO.2 G hG).2, fun _ hh => C.reach_b hG hh⟩

/-- A circuit with an unclean reachable gate has a smaller equivalent circuit. -/
theorem exists_smaller {V : List Nat} (hO : C.Over V) (hc : ¬ C.Clean) :
    ∃ D : DC, D.size + 1 ≤ C.size ∧ D.Over V ∧ ∀ x, D.eval x = C.eval x := by
  obtain ⟨G, hG, hc⟩ : ∃ G, C.Reach G ∧ ¬ C.CleanGate G :=
    Classical.byContradiction fun h =>
      hc fun g hg => Classical.byContradiction fun h' => h ⟨g, hg, h'⟩
  have fa := lit_facts_a hO hG
  have fb := lit_facts_b hO hG
  have hc' : (∃ c, (C.gates G).a.src = .const c) ∨ (∃ c, (C.gates G).b.src = .const c) ∨
      (C.gates G).a.src = (C.gates G).b.src ∨
      (∀ q, (C.gates G).op false q = (C.gates G).op true q) ∨
      (∀ p, (C.gates G).op p false = (C.gates G).op p true) := by
    refine Classical.byContradiction fun h => hc ?_
    refine ⟨fun c e => h (Or.inl ⟨c, e⟩), fun c e => h (Or.inr (Or.inl ⟨c, e⟩)),
      fun e => h (Or.inr (Or.inr (Or.inl e))), ?_, ?_⟩
    · exact Classical.byContradiction fun h' =>
        h (Or.inr (Or.inr (Or.inr (Or.inl fun q => Classical.byContradiction fun e => h' ⟨q, e⟩))))
    · exact Classical.byContradiction fun h' =>
        h (Or.inr (Or.inr (Or.inr (Or.inr fun p => Classical.byContradiction fun e => h' ⟨p, e⟩))))
  rcases hc' with ⟨c, hc⟩ | ⟨c, hc⟩ | hc | hc | hc
  · -- reads a constant on the left: unary in the right input
    refine elim_unary hO hG (C.gates G).b (C.dep_b_false G) fb.1 fb.2.1 fb.2.2
      (fun q => (C.gates G).op (xor (C.gates G).a.neg c) q) (fun x => ?_)
    rw [sv_gate]; unfold lv; rw [hc, sv_const]
  · refine elim_unary hO hG (C.gates G).a (C.dep_a_false G) fa.1 fa.2.1 fa.2.2
      (fun p => (C.gates G).op p (xor (C.gates G).b.neg c)) (fun x => ?_)
    rw [sv_gate]; unfold lv; rw [hc, sv_const]
  · -- reads the same node twice
    refine elim_unary hO hG ⟨(C.gates G).a.src, false⟩ (C.dep_a_false G) fa.1 fa.2.1 fa.2.2
      (fun v => (C.gates G).op (xor (C.gates G).a.neg v) (xor (C.gates G).b.neg v))
      (fun x => ?_)
    rw [sv_gate]; unfold lv; rw [hc]; simp
  · -- ignores its left argument
    refine elim_unary hO hG (C.gates G).b (C.dep_b_false G) fb.1 fb.2.1 fb.2.2
      (fun q => (C.gates G).op false q) (fun x => ?_)
    rw [sv_gate]; cases C.lv x (C.gates G).a
    · rfl
    · exact (hc _).symm
  · refine elim_unary hO hG (C.gates G).a (C.dep_a_false G) fa.1 fa.2.1 fa.2.2
      (fun p => (C.gates G).op p false) (fun x => ?_)
    rw [sv_gate]; cases C.lv x (C.gates G).b
    · rfl
    · exact (hc _).symm

end DC

end MetaComplexity.Stockmeyer
