import MetaComplexity.Stockmeyer.Flip

/-!
# ⊕-chains

`NextX g h`: `g` is not the output, `h` is its only reachable reader, and `h` is ⊕-type.
A chain `c 0, …, c (q-1)` follows `NextX` and stops when there is no next gate.
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC}

/-- `h` reads gate `g`. -/
def ReadsGate (C : DC) (h g : Nat) : Prop :=
  (C.gates h).a.src = .gate g ∨ (C.gates h).b.src = .gate g

/-- `h` is the next gate of an ⊕-chain after `g`. -/
def NextX (C : DC) (g h : Nat) : Prop :=
  C.out.src ≠ .gate g ∧ C.Reach h ∧ C.ReadsGate h g ∧
  (∀ h', C.Reach h' → C.ReadsGate h' g → h' = h) ∧ XorType (C.gates h).op

theorem ReadsGate.rank_lt {g h : Nat} (hr : C.ReadsGate h g) : C.rank g < C.rank h := by
  rcases hr with e | e
  · exact C.wfa h g e
  · exact C.wfb h g e

theorem ReadsGate.dep {g h : Nat} (hr : C.ReadsGate h g) : C.dep (.gate g) (.gate h) = true := by
  rcases hr with e | e
  · exact C.dep_a (by rw [e]; exact C.dep_self _)
  · exact C.dep_b (by rw [e]; exact C.dep_self _)

theorem rank_le_of_dep {g : Nat} : ∀ u, C.dep (.gate g) u = true → C.srk (.gate g) ≤ C.srk u
  | u, hu => by
    match u with
    | .var j => rw [dep_var] at hu; simp at hu
    | .const c => rw [dep_const] at hu; simp at hu
    | .gate h =>
        rw [dep_gate] at hu
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hu
        rcases hu with (e | e) | e
        · rw [e]; exact Nat.le_refl _
        · have := rank_le_of_dep _ e; have := C.srk_a h; omega
        · have := rank_le_of_dep _ e; have := C.srk_b h; omega
termination_by u => C.srk u
decreasing_by
  · exact C.srk_a h
  · exact C.srk_b h

/-- Gates that depend on `g` (including `g`). -/
def desc (C : DC) (g : Nat) : List Nat := C.live.filter fun h => C.dep (.gate g) (.gate h)

theorem desc_lt {g h : Nat} (hg : C.Reach g) (hn : C.NextX g h) :
    (C.desc h).length < (C.desc g).length := by
  have hgh : C.dep (.gate g) (.gate h) = true := hn.2.2.1.dep
  have hnd : (g :: C.desc h).Nodup := by
    refine List.nodup_cons.2 ⟨?_, C.live_nodup.filter _⟩
    intro hm
    simp only [desc, List.mem_filter] at hm
    have h1 := rank_le_of_dep _ hm.2
    have h2 := hn.2.2.1.rank_lt
    simp [srk] at h1; omega
  have := hnd.length_le_of_subset (l₂ := C.desc g) (by
    intro x hx
    simp only [desc, List.mem_filter, List.mem_cons] at hx ⊢
    rcases hx with e | ⟨hx1, hx2⟩
    · subst e; exact ⟨C.mem_live.2 hg, C.dep_self _⟩
    · exact ⟨hx1, C.dep_trans hgh _ hx2⟩)
  simp at this; omega

/-- Every reachable gate starts a maximal ⊕-chain. -/
theorem exists_chain : ∀ g, C.Reach g → ∃ (q : Nat) (c : Nat → Nat), 0 < q ∧ c 0 = g ∧
    (∀ r, r + 1 < q → C.NextX (c r) (c (r + 1))) ∧ ∀ h, ¬ C.NextX (c (q - 1)) h := by
  intro g
  induction g using (measure fun g => (C.desc g).length).wf.induction with
  | h g ih =>
    intro hg
    by_cases hn : ∃ h, C.NextX g h
    · obtain ⟨h, hh⟩ := hn
      obtain ⟨q, c, hq, hc0, hcn, hmax⟩ := ih h (desc_lt hg hh) hh.2.1
      refine ⟨q + 1, fun r => if r = 0 then g else c (r - 1), by omega, by simp, ?_, ?_⟩
      · intro r hr
        by_cases r0 : r = 0
        · subst r0; simpa [hc0] using hh
        · simp only [r0, ite_false, show r + 1 ≠ 0 by omega]
          have := hcn (r - 1) (by omega)
          rwa [show r - 1 + 1 = r + 1 - 1 by omega] at this
      · intro h'
        simp only [show q + 1 - 1 ≠ 0 by omega, ite_false]
        rw [show q + 1 - 1 - 1 = q - 1 by omega]; exact hmax h'
    · exact ⟨1, fun _ => g, by omega, rfl, fun r hr => by omega,
        fun h hh => hn ⟨h, hh⟩⟩

/-- Facts about a chain. -/
structure IsChain (C : DC) (q : Nat) (c : Nat → Nat) : Prop where
  pos : 0 < q
  reach0 : C.Reach (c 0)
  next : ∀ r, r + 1 < q → C.NextX (c r) (c (r + 1))
  stop : ∀ h, ¬ C.NextX (c (q - 1)) h

theorem IsChain.reach {q : Nat} {c : Nat → Nat} (hc : C.IsChain q c) : ∀ r, r < q → C.Reach (c r)
  | 0, _ => hc.reach0
  | r + 1, hr => (hc.next r hr).2.1

theorem IsChain.rank_lt {q : Nat} {c : Nat → Nat} (hc : C.IsChain q c) :
    ∀ r r', r < r' → r' < q → C.rank (c r) < C.rank (c r') := by
  intro r r' hrr' hr'
  induction r' with
  | zero => omega
  | succ r' ih =>
      have h1 := (hc.next r' hr').2.2.1.rank_lt
      by_cases e : r = r'
      · subst e; exact h1
      · have := ih (by omega) (by omega); omega

theorem IsChain.inj {q : Nat} {c : Nat → Nat} (hc : C.IsChain q c) {r r' : Nat} (hr : r < q)
    (hr' : r' < q) (h : c r = c r') : r = r' := by
  rcases Nat.lt_trichotomy r r' with e | e | e
  · have := hc.rank_lt r r' e hr'; rw [h] at this; omega
  · exact e
  · have := hc.rank_lt r' r e hr; rw [h] at this; omega

end DC

end MetaComplexity.Stockmeyer
