import MetaComplexity.Stockmeyer.Chain

/-!
# The two ⊕-chains of case (B) never meet

`A` reads `x_I` and `x_J`; `x_I` is read only by `A` and `b 0`, `x_J` only by `A` and `c 0`; the
chains `b` and `c` start there. If they met, flipping `x_I` and `x_J` together would flip exactly
the chain gates below the meeting point and nothing else (`flip_contra`).
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC}

/-- The input of chain gate `r` that comes from the chain (the variable for `r = 0`). -/
def chainIn (k : Nat) (c : Nat → Nat) (r : Nat) : Src :=
  if r = 0 then .var k else .gate (c (r - 1))

theorem two_inputs {g : Nat} (_hcl : (C.gates g).a.src ≠ (C.gates g).b.src) {X Y : Src}
    (hX : (C.gates g).a.src = X ∨ (C.gates g).b.src = X)
    (hY : (C.gates g).a.src = Y ∨ (C.gates g).b.src = Y) (hXY : X ≠ Y) :
    ((C.gates g).a.src = X ∧ (C.gates g).b.src = Y) ∨
    ((C.gates g).a.src = Y ∧ (C.gates g).b.src = X) := by
  rcases hX with h1 | h1 <;> rcases hY with h2 | h2
  · exact absurd (h1.symm.trans h2) hXY
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact absurd (h1.symm.trans h2) hXY

/-- The setting of case (B) with two chains. -/
structure TwoChains (C : DC) (A I J p q : Nat) (b c : Nat → Nat) : Prop where
  clean : C.Clean
  reachA : C.Reach A
  readsI : C.Reads A I
  readsJ : C.Reads A J
  IJ : I ≠ J
  xorA : XorType (C.gates A).op
  bchain : C.IsChain p b
  cchain : C.IsChain q c
  b0I : C.Reads (b 0) I
  c0J : C.Reads (c 0) J
  b0A : b 0 ≠ A
  c0A : c 0 ≠ A
  xorb0 : XorType (C.gates (b 0)).op
  xorc0 : XorType (C.gates (c 0)).op
  onlyI : ∀ g, C.Reach g → C.Reads g I → g = A ∨ g = b 0
  onlyJ : ∀ g, C.Reach g → C.Reads g J → g = A ∨ g = c 0
  outGate : ∃ g0, C.out.src = .gate g0

variable {A I J p q : Nat} {b c : Nat → Nat}

theorem TwoChains.chainIn_reads (h : C.TwoChains A I J p q b c) {r : Nat} (hr : r < p) :
    (C.gates (b r)).a.src = chainIn I b r ∨ (C.gates (b r)).b.src = chainIn I b r := by
  unfold chainIn
  by_cases r0 : r = 0
  · subst r0; have := h.b0I; unfold Reads at this; simpa using this
  · simp only [r0, ite_false]
    have := (h.bchain.next (r - 1) (by omega)).2.2.1
    rwa [show r - 1 + 1 = r by omega] at this

theorem TwoChains.xor_b (h : C.TwoChains A I J p q b c) {r : Nat} (hr : r < p) :
    XorType (C.gates (b r)).op := by
  by_cases r0 : r = 0
  · subst r0; exact h.xorb0
  · have := (h.bchain.next (r - 1) (by omega)).2.2.2.2
    rwa [show r - 1 + 1 = r by omega] at this

/-- The roles of the two chains can be swapped. -/
theorem TwoChains.swap (h : C.TwoChains A I J p q b c) : C.TwoChains A J I q p c b :=
  { clean := h.clean, reachA := h.reachA, readsI := h.readsJ, readsJ := h.readsI,
    IJ := Ne.symm h.IJ, xorA := h.xorA, bchain := h.cchain, cchain := h.bchain, b0I := h.c0J,
    c0J := h.b0I, b0A := h.c0A, c0A := h.b0A, xorb0 := h.xorc0, xorc0 := h.xorb0,
    onlyI := h.onlyJ, onlyJ := h.onlyI, outGate := h.outGate }

theorem TwoChains.xor_c (h : C.TwoChains A I J p q b c) {r : Nat} (hr : r < q) :
    XorType (C.gates (c r)).op := h.swap.xor_b hr

theorem TwoChains.chainIn_reads_c (h : C.TwoChains A I J p q b c) {r : Nat} (hr : r < q) :
    (C.gates (c r)).a.src = chainIn J c r ∨ (C.gates (c r)).b.src = chainIn J c r :=
  h.swap.chainIn_reads hr

/-- `A` reads exactly `x_I` and `x_J`. -/
theorem TwoChains.A_in (h : C.TwoChains A I J p q b c) :
    ((C.gates A).a.src = .var I ∧ (C.gates A).b.src = .var J) ∨
    ((C.gates A).a.src = .var J ∧ (C.gates A).b.src = .var I) :=
  two_inputs (h.clean A h.reachA).2.2.1 h.readsI h.readsJ (by simp [h.IJ])

/-- `A` reads no gate. -/
theorem TwoChains.A_not_reads_gate (h : C.TwoChains A I J p q b c) {g : Nat} :
    ¬ ((C.gates A).a.src = .gate g ∨ (C.gates A).b.src = .gate g) := by
  rcases h.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2]

theorem TwoChains.b_ne_A (h : C.TwoChains A I J p q b c) {l : Nat} (hl : l < p) : b l ≠ A := by
  intro e
  by_cases l0 : l = 0
  · subst l0; exact h.b0A e
  · have := (h.bchain.next (l - 1) (by omega)).2.2.1
    rw [show l - 1 + 1 = l by omega, e] at this
    exact h.A_not_reads_gate this

theorem TwoChains.c_ne_A (h : C.TwoChains A I J p q b c) {r : Nat} (hr : r < q) : c r ≠ A :=
  h.swap.b_ne_A hr

/-- The unique reachable reader of a non-final chain gate is the next one. -/
theorem IsChain.uniq {q : Nat} {c : Nat → Nat} (hc : C.IsChain q c) {r g : Nat} (hr : r + 1 < q)
    (hg : C.Reach g) (hrd : (C.gates g).a.src = .gate (c r) ∨ (C.gates g).b.src = .gate (c r)) :
    g = c (r + 1) :=
  (hc.next r hr).2.2.2.1 g hg hrd

theorem IsChain.not_out {q : Nat} {c : Nat → Nat} (hc : C.IsChain q c) {r : Nat} (hr : r + 1 < q) :
    C.out.src ≠ .gate (c r) := (hc.next r hr).1

/-- Gate `b l` reads node `X` other than its chain input: then `X` is not in the flip set. -/
theorem TwoChains.other_in (h : C.TwoChains A I J p q b c) {l : Nat} (hl : l < p) {X : Src}
    (hX : (C.gates (b l)).a.src = X ∨ (C.gates (b l)).b.src = X) (hne : X ≠ chainIn I b l) :
    (X = .var I → False) ∧ (X = .var J → b l = c 0) ∧
    (∀ l', l' + 1 < p → X = .gate (b l') → False) ∧
    (∀ r', r' + 1 < q → X = .gate (c r') → b l = c (r' + 1)) := by
  have hrl := h.bchain.reach l hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e; subst e
    rcases h.onlyI (b l) hrl hX with e | e
    · exact h.b_ne_A hl e
    · have := h.bchain.inj hl h.bchain.pos e
      subst this; exact hne (by simp [chainIn])
  · intro e; subst e
    rcases h.onlyJ (b l) hrl hX with e | e
    · exact absurd e (h.b_ne_A hl)
    · exact e
  · intro l' hl' e; subst e
    have := h.bchain.uniq hl' hrl hX
    have := h.bchain.inj hl hl' this
    subst this; exact hne (by simp [chainIn])
  · intro r' hr' e; subst e
    exact h.cchain.uniq hr' hrl hX

/-- **The chains never meet.** -/
theorem TwoChains.no_merge (h : C.TwoChains A I J p q b c) {V : List Nat} (hnd : V.Nodup)
    {v : Nat → Bool} {t m : Nat} (hc : C.Computes V v t) (hm : Win v m) (htm : t ≤ m)
    (hmV : m + 3 ≤ t + V.length) (hI : I ∈ V) (hJ : J ∈ V) :
    ∀ r, r < q → ∀ l, l < p → b l ≠ c r := by
  intro r0
  induction r0 using Nat.strongRecOn with
  | _ r0 ih =>
  intro hr0 l0 hl0 hbc
  -- minimality: no merge strictly before `r0`
  have hmin : ∀ r l, r < r0 → l < p → b l ≠ c r := fun r l hr hl => ih r hr (by omega) l hl
  let S : Src → Prop := fun u => u = .var I ∨ u = .var J ∨ (∃ l, l < l0 ∧ u = .gate (b l)) ∨
    (∃ r, r < r0 ∧ u = .gate (c r))
  haveI hdec : DecidablePred S := fun _ => Classical.propDecidable _
  have hbS : ∀ l, l < l0 → S (.gate (b l)) := fun l hl => Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩))
  have hcS : ∀ r, r < r0 → S (.gate (c r)) := fun r hr => Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))
  have hinb : ∀ l, l ≤ l0 → S (chainIn I b l) := by
    intro l hl; unfold chainIn
    by_cases e : l = 0
    · simp [e, S]
    · simp only [e, ite_false]; exact hbS _ (by omega)
  have hinc : ∀ r, r ≤ r0 → S (chainIn J c r) := by
    intro r hr; unfold chainIn
    by_cases e : r = 0
    · simp [e, S]
    · simp only [e, ite_false]; exact hcS _ (by omega)
  -- the other input of an `S`-gate is not in `S`
  have otherb : ∀ l, l < l0 → ∀ X, ((C.gates (b l)).a.src = X ∨ (C.gates (b l)).b.src = X) →
      X ≠ chainIn I b l → ¬ S X := by
    intro l hl X hX hne hS
    obtain ⟨o1, o2, o3, o4⟩ := h.other_in (by omega : l < p) hX hne
    rcases hS with e | e | ⟨l', hl', e⟩ | ⟨r', hr', e⟩
    · exact o1 e
    · have := o2 e
      by_cases z : r0 = 0
      · subst z; rw [← this] at hbc; exact absurd (h.bchain.inj hl0 (show l < p by omega) hbc) (by omega)
      · exact hmin 0 l (by omega) (by omega) this
    · exact o3 l' (by omega) e
    · have := o4 r' (by omega) e
      by_cases z : r' + 1 = r0
      · subst z; rw [← this] at hbc; exact absurd (h.bchain.inj hl0 (show l < p by omega) hbc) (by omega)
      · exact hmin (r' + 1) l (by omega) (by omega) this
  have otherc : ∀ r, r < r0 → ∀ X, ((C.gates (c r)).a.src = X ∨ (C.gates (c r)).b.src = X) →
      X ≠ chainIn J c r → ¬ S X := by
    intro r hr X hX hne hS
    obtain ⟨o1, o2, o3, o4⟩ := h.swap.other_in (by omega : r < q) hX hne
    rcases hS with e | e | ⟨l', hl', e⟩ | ⟨r', hr', e⟩
    · exact hmin r 0 hr h.bchain.pos (o2 e).symm
    · exact o1 e
    · exact hmin r (l' + 1) hr (by omega) (o4 l' (by omega) e).symm
    · exact o3 r' (by omega) e
  -- the merge gate reads two `S` nodes
  have hmerge : chainIn I b l0 ≠ chainIn J c r0 := by
    unfold chainIn
    by_cases e1 : l0 = 0 <;> by_cases e2 : r0 = 0 <;> simp [e1, e2, h.IJ]
    intro e
    exact hmin (r0 - 1) (l0 - 1) (by omega) (by omega) e
  have hmerge_in : ((C.gates (b l0)).a.src = chainIn I b l0 ∧
      (C.gates (b l0)).b.src = chainIn J c r0) ∨ ((C.gates (b l0)).a.src = chainIn J c r0 ∧
      (C.gates (b l0)).b.src = chainIn I b l0) :=
    two_inputs (h.clean _ (h.bchain.reach l0 hl0)).2.2.1 (h.chainIn_reads hl0)
      (by rw [hbc]; exact h.chainIn_reads_c hr0) hmerge
  have hmergeS : S (C.gates (b l0)).a.src ∧ S (C.gates (b l0)).b.src := by
    rcases hmerge_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
      exact ⟨by first | exact hinb _ (Nat.le_refl _) | exact hinc _ (Nat.le_refl _),
        by first | exact hinb _ (Nat.le_refl _) | exact hinc _ (Nat.le_refl _)⟩
  have hAS : S (C.gates A).a.src ∧ S (C.gates A).b.src := by
    rcases h.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> simp [S]
  -- a gate outside `S` reading an `S` node is `A` or the merge gate
  have key : ∀ g, C.Reach g → ¬ S (.gate g) → ∀ X, S X →
      ((C.gates g).a.src = X ∨ (C.gates g).b.src = X) → g = A ∨ g = b l0 := by
    intro g hg hgS X hX hrd
    rcases hX with e | e | ⟨l', hl', e⟩ | ⟨r', hr', e⟩ <;> subst e
    · rcases h.onlyI g hg hrd with e | e
      · exact Or.inl e
      · subst e
        by_cases z : l0 = 0
        · subst z; exact Or.inr rfl
        · exact absurd (hbS 0 (by omega)) hgS
    · rcases h.onlyJ g hg hrd with e | e
      · exact Or.inl e
      · subst e
        by_cases z : r0 = 0
        · subst z; exact Or.inr hbc.symm
        · exact absurd (hcS 0 (by omega)) hgS
    · have := h.bchain.uniq (by omega : l' + 1 < p) hg hrd
      subst this
      by_cases z : l' + 1 = l0
      · subst z; exact Or.inr rfl
      · exact absurd (hbS _ (by omega)) hgS
    · have := h.cchain.uniq (by omega : r' + 1 < q) hg hrd
      subst this
      by_cases z : r' + 1 = r0
      · subst z; exact Or.inr hbc.symm
      · exact absurd (hcS _ (by omega)) hgS
  apply flip_contra hnd hc hm htm hmV (S := S) hI hJ h.IJ
  · intro k; simp [S]
  · intro c' hS; rcases hS with e | e | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
  · intro g hg hS
    rcases hS with e | e | ⟨l, hl, e⟩ | ⟨r, hr, e⟩
    · cases e
    · cases e
    · cases e
      refine ⟨h.xor_b (by omega), ?_⟩
      have hcl := (h.clean _ hg).2.2.1
      rcases h.chainIn_reads (by omega : l < p) with e1 | e1
      · rw [e1]
        exact ⟨fun _ => otherb l hl _ (Or.inr rfl) (fun e => hcl (e1.trans e.symm)),
          fun _ => hinb l (by omega)⟩
      · rw [e1]
        exact ⟨fun hS hS' => otherb l hl _ (Or.inl rfl) (fun e => hcl (e.trans e1.symm)) hS,
          fun hn => absurd (hinb l (by omega)) hn⟩
    · cases e
      refine ⟨h.xor_c (by omega), ?_⟩
      have hcl := (h.clean _ hg).2.2.1
      rcases h.chainIn_reads_c (by omega : r < q) with e1 | e1
      · rw [e1]
        exact ⟨fun _ => otherc r hr _ (Or.inr rfl) (fun e => hcl (e1.trans e.symm)),
          fun _ => hinc r (by omega)⟩
      · rw [e1]
        exact ⟨fun hS hS' => otherc r hr _ (Or.inl rfl) (fun e => hcl (e.trans e1.symm)) hS,
          fun hn => absurd (hinc r (by omega)) hn⟩
  · intro g hg hgS
    by_cases hany : S (C.gates g).a.src ∨ S (C.gates g).b.src
    · have hg' : g = A ∨ g = b l0 := by
        rcases hany with hS | hS
        · exact key g hg hgS _ hS (Or.inl rfl)
        · exact key g hg hgS _ hS (Or.inr rfl)
      rcases hg' with e | e <;> subst e
      · exact ⟨⟨fun _ => hAS.2, fun _ => hAS.1⟩, fun _ => h.xorA⟩
      · exact ⟨⟨fun _ => hmergeS.2, fun _ => hmergeS.1⟩, fun _ => h.xor_b hl0⟩
    · exact ⟨⟨fun hS => absurd (Or.inl hS) hany, fun hS => absurd (Or.inr hS) hany⟩,
        fun hS => absurd (Or.inl hS) hany⟩
  · obtain ⟨g0, hg0⟩ := h.outGate
    rw [hg0]
    intro hS
    rcases hS with e | e | ⟨l, hl, e⟩ | ⟨r, hr, e⟩
    · cases e
    · cases e
    · exact h.bchain.not_out (by omega : l + 1 < p) (hg0.trans e)
    · exact h.cchain.not_out (by omega : r + 1 < q) (hg0.trans e)

end DC

end MetaComplexity.Stockmeyer
