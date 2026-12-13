import MetaComplexity.Stockmeyer.Paths

/-!
# The side inputs of the `C`-chain avoid `x_i` and `x_j`

`eL r` is the input of chain gate `c r` that is not on the chain (`e_{r+1}` in Wegener). No gate
below a side input reads `x_I` or `x_J`, except `A` itself (`PreCollapse.avoid`). For `x_J` this is
because the chain gates have fan-out one; for `x_I` it needs the second chain and the choice of side
(no path from the end of the `B`-chain to the end of the `C`-chain).
-/

namespace MetaComplexity.Stockmeyer

namespace DC

variable {C : DC}

/-- The input of `G` other than `X`. -/
def otherLit (G : Gate) (X : Src) : Lit := if G.a.src = X then G.b else G.a

theorem otherLit_RN {g : Nat} (X : Src) : C.RN g (otherLit (C.gates g) X).src := by
  unfold otherLit RN; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem otherLit_ne {g : Nat} {X : Src} (hcl : (C.gates g).a.src ≠ (C.gates g).b.src)
    (hX : C.RN g X) : (otherLit (C.gates g) X).src ≠ X := by
  unfold otherLit; split
  · next h => exact fun e => hcl (h.trans e.symm)
  · next h => rcases hX with e | e
              · exact absurd e h
              · exact fun e' => hcl (e'.trans e.symm)

/-- The two inputs of `g` are `X` and `otherLit`. -/
theorem otherLit_cases {g : Nat} {X : Src} (hX : C.RN g X) :
    ((C.gates g).a.src = X ∧ (C.gates g).b = otherLit (C.gates g) X) ∨
    ((C.gates g).b.src = X ∧ (C.gates g).a = otherLit (C.gates g) X) := by
  unfold otherLit; split
  · next h => exact Or.inl ⟨h, rfl⟩
  · next h => rcases hX with e | e
              · exact absurd e h
              · exact Or.inr ⟨e, rfl⟩

/-- Side input of chain gate `c r`. -/
def eL (C : DC) (J : Nat) (c : Nat → Nat) (r : Nat) : Lit := otherLit (C.gates (c r)) (chainIn J c r)

/-- A single `C`-chain starting at `x_J`, next to the top gate `A`. -/
structure CChain (C : DC) (A I J q : Nat) (c : Nat → Nat) : Prop where
  clean : C.Clean
  IJ : I ≠ J
  reachA : C.Reach A
  A_in : ((C.gates A).a.src = .var I ∧ (C.gates A).b.src = .var J) ∨
    ((C.gates A).a.src = .var J ∧ (C.gates A).b.src = .var I)
  xorA : XorType (C.gates A).op
  cchain : C.IsChain q c
  c0J : C.Reads (c 0) J
  c0A : c 0 ≠ A
  xorc0 : XorType (C.gates (c 0)).op
  onlyJ : ∀ g, C.Reach g → C.Reads g J → g = A ∨ g = c 0

variable {A I J q : Nat} {c : Nat → Nat}

theorem TwoChains.toC {p : Nat} {b : Nat → Nat} (h : C.TwoChains A I J p q b c) :
    C.CChain A I J q c :=
  { clean := h.clean, IJ := h.IJ, reachA := h.reachA, A_in := h.A_in, xorA := h.xorA,
    cchain := h.cchain, c0J := h.c0J, c0A := h.c0A, xorc0 := h.xorc0, onlyJ := h.onlyJ }

theorem CChain.chainIn_RN (h : C.CChain A I J q c) {r : Nat} (hr : r < q) :
    C.RN (c r) (chainIn J c r) := by
  unfold chainIn
  by_cases r0 : r = 0
  · subst r0; have := h.c0J; unfold Reads at this; unfold RN; simpa using this
  · simp only [r0, ite_false]
    have := (h.cchain.next (r - 1) (by omega)).2.2.1
    rwa [show r - 1 + 1 = r by omega] at this

theorem CChain.xor_c (h : C.CChain A I J q c) {r : Nat} (hr : r < q) :
    XorType (C.gates (c r)).op := by
  by_cases r0 : r = 0
  · subst r0; exact h.xorc0
  · have := (h.cchain.next (r - 1) (by omega)).2.2.2.2
    rwa [show r - 1 + 1 = r by omega] at this

theorem CChain.A_not_RN_gate (h : C.CChain A I J q c) {g : Nat} : ¬ C.RN A (.gate g) := by
  unfold RN; rcases h.A_in with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2]

theorem CChain.c_ne_A (h : C.CChain A I J q c) {r : Nat} (hr : r < q) : c r ≠ A := by
  intro e
  by_cases r0 : r = 0
  · subst r0; exact h.c0A e
  · have := (h.cchain.next (r - 1) (by omega)).2.2.1
    rw [show r - 1 + 1 = r by omega, e] at this
    exact h.A_not_RN_gate this

theorem CChain.eL_RN (_h : C.CChain A I J q c) (r : Nat) : C.RN (c r) (C.eL J c r).src :=
  otherLit_RN _

theorem CChain.eL_ne (h : C.CChain A I J q c) {r : Nat} (hr : r < q) :
    (C.eL J c r).src ≠ chainIn J c r :=
  otherLit_ne (h.clean _ (h.cchain.reach r hr)).2.2.1 (h.chainIn_RN hr)

theorem CChain.eL_RC (h : C.CChain A I J q c) {r : Nat} (hr : r < q) : C.RC (C.eL J c r).src :=
  RC.of_RN (h.cchain.reach r hr) (h.eL_RN r)

theorem IsChain.rank_le {q : Nat} {c : Nat → Nat} (hc : C.IsChain q c) {r r' : Nat} (h : r ≤ r')
    (hr' : r' < q) : C.rank (c r) ≤ C.rank (c r') := by
  by_cases e : r = r'
  · subst e; exact Nat.le_refl _
  · exact Nat.le_of_lt (hc.rank_lt r r' (by omega) hr')

/-- No chain gate lies below a side input. -/
theorem CChain.cone_c (h : C.CChain A I J q c) {r r' : Nat} (hr : r < q) (hr' : r' < q)
    (hd : C.dep (.gate (c r')) (C.eL J c r).src = true) : False := by
  obtain ⟨r'', h1, h2, h3, h4⟩ := h.cchain.walk (h.eL_RC hr) (q - 1 - r') r' (by omega) hd
  have hlt := (h.eL_RN r).srk_lt
  have hle := dep_srk_le _ h3
  simp only [srk] at hle hlt
  have hrr : r'' < r := by
    refine Classical.byContradiction fun hn => ?_
    have := h.cchain.rank_le (show r ≤ r'' by omega) h2
    omega
  rcases h4 with e | e
  · have := h.cchain.uniq (show r'' + 1 < q by omega) (h.cchain.reach r hr)
      (by have := h.eL_RN r; rw [e] at this; exact this)
    have := h.cchain.inj hr (by omega) this
    subst this
    apply h.eL_ne hr
    rw [e]; simp [chainIn]
  · omega

/-- Everything needed for the collapse of the `C`-chain. -/
structure PreCollapse (C : DC) (A I J q : Nat) (c : Nat → Nat) : Prop extends C.CChain A I J q c where
  noI : ∀ r, r < q → (C.eL J c r).src ≠ .var I
  avoid : ∀ r, r < q → ∀ g, C.dep (.gate g) (C.eL J c r).src = true →
    C.Reads g I ∨ C.Reads g J → g = A

/-- With one chain (`x_I` read only by `A`). -/
theorem CChain.pre_one (h : C.CChain A I J q c)
    (onlyI : ∀ g, C.Reach g → C.Reads g I → g = A) : C.PreCollapse A I J q c := by
  refine { h with noI := ?_, avoid := ?_ }
  · intro r hr e
    have := onlyI (c r) (h.cchain.reach r hr) (by have := h.eL_RN r; rw [e] at this; exact this)
    exact h.c_ne_A hr this
  · intro r hr g hg hIJ
    have hgr := h.eL_RC hr g hg
    rcases hIJ with hI | hJ
    · exact onlyI g hgr hI
    · rcases h.onlyJ g hgr hJ with e | e
      · exact e
      · subst e; exact (h.cone_c hr h.cchain.pos hg).elim

/-- With two chains, if the `B`-chain does not lead into the end of the `C`-chain. -/
theorem TwoChains.pre_two {p : Nat} {b : Nat → Nat} (h : C.TwoChains A I J p q b c)
    (hnm : ∀ r, r < q → ∀ l, l < p → b l ≠ c r)
    (hside : C.dep (.gate (b (p - 1))) (.gate (c (q - 1))) = false) :
    C.PreCollapse A I J q c := by
  have hC := h.toC
  refine { hC with noI := ?_, avoid := ?_ }
  · intro r hr e
    rcases h.onlyI (c r) (h.cchain.reach r hr) (by have := hC.eL_RN r; rw [e] at this; exact this)
      with e' | e'
    · exact hC.c_ne_A hr e'
    · exact hnm r hr 0 h.bchain.pos e'.symm
  · intro r hr g hg hIJ
    have hgr := hC.eL_RC hr g hg
    rcases hIJ with hI | hJ
    · rcases h.onlyI g hgr hI with e | e
      · exact e
      · subst e
        exfalso
        obtain ⟨l, -, hl, hd, hu⟩ := h.bchain.walk (hC.eL_RC hr) (p - 1) 0 (by have := h.bchain.pos; omega) hg
        have hend : C.dep (.gate (b (p - 1))) (C.eL J c r).src = true := by
          rcases hu with e | e
          · by_cases hl1 : l + 1 < p
            · have := h.bchain.uniq hl1 (h.cchain.reach r hr)
                (by have := hC.eL_RN r; rw [e] at this; exact this)
              exact (hnm r hr (l + 1) hl1 this.symm).elim
            · rw [show p - 1 = l by omega]; exact hd
          · rw [show p - 1 = l by omega]; exact hd
        have := C.dep_trans hend _ (hC.eL_RN r).dep
        have := C.dep_trans this _ (h.cchain.dep_le (q - 1) (by omega) (by omega))
        rw [hside] at this; exact Bool.noConfusion this
    · rcases h.onlyJ g hgr hJ with e | e
      · exact e
      · subst e; exact (hC.cone_c hr h.cchain.pos hg).elim

end DC

end MetaComplexity.Stockmeyer
