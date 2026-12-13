import MetaComplexity.Stockmeyer.NoMerge

/-!
# Comparing circuits gate by gate

`msum_le`: if `φ` maps the reachable gates of `D` injectively to reachable gates of `C`, and a
weight `f` on `D` is at most the weight `f'` of the image, then the total weight of `D` is at most
that of `C`; strictly if one gate is strictly lighter. Used for `size` (weight 1) and `wires`.
-/

namespace MetaComplexity.Stockmeyer

theorem sum_map_erase {f : Nat → Nat} : ∀ {l : List Nat} {a : Nat}, a ∈ l →
    (l.map f).sum = f a + ((l.erase a).map f).sum
  | b :: l, a, h => by
    by_cases e : b = a
    · subst e; simp
    · have ha : a ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm e
        · exact h
      rw [List.erase_cons_tail (by simpa using e)]
      simp only [List.map_cons, List.sum_cons]
      rw [sum_map_erase ha]; omega

theorem sum_le_of_inj {f g : Nat → Nat} (φ : Nat → Nat) :
    ∀ (l₁ l₂ : List Nat), l₁.Nodup → l₂.Nodup → (∀ a ∈ l₁, φ a ∈ l₂) →
      (∀ a ∈ l₁, ∀ b ∈ l₁, φ a = φ b → a = b) → (∀ a ∈ l₁, f a ≤ g (φ a)) →
      ((l₁.map f).sum ≤ (l₂.map g).sum) ∧
      ((∃ a ∈ l₁, f a < g (φ a)) → (l₁.map f).sum < (l₂.map g).sum)
  | [], l₂, _, _, _, _, _ => ⟨by simp, fun ⟨_, h, _⟩ => by simp at h⟩
  | a :: l₁, l₂, h1, h2, hm, hi, hf => by
    have ha := hm a (by simp)
    have hnd := List.nodup_cons.1 h1
    have ih := sum_le_of_inj φ l₁ (l₂.erase (φ a)) hnd.2 (h2.erase _)
      (fun b hb => (List.mem_erase_of_ne (fun e => hnd.1 (by
        rw [hi b (by simp [hb]) a (by simp) e] at hb; exact hb))).2 (hm b (by simp [hb])))
      (fun b hb c hc e => hi b (by simp [hb]) c (by simp [hc]) e)
      (fun b hb => hf b (by simp [hb]))
    rw [sum_map_erase ha]
    simp only [List.map_cons, List.sum_cons]
    have hfa := hf a (by simp)
    refine ⟨by omega, fun ⟨b, hb, hlt⟩ => ?_⟩
    rcases List.mem_cons.1 hb with e | e
    · subst e; omega
    · have := ih.2 ⟨b, e, hlt⟩; omega

namespace DC

/-- Total weight of the reachable gates. -/
def msum (C : DC) (f : Nat → Nat) : Nat := (C.live.map f).sum

theorem size_eq_msum (C : DC) : C.size = C.msum fun _ => 1 := by
  unfold size msum
  induction C.live with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

theorem msum_le {C D : DC} (φ : Nat → Nat) {f f' : Nat → Nat}
    (hr : ∀ g, D.Reach g → C.Reach (φ g))
    (hinj : ∀ g g', D.Reach g → D.Reach g' → φ g = φ g' → g = g')
    (hf : ∀ g, D.Reach g → f g ≤ f' (φ g)) :
    D.msum f ≤ C.msum f' ∧ ((∃ g, D.Reach g ∧ f g < f' (φ g)) → D.msum f < C.msum f') := by
  have := sum_le_of_inj (f := f) (g := f') φ D.live C.live D.live_nodup C.live_nodup
    (fun a ha => C.mem_live.2 (hr a (D.mem_live.1 ha)))
    (fun a ha b hb e => hinj a b (D.mem_live.1 ha) (D.mem_live.1 hb) e)
    (fun a ha => hf a (D.mem_live.1 ha))
  exact ⟨this.1, fun ⟨g, hg, hlt⟩ => this.2 ⟨g, D.mem_live.2 hg, hlt⟩⟩

/-- Size and wires under a gate-by-gate comparison. -/
theorem size_wires_le {C D : DC} (φ : Nat → Nat)
    (hr : ∀ g, D.Reach g → C.Reach (φ g))
    (hinj : ∀ g g', D.Reach g → D.Reach g' → φ g = φ g' → g = g')
    (hw : ∀ g, D.Reach g → vv (D.gates g) ≤ vv (C.gates (φ g))) :
    D.size ≤ C.size ∧ D.wires ≤ C.wires ∧
      ((∃ g, D.Reach g ∧ vv (D.gates g) < vv (C.gates (φ g))) → D.wires < C.wires) := by
  have h1 := msum_le (f := fun _ => 1) (f' := fun _ => 1) φ hr hinj (fun _ _ => Nat.le_refl _)
  have h2 := msum_le (f := fun g => vv (D.gates g)) (f' := fun g => vv (C.gates g)) φ hr hinj hw
  rw [size_eq_msum, size_eq_msum]
  exact ⟨h1.1, h2.1, h2.2⟩

end DC

end MetaComplexity.Stockmeyer
