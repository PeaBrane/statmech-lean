module

public import StatMech.RandomCurrent.PinBox
public import StatMech.RandomCurrent.TorusPinEnergy

/-! The periodic two-point function across the boundary of a subcube is bounded by
the plus magnetization in that cube. Pinning all exterior spins to the second site
allows it to play the role of the ghost, with neither sign prescribed. -/
@[expose] public section
noncomputable section
namespace StatMech.RandomCurrent.Torus
open Box

variable {m N : ℕ} [NeZero N] {β : ℝ}

/-- Every additive character on the cube and an exterior site has a plus comparison.
The exterior site represents the ghost when restricting to the cube. -/
theorem corr_le_plus_of_exterior (hβ : 0 ≤ β) (f : Vertex m → Vertex N) (v : Fin 3 → ℕ)
    (hf : ∀ x i, (f x i).val = v i + (x i).val)
    (hv : ∀ i, 0 < v i ∧ v i + m < N) (y : Vertex N) (hy : y ∉ Set.range f)
    (a : (Option (Vertex m) → Bit) → Bit) (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) :
    corr (net N) (coupling N β) (fun τ ↦ a (τ ∘ (fun z ↦ z.elim y f))) ≤
      corr (fullGraph m) (fullCoupling m β) a := by
  let g : Option (Vertex m) → Vertex N := fun z ↦ z.elim y f
  have hinj : Function.Injective g := by
    rintro (_ | x) (_ | z) h
    · rfl
    · exact False.elim (hy ⟨z, h.symm⟩)
    · exact False.elim (hy ⟨x, h⟩)
    · exact congrArg some (translation_injective f v hf h)
  obtain ⟨C, hC, hw⟩ := exists_weight_factor f v hf hv β
  refine corr_le_of_pin_embedding _ _ _ _ (fun _ ↦ hβ) hinj none hC ?_ a ha
  intro τ hτ
  refine hw _ _ (fun x ↦ rfl) fun z hz ↦ ?_
  by_cases h : z = y
  · subst z
    rfl
  apply hτ
  apply mem_outside.mpr
  rintro ⟨_ | x, hx⟩
  · exact h hx.symm
  · exact hz ⟨x, hx⟩

theorem two_le_magnetization (hβ : 0 ≤ β) (f : Vertex m → Vertex N) (v : Fin 3 → ℕ)
    (hf : ∀ x i, (f x i).val = v i + (x i).val)
    (hv : ∀ i, 0 < v i ∧ v i + m < N)
    (x : Vertex m) (y : Vertex N) (hy : y ∉ Set.range f) :
    two β (f x) y ≤ magnetization β x :=
  corr_le_plus_of_exterior hβ f v hf hv y hy (pair (some x) none) fun σ τ ↦
    add_add_add_comm (σ (some x)) (τ (some x)) (σ none) (τ none)

end StatMech.RandomCurrent.Torus
