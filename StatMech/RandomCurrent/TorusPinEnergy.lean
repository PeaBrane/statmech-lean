module

public import StatMech.RandomCurrent.Torus
public import StatMech.RandomCurrent.PinEnergy

/-! Pinning the complement of a translated cube in a periodic box.
When both endpoint faces are pinned, replacing a wrapping edge by a loop has no cost.
The extra field edges of the larger plus box then contribute a common factor. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Torus
open Box

variable {m N : ℕ} [NeZero N]

private theorem periodic_product (τ : Vertex N → Bit) (b : Bit)
    (hp : ∀ x ∈ boundary N, τ x = b) (i : Fin 3) (x : Vertex N) :
    spin (τ x) * spin (τ (step i x)) = spin (τ x) * spin (τ (nextV i x)) := by
  by_cases hx : (x i).val + 1 < N
  · have hs : nextV i x = step i x := by
      funext j
      by_cases he : j = i
      · subst j
        apply Fin.ext
        rw [step_of_lt hx, nextV, Function.update_self, Fin.val_add_one_of_lt' hx]
      rw [step_of_ne _ he, nextV, Function.update_of_ne he]
    rw [hs]
  have he : (x i).val + 1 = N := by omega
  have hn : (nextV i x i).val = 0 := by
    rw [nextV, Function.update_self, Fin.val_add, Fin.val_one', Nat.add_mod_mod, he, Nat.mod_self]
  rw [step_of_ge (le_of_not_gt hx), hp x (mem_boundary.mpr ⟨i, Or.inr he⟩),
    hp _ (mem_boundary.mpr ⟨i, Or.inl hn⟩)]

/-- On a pinned outer boundary the plus and periodic weights differ by the Boltzmann
factor for all missing neighbor slots. -/
theorem periodic_weight (β : ℝ) (τ : Option (Vertex N) → Bit)
    (hp : ∀ x ∈ boundary N, τ (some x) = τ none) :
    spinWeight (fullGraph N) (fullCoupling N β) τ =
      spinWeight (net N) (coupling N β) (τ ∘ some) * Real.exp (∑ x, field N β x) := by
  rw [spinWeight, Fintype.sum_sum_type, spinWeight, ← Real.exp_add]
  congr 2
  · apply sum_congr rfl
    rintro ⟨i, x⟩ _
    exact congrArg (β * ·) (periodic_product (τ ∘ some) (τ none) hp i x)
  · apply sum_congr rfl
    intro x _
    change field N β x * (spin (τ (some x)) * spin (τ none)) = field N β x
    by_cases hx : x ∈ boundary N
    · rw [hp x hx, spin_mul_self, mul_one]
    rw [field_eq_zero_of_notMem hx, zero_mul]

/-- A cube strictly inside the fundamental domain inherits the plus box weight after
the exterior sites are pinned to the ghost spin of the cube. -/
theorem exists_weight_factor (f : Vertex m → Vertex N) (v : Fin 3 → ℕ)
    (hf : ∀ x i, (f x i).val = v i + (x i).val)
    (hv : ∀ i, 0 < v i ∧ v i + m < N) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Option (Vertex m) → Bit) (τ : Vertex N → Bit),
      (∀ x, τ (f x) = σ (some x)) → (∀ y, y ∉ Set.range f → τ y = σ none) →
      spinWeight (net N) (coupling N β) τ =
        C * spinWeight (fullGraph m) (fullCoupling m β) σ := by
  obtain ⟨C, hC, hw⟩ := Box.exists_weight_factor f v hf β
  refine ⟨C / Real.exp (∑ x, field N β x), div_pos hC (Real.exp_pos _), ?_⟩
  intro σ τ hin hout
  let ρ : Option (Vertex N) → Bit := fun y ↦ Option.casesOn y (σ none) τ
  have hp (y) (hy : y ∈ boundary N) : ρ (some y) = ρ none := by
    apply hout
    rintro ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := mem_boundary.mp hy
    rw [hf] at hi
    have := hv i
    omega
  have h := hw σ ρ rfl hin hout
  rw [periodic_weight β ρ hp] at h
  rw [div_mul_eq_mul_div, eq_div_iff (Real.exp_pos _).ne']
  exact h

end StatMech.RandomCurrent.Torus
