module

public import StatMech.Analysis.SemigroupPower
public import StatMech.Analysis.ProjectionLimit

/-!
# Closed energy windows via continuous functions

The operator parameter is the exponential of minus energy. Test the complement
of a closed energy window by continuous functions supported strictly below the
corresponding threshold. This treats atoms at the threshold without a gap.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : H →L[ℂ] H)

/-- Energies at most `b` for the one-step transfer operator `T`. -/
def energySpace (b : ℝ) : Submodule ℂ H where
  carrier := {x | ∀ d > b, ∀ f : ℝ → ℝ, Continuous f → (∀ t ≥ Real.exp (-d), f t = 0) →
    cfc f T x = 0}
  add_mem' := by
    intro x y hx hy d hd f hf h
    rw [map_add, hx d hd f hf h, hy d hd f hf h, add_zero]
  zero_mem' := fun _ _ _ _ _ ↦ map_zero _
  smul_mem' := by
    intro a x hx d hd f hf h
    rw [map_smul, hx d hd f hf h, smul_zero]

theorem mem_energySpace {b : ℝ} {x : H} :
    x ∈ energySpace T b ↔ ∀ d > b, ∀ f : ℝ → ℝ, Continuous f →
      (∀ t ≥ Real.exp (-d), f t = 0) → cfc f T x = 0 := Iff.rfl

theorem energySpace_closed (b : ℝ) : IsClosed (energySpace T b : Set H) := by
  have h : (energySpace T b : Set H) =
      ⋂ (d : ℝ) (_ : d > b) (f : ℝ → ℝ) (_ : Continuous f)
        (_ : ∀ t ≥ Real.exp (-d), f t = 0), {x | cfc f T x = 0} := by
    ext
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, mem_energySpace]
  rw [h]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun f ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (cfc f T).continuous continuous_const

instance (b : ℝ) : (energySpace T b).HasOrthogonalProjection := by
  have : CompleteSpace (energySpace T b) := (energySpace_closed T b).completeSpace_coe
  infer_instance

theorem energySpace_mono : Monotone (energySpace T) :=
  fun _ _ hab _ hx d hd ↦ hx d (hab.trans_lt hd)

theorem energySpace_right (a : ℝ) (x : H) :
    Tendsto (fun b ↦ (energySpace T b).starProjection x) (𝓝[>] a)
      (𝓝 ((energySpace T a).starProjection x)) := by
  apply tendsto_projection_right _ (energySpace_mono T)
  intro y hy d hd
  obtain ⟨b, hab, hbd⟩ := exists_between hd
  exact hy b hab d hbd

end StatMech
