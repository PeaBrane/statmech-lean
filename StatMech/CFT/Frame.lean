module

public import StatMech.CFT.Fusion

/-! A test for right independence after changing frames and clearing a pole.
The test uses the full right column on one approaching sector of a chart.
Independence of a projection of that column is unnecessary. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace StatMech

/-- Transport independence along a parametrization tending to the center of a
germ. The common scalar need only be nonzero on the approach, and may vanish
or diverge at the center. -/
theorem independentAt_of_transport {X Y V : Type*} [TopologicalSpace Y]
    [AddCommGroup V] [Module ℂ V] {d : ℕ}
    {l : Filter X} {φ : X → Y} {y : Y} (ht : Tendsto φ l (𝓝 y))
    {B : Fin d → Y → ℂ} {R : X → V} (T : V ≃ₗ[ℂ] (Fin d → ℂ))
    (hi : ∀ f : V →ₗ[ℂ] ℂ, (∀ᶠ x in l, f (R x) = 0) → f = 0)
    (he : ∀ᶠ x in l, ∃ a : ℂ, a ≠ 0 ∧ ∀ i, B i (φ x) = a * T (R x) i) :
    IndependentAt B y := by
  intro c hc j
  let f : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ ∑ i, c i * v i
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro a v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring }
  have hz : f.comp T.toLinearMap = 0 := by
    apply hi
    filter_upwards [ht.eventually hc, he] with x hx h
    obtain ⟨a, ha, heq⟩ := h
    apply (mul_eq_zero.mp (show a * (∑ i, c i * T (R x) i) = 0 from ?_)).resolve_left ha
    rw [← hx, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [heq, mul_left_comm]
  have h := DFunLike.congr_fun hz (T.symm (Pi.single j 1))
  simpa [f, Pi.single_apply] using h

namespace ThreeState
variable {n d : ℕ} {p : Fin (n + 1) × Fin (n + 1)} {y : Fin (n + 1) → ℂ}
  {D : (Fin (n + 1) → ℂ) → ℂ}

/-- One sector of an atlas approaching the collision, with a constant change of
basis and a common clearing power of the conjugate root. -/
structure RightFrame (A : ChiralAtlas D) (p : Fin (n + 1) × Fin (n + 1))
    (y : Fin (n + 1) → ℂ) (B : Fin d → (Fin (n + 1) → ℂ) → ℂ) where
  i : A.Index
  sector : Filter ((Fin (n + 1) → ℂ) × ℂ)
  nonempty : sector.NeBot
  approaches : sector ≤ 𝓝 (y, 0)
  regular : ∀ᶠ w in sector, w.1 ∈ A.domain i ∧ w.2 ^ 15 = w.1 p.1 - w.1 p.2 ∧ w.2 ≠ 0
  minimal : ∀ f : (Fin (A.dim i) → ℂ) →ₗ[ℂ] ℂ,
    (∀ᶠ w in sector, f (A.right i w.1) = 0) → f = 0
  T : (Fin (A.dim i) → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)
  power : ℤ
  cleared : ∀ᶠ w in sector, ∀ j, B j (star (lifted p w)) =
    (star w.2) ^ power * T (A.right i w.1) j

theorem RightFrame.independent {A : ChiralAtlas D} {B : Fin d → (Fin (n + 1) → ℂ) → ℂ}
    (C : RightFrame A p y B) (hy : y p.1 = y p.2) : IndependentAt B (star y) := by
  refine independentAt_of_transport ((lifted_tendsto hy).star.mono_left C.approaches)
    (R := fun w ↦ A.right C.i w.1) C.T C.minimal ?_
  filter_upwards [C.regular, C.cleared] with w hw hc
  exact ⟨_, zpow_ne_zero _ (by simpa using hw.2.2), hc⟩

/-- Supply the spin projection directly from an atlas sector and the physical
coefficient identities. Independence is tested before clearing the pole. -/
theorem RightFrame.projection {F G : Correlations} {g : ℂ} {s : Fin (n + 1) → Bool}
    {A : ChiralAtlas (fun z ↦ F (n + 1) s z - G (n + 1) s z)}
    {B : Fin d → (Fin (n + 1) → ℂ) → ℂ} {L : (Fin (n + 1) → ℂ) → Column d}
    (C : RightFrame A p y B) (hy : y p.1 = y p.2) (W : WardData p)
    (hl : ∀ i, AnalyticAt ℂ (fun z ↦ L z i) y)
    (hb : ∀ i, AnalyticAt ℂ (B i) (star y))
    (hs : ∀ᶠ z in 𝓝 y, HasSum (fun k ↦ level W g F s z k - level W g G s z k)
      (∑ i, L z i * B i (star z))) :
    SpinProjection F G g s p y L :=
  ⟨W, B, hl, hb, C.independent hy, hs⟩

end ThreeState
end StatMech
