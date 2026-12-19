module

public import StatMech.CFT.ThermalPair.Reflection
public import StatMech.Analysis.GramContraction
public import StatMech.CFT.Reflection.Scale
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Dilation contractions on the completed pair sector

The neutral-pair estimate bounds each orbit near radius zero. The Gram identity then
gives contractions on the dense pair span and its completion. Continuity recovers
the scaling rule also for pairs meeting the origin.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.ThreeState.ThermalPair.PairSpace

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {W : ℂ → ℂ → H}
  (A : SquareBox.ArmInput) (R : PairSpace A.F W K) (hu : NeutralPairUpper A.F)

include R hu in
theorem exists_contraction (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧
      ∀ p : OS.Insertion, T (W p.val.1 p.val.2) = OS.scaled W r p := by
  refine gram_contraction (fun p : OS.Insertion ↦ W p.val.1 p.val.2) (OS.scaled W) ?_
    (OS.scaled_sq A W (fun _ _ _ _ hx hy ↦ R.gram hx hy))
    (OS.scaled_bounded A W (fun _ _ _ _ hx hy ↦ R.gram hx hy) hu) r hr hr'
  apply R.dense_interior.mono
  apply Submodule.span_mono
  rintro _ ⟨x, y, h, rfl⟩
  exact ⟨⟨(x, y), h⟩, rfl⟩

/-- Radial dilation on the centered sector, set to zero outside the open unit interval. -/
def dilation (r : ℝ) : H →L[ℂ] H :=
  if h : 0 < r ∧ r < 1 then (R.exists_contraction A hu r h.1 h.2).choose else 0

theorem dilation_norm (r : ℝ) : ‖R.dilation A hu r‖ ≤ 1 := by
  unfold dilation
  split
  · rename_i h
    exact (R.exists_contraction A hu r h.1 h.2).choose_spec.1
  · simp

theorem dilation_interior {x y : ℂ} (h : Interior x y) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    R.dilation A hu r (W x y) = (↑(r ^ ((4 : ℝ) / 15)) : ℂ) • W (r * x) (r * y) := by
  rw [dilation, dite_eq_left ⟨hr, hr'⟩]
  exact (R.exists_contraction A hu r hr hr').choose_spec.2 ⟨(x, y), h⟩

theorem dilation_pair (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    R.dilation A hu r (W x y) = (↑(r ^ ((4 : ℝ) / 15)) : ℂ) • W (r * x) (r * y) := by
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Interior (x + t) (y + t) := by
    filter_upwards [perturb x hx, perturb y hy] with t ht hu
    exact ⟨ht.1, hu.1, (add_left_inj t).ne.mpr hxy, ht.2, hu.2⟩
  have h0 := (tendsto_id (x := 𝓝 (0 : ℂ))).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have add (z : ℂ) : Tendsto (fun t ↦ z + t) (𝓝[≠] (0 : ℂ)) (𝓝 z) := by
    simpa using h0.const_add z
  have hw := (R.continuity (x,y) ⟨hx, hy, hxy⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(add x).prodMk_nhds (add y),
      hp.mono fun _ h ↦ ⟨h.left, h.right, h.ne⟩⟩)
  have lt (z : ℂ) (hz : ‖z‖ < 1) : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left hz hr).trans (by simpa using hr')
  have ne := (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hr.ne')).ne hxy
  have hw' := (R.continuity (r * x, r * y) ⟨lt x hx, lt y hy, ne⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨((add x).const_mul (r : ℂ)).prodMk_nhds
      ((add y).const_mul (r : ℂ)), hp.mono fun _ h ↦ by
        have hs := h.scaled hr hr'
        exact ⟨hs.left, hs.right, hs.ne⟩⟩)
  exact tendsto_nhds_unique_of_eventuallyEq
    (((R.dilation A hu r).continuous.tendsto _).comp hw) (hw'.const_smul _)
    (hp.mono fun _ h ↦ R.dilation_interior A hu h r hr hr')

theorem dilation_mul (r s : ℝ) (hr : 0 < r) (hr' : r < 1) (hs : 0 < s) (hs' : s < 1) :
    R.dilation A hu (r * s) = (R.dilation A hu r).comp (R.dilation A hu s) := by
  apply ContinuousLinearMap.ext_on R.dense_interior
  rintro _ ⟨x, y, h, rfl⟩
  rw [ContinuousLinearMap.comp_apply, R.dilation_interior A hu h s hs hs', map_smul,
    R.dilation_interior A hu (h.scaled hs hs') r hr hr',
    R.dilation_interior A hu h _ (mul_pos hr hs)
      ((mul_le_of_le_one_right hr.le hs'.le).trans_lt hr'), smul_smul, Real.mul_rpow hr.le hs.le,
    Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, mul_assoc, mul_comm]

theorem dilation_selfAdjoint (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    IsSelfAdjoint (R.dilation A hu r) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  apply ContinuousLinearMap.ext_on R.dense_interior
  rintro _ ⟨x, y, h, rfl⟩
  have he : innerSL ℂ ((R.dilation A hu r).adjoint (W x y)) =
      innerSL ℂ (R.dilation A hu r (W x y)) := by
    apply ContinuousLinearMap.ext_on R.dense_interior
    rintro _ ⟨u, v, h', rfl⟩
    rw [innerSL_apply_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      R.dilation_interior A hu h r hr hr', R.dilation_interior A hu h' r hr hr']
    exact (OS.scaled_symmetric A W (fun _ _ _ _ hx hy ↦ R.gram hx hy)
      r hr hr' ⟨(x, y), h⟩ ⟨(u, v), h'⟩).symm
  exact ext_inner_right ℂ fun w ↦ DFunLike.congr_fun he w

/-- The contraction at each radius factors as the adjoint times the contraction
at the square root radius. -/
theorem dilation_positive (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    (R.dilation A hu r).IsPositive := by
  have hs := Real.sqrt_pos.mpr hr
  have hs' : Real.sqrt r < 1 := by simpa using Real.sqrt_lt_sqrt hr.le hr'
  have hp := ContinuousLinearMap.isPositive_adjoint_comp_self (R.dilation A hu (Real.sqrt r))
  rwa [ContinuousLinearMap.isSelfAdjoint_iff'.mp (R.dilation_selfAdjoint A hu _ hs hs'),
    ← R.dilation_mul A hu _ _ hs hs' hs hs', Real.mul_self_sqrt hr.le] at hp

end StatMech.ThreeState.ThermalPair.PairSpace
