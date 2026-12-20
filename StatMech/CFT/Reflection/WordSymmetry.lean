module

public import StatMech.CFT.Reflection.WordMaps
import StatMech.CFT.ThermalPair.Reflection
import Mathlib.Tactic.Ring

/-!
# Symmetry of disk dilations on arbitrary spin words

In the reflected finite chart the transformation is global rescaling. A common small
translation of the first word avoids the point sent to infinity by circle reflection.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.ThreeState.OS
open ThermalPair

variable {n m : ℕ}

/-- Perturbing all sites by the same offset preserves distinctness, including for the
empty word. -/
theorem diskSites_nonzero_dense : Dense {x : DiskSites n | ∀ i, x.val i ≠ 0} := by
  classical
  intro x
  let shift (u : ℂ) : DiskSites n :=
    if h : ∀ i, ‖x.val i + u‖ < 1 then
      ⟨fun i ↦ x.val i + u, fun _ _ he ↦ x.property.1 (add_right_cancel he), h⟩
    else x
  have hs : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ∀ i, ‖x.val i + u‖ < 1 ∧ x.val i + u ≠ 0 :=
    eventually_all.mpr fun i ↦ PairSpace.perturb _ (x.property.2 i)
  have ht : Tendsto shift (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    have hu : Tendsto (fun u ↦ x.val i + u) (𝓝[≠] (0 : ℂ)) (𝓝 (x.val i)) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℂ))).mono_left nhdsWithin_le_nhds).const_add (x.val i)
    refine hu.congr' ?_
    filter_upwards [hs] with u h
    simp only [shift, dite_eq_left (fun i ↦ (h i).1)]
  apply mem_closure_of_tendsto ht
  filter_upwards [hs] with u h
  simp only [shift, dite_eq_left (fun i ↦ (h i).1)]
  exact fun i ↦ (h i).2

/-- The reflected sites lie strictly outside the disk of the second word. -/
theorem reflected_append_injective (x : DiskSites n) (y : DiskSites m)
    (hx : ∀ i, x.val i ≠ 0) :
    Function.Injective (Fin.append (fun i ↦ reflect (x.val (Fin.rev i))) y.val) := by
  refine Fin.append_injective_iff.mpr ⟨?_, y.property.1, ?_⟩
  · exact inv_injective.comp
      ((conj : ℂ →+* ℂ).injective.comp (x.property.1.comp Fin.rev_injective))
  intro i j he
  have h : 1 < ‖reflect (x.val (Fin.rev i))‖ := by
    rw [reflect, norm_inv, Complex.norm_conj]
    exact (one_lt_inv₀ (norm_pos_iff.mpr (hx _))).mpr (x.property.2 _)
  rw [he] at h
  exact (y.property.2 j).not_ge h.le

private theorem dilation_factors {r : ℝ} (hr : 0 < r) (n m : ℕ) :
    (r ^ ((2 : ℝ) / 15)) ^ n * (r ^ ((-4 : ℝ) / 15)) ^ n =
      (r ^ ((2 : ℝ) / 15)) ^ m * (r ^ ((-2 : ℝ) / 15)) ^ (n + m) := by
  simp only [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr, Nat.cast_add]
  congr 1
  ring

variable (A : SquareBox.ArmInput) (G : GramSpace (gram A.F))

private theorem finite_radVec_symmetric (s : Fin n → Bool) (t : Fin m → Bool)
    (x : DiskSites n) (y : DiskSites m) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hx : ∀ i, x.val i ≠ 0) :
    ⟪radVec A G s x r, diskVec A G t y⟫_ℂ = ⟪diskVec A G s x, radVec A G t y r⟫_ℂ := by
  let M : Mobius := ⟨r, 0, 0, 1, by simp [hr.ne']⟩
  let X := dilSites x r hr hr'
  let z := Fin.append (fun i ↦ reflect (X.val (Fin.rev i))) y.val
  have hX (i) : X.val i ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (hx i)
  have hm : M.apply ∘ z =
      Fin.append (fun i ↦ reflect (x.val (Fin.rev i))) (dilSites y r hr hr').val := by
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [Function.comp_apply, z, Fin.append_left, M, Mobius.apply, Mobius.denom,
        zero_mul, zero_add, add_zero, div_one, X, dilSites, reflect, map_mul, Complex.conj_ofReal,
        mul_inv, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
    | right j =>
      simp [z, M, Mobius.apply, Mobius.denom, dilSites]
  have hj (w : ℂ) : M.jac w = r := by
    simp [Mobius.jac, Mobius.denom, M, hr.le]
  have hd (i) : M.denom (z i) ≠ 0 := by simp [Mobius.denom, M]
  rw [radVec_eq _ _ _ _ hr hr', radVec_eq _ _ _ _ hr hr', inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, diskVec_inner A G s t X y hX, diskVec_inner A G s t x _ hx,
    ← hm, A.covariant _ z (reflected_append_injective X y hX) M hd]
  simp only [hj, z, X, dilSites, norm_mul, Complex.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Complex.ofReal_mul]
  have he := congrArg Complex.ofReal (dilation_factors hr n m)
  simp only [Complex.ofReal_mul] at he
  rw [← mul_assoc, ← mul_assoc, he]
  ring

/-- A dilation passes through the reflected pairing for words of any two lengths. -/
theorem radVec_symmetric {n m : ℕ} (s : Fin n → Bool) (t : Fin m → Bool)
    (x : DiskSites n) (y : DiskSites m) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ⟪radVec A G s x r, diskVec A G t y⟫_ℂ = ⟪diskVec A G s x, radVec A G t y r⟫_ℂ := by
  have hc : Continuous (fun x : DiskSites n ↦ dilSites x r hr hr') := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_apply i (A := fun _ : Fin n ↦ ℂ)).comp
      continuous_subtype_val).const_mul (r : ℂ)
  have hv : Continuous (fun x ↦ radVec A G s x r) := by
    simp only [radVec_eq A G _ _ hr hr']
    exact continuous_const.smul ((continuous_diskVec A G s).comp hc)
  have he : Set.EqOn (fun u ↦ ⟪radVec A G s u r, diskVec A G t y⟫_ℂ)
      (fun u ↦ ⟪diskVec A G s u, radVec A G t y r⟫_ℂ) {u | ∀ i, u.val i ≠ 0} :=
    fun u hu ↦ finite_radVec_symmetric A G s t u y r hr hr' hu
  exact he.closure (hv.inner continuous_const) ((continuous_diskVec A G s).inner continuous_const)
    (diskSites_nonzero_dense x)

end StatMech.ThreeState.OS
