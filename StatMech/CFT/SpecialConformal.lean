module

public import StatMech.CFT.Inversion
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Integrating the special conformal Ward identities

For each separated word we only require two real directional derivatives at the identity.
The composition law transports them to every parameter off the finitely many poles. The
weighted pullback is locally constant there by taking two short axis-parallel steps, hence
constant on the whole connected complement. Translation by `I` before and after the map
with parameter `I` gives inversion without any extra exceptional points.
-/

@[expose] public section
noncomputable section
open Filter Topology Complex
namespace StatMech.ThreeState

variable {F : Correlations} {n : ℕ}

/-- The reciprocal of the pullback weight for spins of dimension `2/15`. -/
def specialFactor (x : Fin n → ℂ) (t : ℂ) : ℝ :=
  ∏ i, ((‖1 + t * x i‖ ^ 2)⁻¹ : ℝ) ^ ((-2 : ℝ) / 15)

/-- The spin kernel pulled back by `z ↦ z / (1 + t * z)`, used away from its poles. -/
def specialPullback (F : Correlations) (s : Fin n → Bool) (x : Fin n → ℂ) (t : ℂ) : ℂ :=
  F n s (fun i ↦ x i / (1 + t * x i)) / ↑(specialFactor x t)

/-- The two real infinitesimal identities on separated point kernels. Each derivative
includes the primary weight. Neither mixed derivatives nor joint regularity are required. -/
def SpecialWard (F : Correlations) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    ∀ v ∈ ({1, I} : Set ℂ), HasDerivAt (fun r : ℝ ↦ specialPullback F s x (r • v)) 0 0

private theorem specialDenom_deriv (v z : ℂ) :
    HasDerivAt (fun r : ℝ ↦ 1 + (r • v) * z) (v * z) 0 := by
  simpa only [Complex.real_smul, ofReal_one, one_mul] using
    ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const v).mul_const z).const_add 1)

private theorem specialFactor_deriv (x : Fin n → ℂ) (v : ℂ) :
    HasDerivAt (fun r : ℝ ↦ specialFactor x (r • v)) (4 / 15 * ∑ i, (v * x i).re) 0 := by
  let a (i : Fin n) (r : ℝ) := ((‖1 + (r • v) * x i‖ ^ 2)⁻¹ : ℝ) ^ ((-2 : ℝ) / 15)
  have ha (i : Fin n) : HasDerivAt (a i) (4 / 15 * (v * x i).re) 0 := by
    have hn : HasDerivAt (fun r : ℝ ↦ ‖1 + (r • v) * x i‖ ^ 2) (2 * (v * x i).re) 0 := by
      simpa [real_inner_eq_re_inner ℂ] using (specialDenom_deriv v (x i)).norm_sq
    convert (hn.inv (by simp)).rpow_const (p := -2 / 15) (Or.inl (by simp)) using 1
    simp
    ring
  rw [Finset.mul_sum]
  simpa [a, specialFactor] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ ↦ ha i))

/-- The velocity of the moving sites is `-v z²`. Dividing by `specialFactor` contributes
`-2d Re(v z)` per site to the derivative, with `d = 2/15` for either charge. -/
theorem hasDerivAt_specialPullback (s : Fin n → Bool) (x : Fin n → ℂ)
    (hd : DifferentiableAt ℝ (F n s) x) (v : ℂ) :
    HasDerivAt (fun r : ℝ ↦ specialPullback F s x (r • v))
      (-(fderiv ℝ (F n s) x (fun i ↦ v * x i ^ 2) +
        ↑((4 : ℝ) / 15 * ∑ i, (v * x i).re) * F n s x)) 0 := by
  let y := fun (r : ℝ) (i : Fin n) ↦ x i / (1 + (r • v) * x i)
  have hy : HasDerivAt y (-(fun i ↦ v * x i ^ 2)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    convert (hasDerivAt_const (0 : ℝ) (x i)).fun_div (specialDenom_deriv v (x i))
      (by simp) using 1
    simp
    ring
  have he : x = y 0 := by simp [y]
  have hf := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hy he
  convert hf.fun_div (specialFactor_deriv x v).ofReal_comp (by simp [specialFactor]) using 1
  · rfl
  simp only [Function.comp_apply, ← he, map_neg]
  simp [specialFactor]
  ring

/-- With real differentiability on separated configurations, the two special Ward identities
are exactly the pointwise generator equations. -/
theorem specialWard_iff_fderiv (hd : ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ),
    Function.Injective x → DifferentiableAt ℝ (F n s) x) :
    SpecialWard F ↔ ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
      ∀ v ∈ ({1, I} : Set ℂ), fderiv ℝ (F n s) x (fun i ↦ v * x i ^ 2) +
        ↑((4 : ℝ) / 15 * ∑ i, (v * x i).re) * F n s x = 0 := by
  constructor
  · intro hw n s x hx v hv
    exact neg_eq_zero.mp ((hasDerivAt_specialPullback s x (hd s x hx) v).unique (hw s x hx v hv))
  · intro hw n s x hx v hv
    simpa only [hw s x hx v hv, neg_zero] using hasDerivAt_specialPullback s x (hd s x hx) v

private theorem const_of_axis_derivatives {U : Set ℂ} {f : ℂ → ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : ∀ t ∈ U, ∀ v ∈ ({1, I} : Set ℂ), HasDerivAt (fun r : ℝ ↦ f (t + r • v)) 0 0)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) : f a = f b := by
  refine hc.induction₂ (fun x y ↦ f x = f y) ?_ (fun _ _ _ _ _ _ h k ↦ h.trans k)
    (fun _ _ _ _ h ↦ h.symm) ha hb
  intro t ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho t ht
  have hhalf : 0 < ε / 2 := half_pos hε
  have step (z : ℂ) (hz : dist z t < ε / 2) (v : ℂ) (hv : v ∈ ({1, I} : Set ℂ))
      (r : ℝ) (hr : |r| < ε / 2) : f (z + r • v) = f z := by
    have hline (q : ℝ) (hq : q ∈ Set.Ioo (-(ε / 2)) (ε / 2)) :
        HasDerivAt (fun p : ℝ ↦ f (z + p • v)) 0 q := by
      have hv' : ‖v‖ = 1 := by
        rcases hv with rfl | h
        · exact norm_one
        · rw [Set.mem_singleton_iff.mp h, norm_I]
      have hq' : z + q • v ∈ U := by
        apply hball
        refine lt_of_le_of_lt (dist_triangle _ z _) ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv', mul_one, Real.norm_eq_abs]
        exact (add_lt_add (abs_lt.mpr hq) hz).trans_eq (add_halves ε)
      have h : HasDerivAt (fun p : ℝ ↦ f (z + q • v + p • v)) 0 (q - q) := by
        rw [sub_self]
        exact hd _ hq' v hv
      simpa only [add_assoc, ← add_smul, add_sub_cancel] using h.comp_sub_const q q
    have hzero : (0 : ℝ) ∈ Set.Ioo (-(ε / 2)) (ε / 2) := ⟨neg_lt_zero.mpr hhalf, hhalf⟩
    simpa only [zero_smul, add_zero] using isOpen_Ioo.is_const_of_deriv_eq_zero
      isPreconnected_Ioo (fun q hq ↦ (hline q hq).differentiableAt.differentiableWithinAt)
      (fun q hq ↦ (hline q hq).deriv) (abs_lt.mp hr) hzero
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hhalf)] with w hw
  have hnorm : ‖w - t‖ < ε / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
  have hr := (abs_re_le_norm (w - t)).trans_lt hnorm
  have hi := (abs_im_le_norm (w - t)).trans_lt hnorm
  have he := step t (by simpa using hhalf) 1 (by simp) _ hr
  have hs := step (t + (w - t).re • (1 : ℂ))
    (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_one, mul_one]; exact hr)
    I (by simp) _ hi
  simpa only [Complex.real_smul, mul_one, add_assoc, re_add_im, add_sub_cancel] using
    (hs.trans he).symm

private theorem special_injective {x : Fin n → ℂ} {t : ℂ}
    (hx : Function.Injective x) (ht : ∀ i, 1 + t * x i ≠ 0) :
    Function.Injective (fun i ↦ x i / (1 + t * x i)) := by
  intro i j h
  apply hx
  linear_combination (div_eq_div_iff (ht i) (ht j)).mp h

private theorem specialPullback_add (F : Correlations) (s : Fin n → Bool) (x : Fin n → ℂ)
    {t : ℂ} (ht : ∀ i, 1 + t * x i ≠ 0) (u : ℂ) :
    specialPullback F s x (t + u) =
      specialPullback F s (fun i ↦ x i / (1 + t * x i)) u / ↑(specialFactor x t) := by
  have hden (i) : 1 + (t + u) * x i = (1 + u * (x i / (1 + t * x i))) * (1 + t * x i) := by
    rw [add_mul 1, one_mul, mul_assoc, div_mul_cancel₀ _ (ht i)]
    ring
  have he (i) : x i / (1 + (t + u) * x i) =
      x i / (1 + t * x i) / (1 + u * (x i / (1 + t * x i))) := by
    rw [hden, mul_comm _ (1 + t * x i), div_mul_eq_div_div]
  have hj : specialFactor x (t + u) =
      specialFactor (fun i ↦ x i / (1 + t * x i)) u * specialFactor x t := by
    unfold specialFactor
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hden, norm_mul, mul_pow, mul_inv, Real.mul_rpow (by positivity) (by positivity)]
  simp only [specialPullback, he, hj, Complex.ofReal_mul, div_mul_eq_div_div]

/-- Integrate the two infinitesimal identities, even when the straight parameter segment
crosses a pole of one of the marked points. -/
theorem SpecialWard.covariant (hw : SpecialWard F) (s : Fin n → Bool) (x : Fin n → ℂ)
    (hx : Function.Injective x) (t : ℂ) (ht : ∀ i, 1 + t * x i ≠ 0) :
    F n s (fun i ↦ x i / (1 + t * x i)) = ↑(specialFactor x t) * F n s x := by
  let U : Set ℂ := {u | ∀ i, 1 + u * x i ≠ 0}
  have hfin : Uᶜ.Finite := by
    refine (Set.finite_range fun i ↦ -1 / x i).subset ?_
    intro u hu
    change ¬ ∀ i, 1 + u * x i ≠ 0 at hu
    push Not at hu
    obtain ⟨i, hi⟩ := hu
    have hn : x i ≠ 0 := by intro h; simp [h] at hi
    exact ⟨i, (div_eq_iff hn).mpr (by linear_combination -hi)⟩
  have ho : IsOpen U := isClosed_compl_iff.mp hfin.isClosed
  have hc : IsConnected U := by
    simpa only [compl_compl] using hfin.countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
  have he : specialPullback F s x t = specialPullback F s x 0 := by
    refine const_of_axis_derivatives ho hc.isPreconnected ?_ ht (by simp [U])
    intro u hu v hv
    simp only [specialPullback_add F s x hu]
    simpa only [zero_div] using
      (hw s _ (special_injective hx hu) v hv).div_const (specialFactor x u : ℂ)
  have hp : 0 < specialFactor x t := by
    refine Finset.prod_pos fun i _ ↦ ?_
    exact Real.rpow_pos_of_pos (inv_pos.mpr (pow_pos (norm_pos_iff.mpr (ht i)) _)) _
  have hzero : specialPullback F s x 0 = F n s x := by simp [specialPullback, specialFactor]
  rw [mul_comm]
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr hp.ne')).mp (he.trans hzero)

/-- Translating by `I` on both sides of the parameter-`I` map realizes `z ↦ z⁻¹`. -/
theorem InversionCovariant.of_special (ht : TranslationInvariant F) (hw : SpecialWard F) :
    InversionCovariant F := by
  intro n s x hx hx₀
  let y := fun i ↦ x i + I
  have hy : Function.Injective y := fun _ _ h ↦ hx (add_right_cancel h)
  have hden (i) : 1 + I * y i = I * x i := by simp [y, mul_add, add_comm]
  have hn (i) : 1 + I * y i ≠ 0 := by rw [hden]; exact mul_ne_zero I_ne_zero (hx₀ i)
  have he : (fun i ↦ y i / (1 + I * y i) + I) = fun i ↦ (x i)⁻¹ := by
    funext i
    rw [hden, ← eq_sub_iff_add_eq, div_eq_iff (mul_ne_zero I_ne_zero (hx₀ i))]
    rw [sub_mul, ← mul_assoc I I, I_mul_I, mul_left_comm, inv_mul_cancel₀ (hx₀ i)]
    simp [y, add_comm]
  rw [← he, ht s _ (special_injective hy hn), hw.covariant s y hy I hn, ht s x hx]
  simp only [specialFactor, hden, norm_mul, norm_I, one_mul]

/-- Pointwise special Ward identities and translation invariance suffice for full covariance. -/
theorem MobiusCovariant.of_special (ht : TranslationInvariant F) (hw : SpecialWard F) :
    MobiusCovariant F :=
  MobiusCovariant.of_inversion ht (InversionCovariant.of_special ht hw)

namespace SquareBox
open SpinExhaustion

/-- For a separated square-mesh limit, real differentiability and the two pointwise
generator equations suffice. Translation invariance follows from the mesh limit. -/
theorem mobiusCovariant_of_ward {a : ℕ → ℝ} {ha : ∀ k, 0 < a k} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (ht : MeshLimit ((fun k ↦ volumeLimit (mesh a ha k)) ∘ φ) F)
    (hd : ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ),
      Function.Injective x → DifferentiableAt ℝ (F n s) x)
    (hw : ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
      ∀ v ∈ ({1, I} : Set ℂ), fderiv ℝ (F n s) x (fun i ↦ v * x i ^ 2) +
        ↑((4 : ℝ) / 15 * ∑ i, (v * x i).re) * F n s x = 0) : MobiusCovariant F :=
  have hc : ContinuousSpins F := fun s x hx ↦ (hd s x hx).continuousAt.continuousWithinAt
  MobiusCovariant.of_special (translationInvariant hφ hc ht) ((specialWard_iff_fderiv hd).mpr hw)

end SquareBox

end StatMech.ThreeState
