module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Recovering a positive semigroup from one operator

For a strongly continuous multiplicative family of positive operators on the open unit
interval, the operator at radius `exp (-1)` determines the others. At rational times use
the semigroup law and composition of nonnegative powers. The positive time restriction
gives continuity of the power function even at zero in the spectrum.
-/
@[expose] public section
noncomputable section
namespace StatMech

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem continuous_power {A : H →L[ℂ] H} (ha : A.IsPositive) :
    ContinuousOn (fun u : ℝ ↦ cfc (fun t : ℝ ↦ t ^ u) A) (Set.Ioi 0) := by
  have h := ContinuousMap.continuousOn_mkD_restrict_of_uncurry (s := Set.Ioi (0 : ℝ))
    (fun u t : ℝ ↦ t ^ u) (0 : C(spectrum ℝ A, ℝ))
    (continuous_snd.continuousOn.rpow continuous_fst.continuousOn fun _ h ↦ .inr h.1)
  refine ((cfcHom_continuous ha.isSelfAdjoint).comp_continuousOn h).congr ?_
  intro u hu
  have hf : ContinuousOn (fun t : ℝ ↦ t ^ u) (spectrum ℝ A) :=
    (continuous_id.rpow_const fun _ ↦ .inr (le_of_lt hu)).continuousOn
  dsimp only [Function.comp_apply]
  rw [cfc_apply _ _ ha.isSelfAdjoint hf, ContinuousMap.mkD_of_continuous hf.domRestrict]

variable (D : ℝ → H →L[ℂ] H)
  (hp : ∀ r, 0 < r → r < 1 → (D r).IsPositive)
  (hm : ∀ r s, 0 < r → r < 1 → 0 < s → s < 1 → D (r * s) = (D r).comp (D s))

omit [CompleteSpace H] in
include hm in
private theorem semigroup_nat (r : ℝ) (hr : 0 < r) (hr' : r < 1) (n : ℕ) (hn : 0 < n) :
    D (r ^ n) = D r ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ, pow_succ, hm _ _ (pow_pos hr _)
      (pow_lt_one₀ hr.le hr' (Nat.ne_of_gt hn)) hr hr', ih]
    rfl

include hp hm in
private theorem semigroup_div (m n : ℕ) (hm' : 0 < m) (hn : 0 < n) :
    D (Real.exp (-(m / n : ℝ))) =
      cfc (fun t : ℝ ↦ t ^ (m / n : ℝ)) (D (Real.exp (-1))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp₁ : 0 ≤ D (Real.exp (-1)) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (hp _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos)))
  let s := Real.exp (-(1 / (n : ℝ)))
  have hs : 0 < s := Real.exp_pos _
  have hs' : s < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr hn'))
  have hp' := ContinuousLinearMap.nonneg_iff_isPositive.mpr (hp _ hs hs')
  have h (k : ℕ) : Real.exp (-(k / n : ℝ)) = s ^ k := by
    unfold s
    rw [← Real.exp_nat_mul, mul_neg, ← mul_div_assoc, mul_one]
  have he : Real.exp (-1) = s ^ n := by simpa [div_self hn'.ne'] using h n
  rw [← CFC.rpow_eq_cfc_real hp₁, h m, he, semigroup_nat D hm s hs hs' m hm',
    semigroup_nat D hm s hs hs' n hn, ← CFC.rpow_natCast _ n hp',
    CFC.rpow_rpow_of_exponent_nonneg _ _ _ hn'.le (by positivity) hp',
    mul_div_cancel₀ _ hn'.ne', CFC.rpow_natCast _ _ hp']

include hp hm in
/-- The real continuous functional calculus for the dilation at `exp (-1)` gives all
interior dilations. Strong continuity at radius one is not needed. -/
theorem semigroup_cfc (hc : ∀ x, ContinuousOn (fun r ↦ D r x) (Set.Ioo (0 : ℝ) 1))
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    D r = cfc (fun t : ℝ ↦ t ^ (-Real.log r)) (D (Real.exp (-1))) := by
  apply ContinuousLinearMap.ext
  intro x
  have h : Set.EqOn (fun u ↦ D (Real.exp (-u)) x)
      (fun u ↦ cfc (fun t : ℝ ↦ t ^ u) (D (Real.exp (-1))) x)
      (Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioi 0) := by
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    have hnum := Rat.num_pos.mpr (Rat.cast_pos.mp (show (0 : ℝ) < q from hq))
    have hq' : (q : ℝ) = q.num.natAbs / (q.den : ℝ) := by
      rw [Rat.cast_def, ← Int.cast_natCast q.num.natAbs, Int.natAbs_of_nonneg hnum.le]
    dsimp only
    rw [hq', semigroup_div D hp hm _ _ (Int.natAbs_pos.mpr hnum.ne') q.den_pos]
  have hd : ContinuousOn (fun u ↦ D (Real.exp (-u)) x) (Set.Ioi (0 : ℝ)) :=
    (hc x).comp (Real.continuous_exp.comp continuous_neg).continuousOn
      fun _ h ↦ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)⟩
  have hs := continuous_power (hp _ (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos)))
  have he := h.of_subset_closure hd (hs.clm_apply (continuousOn_const (c := x)))
    Set.inter_subset_right (fun t ht ↦ isOpen_Ioi.closure_inter ⟨Rat.denseRange_cast t, ht⟩)
  simpa only [neg_neg, Real.exp_log hr] using
    he (show -Real.log r ∈ Set.Ioi (0 : ℝ) from neg_pos.mpr (Real.log_neg hr hr'))

end StatMech
