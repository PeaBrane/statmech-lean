module

public import StatMech.CFT.ContourPair
public import StatMech.CFT.RadialCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum

/-!
# Scalar primaries from radial contractions

Section 6 of the Potts paper. For a scalar, the radial derivative at one gives
twice the zero mode. Covariance at a single interior radius rules out every
positive mode whose index exceeds the radial energy.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.Virasoro.ContourCore

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : ℂ}
  (D : ContourCore K H C) (S : RadialGap.Spectrum H)

/-- A radial eigenstate with the scalar zero-mode identity is highest weight below
energy one. The covariance law only tests dilations staying in the contour domain. -/
theorem scalar_primary (hb : ∀ r, ‖S.D r‖ ≤ 1)
    (cov : ∀ (n : ℤ), 0 < n → ∀ v w : K, S.D (1/2) (D.embed v) = D.embed w →
      D.embed (D.mode n w) = (↑((1/2 : ℝ) ^ n) : ℂ) • S.D (1/2) (D.embed (D.mode n v)))
    {v : K} {a : ℝ} (ha : a < 1)
    (he : ∀ r : ℝ, 0 < r → r < 1 → S.D r (D.embed v) = (↑(r ^ a : ℝ) : ℂ) • D.embed v)
    (h0 : Tendsto (fun r : ℝ ↦ (r - 1)⁻¹ • (S.D r (D.embed v) - D.embed v))
      (𝓝[<] 1) (𝓝 ((2 : ℝ) • D.embed (D.mode 0 v)))) :
    D.toVirasoro.HighestWeight (↑(a / 2 : ℝ) : ℂ) v := by
  constructor
  · have hp : HasDerivAt (fun r : ℝ ↦ r ^ a) a 1 := by
      simpa using Real.hasDerivAt_rpow_const (p := a) (x := 1) (Or.inl one_ne_zero)
    have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp (hp.smul_const (D.embed v))).1
    have hzero : (2 : ℝ) • D.embed (D.mode 0 v) = a • D.embed v := by
      refine tendsto_nhds_unique_of_eventuallyEq h0 hd ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one),
        self_mem_nhdsWithin] with r hr hr'
      rw [slope_def_module, he r hr hr', Complex.coe_smul, Real.one_rpow, one_smul]
    change D.mode 0 v = _
    apply D.embed.injective
    rw [map_smul, Complex.coe_smul]
    apply smul_right_injective H (two_ne_zero : (2 : ℝ) ≠ 0)
    dsimp only
    rw [hzero, smul_smul, mul_comm, div_mul_cancel₀ _ two_ne_zero]
  · intro n hn
    change D.mode n v = 0
    have hpos : 0 < (1 / 2 : ℝ) := by norm_num
    have hlt : (1 / 2 : ℝ) < 1 := by norm_num
    have hc := cov n hn v ((↑((1 / 2 : ℝ) ^ a) : ℂ) • v)
      (by rw [map_smul, he _ hpos hlt])
    rw [map_smul, map_smul] at hc
    have hn' : a < (n : ℝ) := ha.trans_le (by exact_mod_cast (show 1 ≤ n by omega))
    have hstrict := Real.rpow_lt_rpow_of_exponent_gt hpos hlt hn'
    rw [Real.rpow_intCast] at hstrict
    have heq := congrArg norm hc
    rw [norm_smul, norm_smul, Complex.norm_of_nonneg (Real.rpow_pos_of_pos hpos a).le,
      Complex.norm_of_nonneg (zpow_pos hpos n).le] at heq
    have hb' := (S.D (1/2)).le_of_opNorm_le (hb _) (D.embed (D.mode n v))
    rw [one_mul] at hb'
    by_contra hne
    have hnv : 0 < ‖D.embed (D.mode n v)‖ := by rwa [D.embed.norm_map, norm_pos_iff]
    exact hstrict.not_ge (le_of_mul_le_mul_right
      (heq.trans_le (mul_le_mul_of_nonneg_left hb' (zpow_pos hpos n).le)) hnv)

end StatMech.Virasoro.ContourCore
