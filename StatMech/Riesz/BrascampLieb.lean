module

public import StatMech.Riesz.Moments
public import StatMech.Riesz.Network
public import StatMech.Riesz.EdgeConvexity
public import OAI.Analysis.KLS.Convexity.PrekopaReal
public import OAI.Analysis.KLS.Spectral.BrascampLiebMoments

@[expose] public section

/-!
# The Brascamp–Lieb step

Fix a unit flow `θ` from `0` to `i` and `δ > 0`, and put
`Q = ∑_e (θ_e² ρ_e^{2-a} / (β a (1 - a)) + δ)`, with `ρ_e` the shorter-arc length. By the flow
identity, `β H + t Y_i + t² Q / 2 = ∑_e F_e(t, Δ_e)` with `F_e` the perturbed edge energy, which is
jointly convex for `|t| < ε`. Prékopa's theorem then makes `t ↦ log E exp(-t Y_i - t² Q / 2)`
concave near `0`, and the Prékopa route to Brascamp–Lieb (OpenAI's
`variance_le_integral_of_concave_blLogMoment`) gives `Var Y_i ≤ E Q`. With the arc moments,
`E Q ≤ 3 (∑_e θ_e² d_e^{2-a}) / (β a (1 - a)) + O(δ)`.
-/

namespace Peapods.NegativeRiesz

noncomputable section

open MeasureTheory Set
open OAI.LeanBlast.KLS

/-! ### Prékopa for the Brascamp–Lieb moment -/

section Density

variable {n : ℕ} {ρ : Space n → ℝ}

theorem integrable_density (hρ : IsLogConcaveDensity ρ) : Integrable ρ := by
  refine ⟨hρ.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hρ.nonnegative)).2 ?_⟩
  have h := hρ.probability.measure_univ
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h]
  exact ENNReal.one_lt_top

theorem integral_densityMeasure (hρ : IsLogConcaveDensity ρ) (g : Space n → ℝ) :
    ∫ x, g x ∂densityMeasure ρ = ∫ x, ρ x * g x := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  ext x
  rw [ENNReal.toReal_ofReal (hρ.nonnegative x), smul_eq_mul]

/-- The Prékopa–Leindler hypothesis for `1_C exp(-W)` with `W` jointly convex on `S × C`. -/
theorem joint_le_of_convexOn {S : Set ℝ} (hS : Convex ℝ S) {C : Set (Space n)} (hC : Convex ℝ C)
    {W : ℝ × Space n → ℝ} (hW : ConvexOn ℝ (S ×ˢ C) W) {f : ℝ → Space n → ℝ}
    (hf : ∀ u ∈ S, ∀ x, f u x = C.indicator (fun x ↦ Real.exp (-W (u, x))) x) :
    ∀ u ∈ S, ∀ v ∈ S, ∀ x y, ∀ t : ℝ, 0 < t → t < 1 →
      f u x ^ t * f v y ^ (1 - t) ≤ f (t • u + (1 - t) • v) (t • x + (1 - t) • y) := by
  intro u hu v hv x y t ht0 ht1
  have ht1' : 0 < 1 - t := sub_pos.2 ht1
  have huv : t • u + (1 - t) • v ∈ S := hS hu hv ht0.le ht1'.le (by ring)
  rw [hf u hu, hf v hv, hf _ huv]
  have hnn : 0 ≤ C.indicator (fun x ↦ Real.exp (-W (t • u + (1 - t) • v, x)))
      (t • x + (1 - t) • y) := indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  by_cases hx : x ∈ C
  swap
  · rw [indicator_of_notMem hx, Real.zero_rpow ht0.ne', zero_mul]
    exact hnn
  by_cases hy : y ∈ C
  swap
  · rw [indicator_of_notMem hy, Real.zero_rpow ht1'.ne', mul_zero]
    exact hnn
  have hxy : t • x + (1 - t) • y ∈ C := hC hx hy ht0.le ht1'.le (by ring)
  rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hxy, ← Real.exp_mul,
    ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  have hc := hW.2 (x := (u, x)) ⟨hu, hx⟩ (y := (v, y)) ⟨hv, hy⟩ ht0.le ht1'.le (by ring)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc ⊢
  linarith

/-- Prékopa: the log Brascamp–Lieb moment is concave when its exponent is jointly convex. -/
theorem concaveOn_blLogMoment (hρ : IsLogConcaveDensity ρ) {C : Set (Space n)}
    (hC : Convex ℝ C) {h q : Space n → ℝ} (hh : Measurable h) (hq : Measurable q) {B : ℝ}
    (hhB : ∀ x, |h x| ≤ B) (hqB : ∀ x, |q x| ≤ B) {ε : ℝ} (hε1 : ε ≤ 1)
    {W : ℝ × Space n → ℝ} (hW : ConvexOn ℝ (Ioo (-ε) ε ×ˢ C) W)
    (hf : ∀ u ∈ Ioo (-ε) ε, ∀ x,
      ρ x * blWeight u (h x) (q x) = C.indicator (fun x ↦ Real.exp (-W (u, x))) x) :
    ConcaveOn ℝ (Ioo (-ε) ε) (blLogMoment (densityMeasure ρ) h q) := by
  have := hρ.probability
  set f : ℝ → Space n → ℝ := fun u x ↦ ρ x * blWeight u (h x) (q x) with hfdef
  have hB : 0 ≤ B := (abs_nonneg _).trans (hhB 0)
  have hwm : ∀ u, Measurable fun x ↦ blWeight u (h x) (q x) := fun u ↦
    continuous_blWeight.measurable.comp (measurable_const.prodMk (hh.prodMk hq))
  have hint : ∀ u ∈ Ioo (-ε) ε, Integrable (f u) := by
    intro u hu
    have hu1 : |u| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine (integrable_density hρ).mul_bdd (hwm u).aestronglyMeasurable
      (c := Real.exp (2 * B)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, blWeight, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h1 : |u * h x| ≤ B := by
      rw [abs_mul]
      calc |u| * |h x| ≤ 1 * B := mul_le_mul hu1 (hhB x) (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    have hu2 : u ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg u) hu1
    have h2 : |u ^ 2 / 2 * q x| ≤ B := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 2 / 2)]
      calc u ^ 2 / 2 * |q x| ≤ 1 * B :=
            mul_le_mul (by linarith) (hqB x) (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    have := neg_abs_le (u * h x)
    have := neg_abs_le (u ^ 2 / 2 * q x)
    linarith
  have hpos : ∀ u ∈ Ioo (-ε) ε, 0 < ∫ x, f u x := by
    intro u hu
    have := blMoment_pos (densityMeasure ρ) hh hq hhB hqB
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ (t := u)
    rwa [blMoment, integral_densityMeasure hρ] at this
  have hjoint := joint_le_of_convexOn (convex_Ioo _ _) hC hW hf
  have hc := concaveOn_log_integral (convex_Ioo _ _) f
    (fun u _ x ↦ mul_nonneg (hρ.nonnegative x) (Real.exp_pos _).le)
    (fun u _ ↦ (hρ.measurable.mul (hwm u))) hint hpos hjoint
  refine hc.congr fun u _ ↦ ?_
  simp only [blLogMoment, blMoment, integral_densityMeasure hρ, f]

end Density

/-! ### The weight and the perturbed energy -/

variable {N : ℕ} {a β : ℝ}

/-- The Brascamp–Lieb weight `Q = ∑_e (θ_e² ρ_e^{2-a} / (β a (1 - a)) + δ)`. -/
def blQ (a β : ℝ) (N : ℕ) (θ : ℕ → ℕ → ℝ) (δ : ℝ) (y : Config N) : ℝ :=
  ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j,
    (θ k j ^ 2 / (β * a * (1 - a)) * arc N k j y ^ (2 - a) + δ)

/-- The perturbed energy `F_e(t, s)` of the edge `k < j`, as in `convexOn_edge`. -/
def edgeF (a β : ℝ) (N : ℕ) (θ : ℕ → ℕ → ℝ) (δ : ℝ) (k j : ℕ) (p : ℝ × ℝ) : ℝ :=
  β * kernel a N p.2 + θ k j * p.1 * p.2 +
    p.1 ^ 2 / 2 * (θ k j ^ 2 / (β * a * (1 - a)) *
      (arcSign N k j * p.2 + arcShift N k j) ^ (2 - a) + δ)

theorem continuous_blQ (ha2 : a ≤ 2) (θ : ℕ → ℕ → ℝ) (δ : ℝ) :
    Continuous (blQ a β N θ δ) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun k _ ↦
    (continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp
      (continuous_arc k _))).add continuous_const

/-- The flow identity splits the perturbed Palm energy over edges. -/
theorem sum_edgeF {i : ℕ} {θ : ℕ → ℕ → ℝ}
    (hflow : ∀ x : ℕ → ℝ,
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, θ k j * (x j - x k) = x i - x 0)
    (δ t : ℝ) (y : Config N) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j,
        edgeF a β N θ δ k j (t, pos N y j - pos N y k) =
      β * energy a N y + t * pos N y i + t ^ 2 / 2 * blQ a β N θ δ y := by
  have hfl : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, θ k j * (pos N y j - pos N y k) =
      pos N y i := by
    rw [hflow fun j ↦ pos N y j, pos_zero, sub_zero]
  unfold energy blQ edgeF arc
  rw [← hfl, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Composing a convex function of `(t, s)` with `(t, y) ↦ (t, Y_j - Y_k)`. -/
theorem convexOn_comp_sep (hN : 1 ≤ N) {ε : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ConvexOn ℝ (Ioo (-ε) ε ×ˢ Ioo 0 (N : ℝ)) F) {k j : ℕ} (hkj : k < j) (hj : j < N) :
    ConvexOn ℝ (Ioo (-ε) ε ×ˢ chamber N)
      fun p : ℝ × Config N ↦ F (p.1, pos N p.2 j - pos N p.2 k) := by
  refine ⟨(convex_Ioo _ _).prod convex_chamber, fun p hp q hq s t hs ht hst ↦ ?_⟩
  have hp' : (p.1, pos N p.2 j - pos N p.2 k) ∈ Ioo (-ε) ε ×ˢ Ioo 0 (N : ℝ) :=
    ⟨hp.1, sep_mem hN hp.2 hkj hj⟩
  have hq' : (q.1, pos N q.2 j - pos N q.2 k) ∈ Ioo (-ε) ε ×ˢ Ioo 0 (N : ℝ) :=
    ⟨hq.1, sep_mem hN hq.2 hkj hj⟩
  have h := hF.2 hp' hq' hs ht hst
  convert h using 2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul, pos_combo _ _ hst]
  congr 1
  ring

/-- A uniform `ε` for the smallness condition of `convexOn_edge`. -/
theorem exists_eps {a c L Θ δ : ℝ} (ha2 : a ≤ 2) (hc : 0 < c) (hL : 0 < L) (hΘ : 0 ≤ Θ)
    (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ θ : ℝ, |θ| ≤ Θ →
      2 * |θ| * ε * (θ ^ 2 / c * (2 - a) * L ^ (1 - a)) +
        ε ^ 2 * (θ ^ 2 / c * (2 - a) * L ^ (1 - a)) ^ 2 ≤ δ * c * L ^ (a - 2) := by
  set K := Θ ^ 2 / c * (2 - a) * L ^ (1 - a) with hK
  set M := δ * c * L ^ (a - 2) with hM
  have h2a : 0 ≤ 2 - a := by linarith
  have hK0 : 0 ≤ K := by positivity
  have hM0 : 0 < M := by positivity
  set D := 2 * Θ * K + K ^ 2 + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min 1 (M / D), lt_min one_pos (div_pos hM0 hD0), min_le_left _ _, fun θ hθ ↦ ?_⟩
  set ε := min 1 (M / D) with hε
  have hε0 : 0 < ε := lt_min one_pos (div_pos hM0 hD0)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεD : ε * D ≤ M := (le_div_iff₀ hD0).1 (min_le_right _ _)
  set Kθ := θ ^ 2 / c * (2 - a) * L ^ (1 - a) with hKθ
  have hθ2 : θ ^ 2 ≤ Θ ^ 2 := by
    rw [← sq_abs θ]
    exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
  have hKθ0 : 0 ≤ Kθ := by positivity
  have hKθK : Kθ ≤ K := by
    rw [hKθ, hK]
    gcongr
  have h1 : 2 * |θ| * ε * Kθ ≤ 2 * Θ * ε * K := by gcongr
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  have h2 : ε ^ 2 * Kθ ^ 2 ≤ ε * K ^ 2 :=
    calc ε ^ 2 * Kθ ^ 2 ≤ ε * Kθ ^ 2 := mul_le_mul_of_nonneg_right hεε (sq_nonneg _)
      _ ≤ ε * K ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hKθ0 hKθK 2) hε0.le
  have h3 : ε * D = 2 * Θ * ε * K + ε * K ^ 2 + ε := by rw [hD]; ring
  linarith

theorem abs_le_sum_abs (θ : ℕ → ℕ → ℝ) {k j : ℕ} (hkj : k < j) (hj : j < N) :
    |θ k j| ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, |θ k j| :=
  calc |θ k j| ≤ ∑ k ∈ Finset.range j, |θ k j| :=
        Finset.single_le_sum (f := fun k ↦ |θ k j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.2 hkj)
    _ ≤ _ := Finset.single_le_sum (f := fun j ↦ ∑ k ∈ Finset.range j, |θ k j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 hj)

/-! ### Variance bound -/

/-- Brascamp–Lieb with the explicit weight: `E (Y_i - i)² ≤ E Q`. -/
theorem integral_sq_le_integral_blQ (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β) (hN : 2 ≤ N)
    {i : ℕ} (hi : i < N) {θ : ℕ → ℕ → ℝ}
    (hflow : ∀ x : ℕ → ℝ,
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, θ k j * (x j - x k) = x i - x 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ y, (pos N y i - i) ^ 2 ∂palmLaw a β N ≤ ∫ y, blQ a β N θ δ y ∂palmLaw a β N := by
  have hN1 : 1 ≤ N := by omega
  have hL : (0 : ℝ) < N := by exact_mod_cast hN1
  have hρ := isLogConcaveDensity_palmDensity ha0.le ha1.le hβ.le hN1
  have hμ := densityMeasure_palmDensity (a := a) (β := β) ha0.le ha1.le hβ.le hN1
  have hP := isProbabilityMeasure_palmLaw ha0.le ha1.le hβ.le hN1
  have hc : 0 < β * a * (1 - a) := mul_pos (mul_pos hβ ha0) (by linarith)
  have h2a : (0 : ℝ) ≤ 2 - a := by linarith
  set Z := (palmWeight a β N univ).toReal with hZdef
  have hZ : 0 < Z := ENNReal.toReal_pos (palmWeight_univ_pos ha0.le ha1.le hβ.le hN1).ne'
    (palmWeight_univ_lt_top ha0.le ha1.le hβ.le hN1).ne
  set h : Config N → ℝ := (chamber N).indicator fun y ↦ pos N y i with hhdef
  set q : Config N → ℝ := (chamber N).indicator (blQ a β N θ δ) with hqdef
  -- Uniform bounds.
  set QB := ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j,
    (θ k j ^ 2 / (β * a * (1 - a)) * (N : ℝ) ^ (2 - a) + δ) with hQB
  have hQB0 : 0 ≤ QB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  set B := (N : ℝ) + QB with hB
  have hB0 : 0 ≤ B := add_nonneg (Nat.cast_nonneg _) hQB0
  have hhB : ∀ y, |h y| ≤ B := by
    intro y
    by_cases hy : y ∈ chamber N
    · rw [hhdef, indicator_of_mem hy]
      linarith [abs_pos_le hN1 hy (i := i) hi.le]
    · rw [hhdef, indicator_of_notMem hy, abs_zero]
      exact hB0
  have hqB : ∀ y, |q y| ≤ B := by
    intro y
    by_cases hy : y ∈ chamber N
    · rw [hqdef, indicator_of_mem hy]
      have h0 : 0 ≤ blQ a β N θ δ y :=
        Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun k hk ↦ by
          have := Real.rpow_nonneg
            (arc_mem hN1 hy (Finset.mem_range.1 hk) (Finset.mem_range.1 hj)).1.le (2 - a)
          positivity
      have hle : blQ a β N θ δ y ≤ QB := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
        have hm := arc_mem hN1 hy (Finset.mem_range.1 hk) (Finset.mem_range.1 hj)
        have hpow := Real.rpow_le_rpow hm.1.le hm.2.le h2a
        have := mul_le_mul_of_nonneg_left hpow
          (by positivity : 0 ≤ θ k j ^ 2 / (β * a * (1 - a)))
        linarith
      rw [abs_of_nonneg h0]
      linarith
    · rw [hqdef, indicator_of_notMem hy, abs_zero]
      exact hB0
  have hhm : Measurable h := (continuous_pos i).measurable.indicator measurableSet_chamber
  have hqm : Measurable q :=
    (continuous_blQ (by linarith) θ δ).measurable.indicator measurableSet_chamber
  -- The smallness parameter.
  set Θ := ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, |θ k j| with hΘ
  have hΘ0 : 0 ≤ Θ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨ε, hε0, hε1, hεδ⟩ := exists_eps (a := a) (L := N) (by linarith) hc hL hΘ0 hδ
  -- The exponent `W` is jointly convex.
  set W : ℝ × Config N → ℝ := fun p ↦
    β * energy a N p.2 + Real.log Z + p.1 * pos N p.2 i + p.1 ^ 2 / 2 * blQ a β N θ δ p.2
    with hWdef
  have hU : Convex ℝ (Ioo (-ε) ε ×ˢ chamber N) := (convex_Ioo _ _).prod convex_chamber
  have hW : ConvexOn ℝ (Ioo (-ε) ε ×ˢ chamber N) W := by
    have hsum := convexOn_finsetSum hU (Finset.range N) fun j hj ↦
      convexOn_finsetSum hU (Finset.range j) fun k hk ↦
        convexOn_comp_sep hN1 (convexOn_edge (θ := θ k j) ha0 ha1 hL hβ (arcSign_cases N k j) hδ
          hε0 (hεδ _ (abs_le_sum_abs θ (Finset.mem_range.1 hk) (Finset.mem_range.1 hj))))
          (Finset.mem_range.1 hk) (Finset.mem_range.1 hj)
    refine (hsum.add (convexOn_const (Real.log Z) hU)).congr fun p _ ↦ ?_
    have := sum_edgeF (a := a) (β := β) hflow δ p.1 p.2
    simp only [edgeF] at this
    simp only [Pi.add_apply, hWdef, this]
    ring
  -- The Palm density times the Brascamp–Lieb weight is `1_chamber exp(-W)`.
  have hf : ∀ u ∈ Ioo (-ε) ε, ∀ y, palmDensity a β N y * blWeight u (h y) (q y) =
      (chamber N).indicator (fun y ↦ Real.exp (-W (u, y))) y := by
    intro u _ y
    by_cases hy : y ∈ chamber N
    · simp only [hhdef, hqdef, palmDensity, indicator_of_mem hy, boltzmann, blWeight, hWdef]
      rw [← hZdef]
      simp only [Real.exp_add, Real.exp_sub, Real.exp_neg, neg_mul, Real.exp_log hZ]
      field_simp
    · simp [hhdef, hqdef, palmDensity, indicator_of_notMem hy]
  have hcc : ConcaveOn ℝ (Ioo (-ε) ε) (blLogMoment (palmLaw a β N) h q) := by
    rw [← hμ]
    exact concaveOn_blLogMoment hρ convex_chamber hhm hqm hhB hqB hε1 hW hf
  have hv := variance_le_integral_of_concave_blLogMoment (palmLaw a β N) hhm hqm hhB hqB hε0
    hε1 hcc
  -- Identify both sides.
  have hae := ae_palmLaw_chamber a β N
  have hEh : expectation (palmLaw a β N) h = i := by
    rw [expectation, ← integral_pos ha0.le ha1 hβ.le hN hi.le]
    refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
    simp [hhdef, indicator_of_mem hy]
  have hvar : variance (palmLaw a β N) h = ∫ y, (pos N y i - i) ^ 2 ∂palmLaw a β N := by
    rw [variance, hEh]
    refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
    simp [hhdef, indicator_of_mem hy]
  have hq' : ∫ y, q y ∂palmLaw a β N = ∫ y, blQ a β N θ δ y ∂palmLaw a β N :=
    integral_congr_ae (hae.mono fun y hy ↦ by simp [hqdef, indicator_of_mem hy])
  rw [← hvar, ← hq']
  exact hv

/-- The arc moments bound the weight: `E Q ≤ 3 ∑_e θ_e² d_e^{2-a} / (β a (1 - a)) + N² δ`. -/
theorem integral_blQ_le (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β) (hN : 2 ≤ N)
    (θ : ℕ → ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ y, blQ a β N θ δ y ∂palmLaw a β N ≤
      3 / (β * a * (1 - a)) * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j,
        θ k j ^ 2 * (arcLen N k j : ℝ) ^ (2 - a) + N * N * δ := by
  have hN1 : 1 ≤ N := by omega
  have hP := isProbabilityMeasure_palmLaw ha0.le ha1.le hβ.le hN1
  have hc : 0 < β * a * (1 - a) := mul_pos (mul_pos hβ ha0) (by linarith)
  have hint : ∀ j ∈ Finset.range N, ∀ k ∈ Finset.range j, Integrable
      (fun y ↦ θ k j ^ 2 / (β * a * (1 - a)) * arc N k j y ^ (2 - a) + δ) (palmLaw a β N) := by
    intro j hj k hk
    refine integrable_palmLaw_of_bdd ha0.le ha1.le hβ.le hN1
      ((continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp
        (continuous_arc k j))).add continuous_const).measurable
      (θ k j ^ 2 / (β * a * (1 - a)) * (N : ℝ) ^ (2 - a) + δ) fun y hy ↦ ?_
    have hm := arc_mem hN1 hy (Finset.mem_range.1 hk) (Finset.mem_range.1 hj)
    have hpow := Real.rpow_le_rpow hm.1.le hm.2.le (by linarith : (0 : ℝ) ≤ 2 - a)
    have h0 := Real.rpow_nonneg hm.1.le (2 - a)
    have hb : 0 ≤ θ k j ^ 2 / (β * a * (1 - a)) := by positivity
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hpow hb
    linarith
  unfold blQ
  rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ hint j hj k hk]
  calc ∑ j ∈ Finset.range N, ∫ y, ∑ k ∈ Finset.range j,
        (θ k j ^ 2 / (β * a * (1 - a)) * arc N k j y ^ (2 - a) + δ) ∂palmLaw a β N
      = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j,
        (θ k j ^ 2 / (β * a * (1 - a)) * ∫ y, arc N k j y ^ (2 - a) ∂palmLaw a β N + δ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [integral_finsetSum _ fun k hk ↦ hint j hj k hk]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [integral_add ((hint j hj k hk).sub (integrable_const δ) |>.congr
          (ae_of_all _ fun y ↦ by simp)) (integrable_const δ), integral_const_mul]
        simp
    _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j,
        (θ k j ^ 2 / (β * a * (1 - a)) * (3 * (arcLen N k j : ℝ) ^ (2 - a)) + δ) := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
        gcongr
        exact integral_arc_rpow_le ha0.le ha1 hβ.le hN (Finset.mem_range.1 hk)
          (Finset.mem_range.1 hj)
    _ = 3 / (β * a * (1 - a)) * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j,
          θ k j ^ 2 * (arcLen N k j : ℝ) ^ (2 - a) +
        ∑ j ∈ Finset.range N, ∑ _k ∈ Finset.range j, δ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ ≤ _ := by
        gcongr
        calc ∑ j ∈ Finset.range N, ∑ _k ∈ Finset.range j, δ
            ≤ ∑ _j ∈ Finset.range N, (N : ℝ) * δ := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              gcongr
              exact_mod_cast (Finset.mem_range.1 hj).le
          _ = N * N * δ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- The quadratic bound for a fixed unit flow, after `δ → 0`. -/
theorem integral_sq_sub_le (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β) (hN : 2 ≤ N) {i : ℕ}
    (hi : i < N) {θ : ℕ → ℕ → ℝ}
    (hflow : ∀ x : ℕ → ℝ,
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, θ k j * (x j - x k) = x i - x 0)
    {D : ℝ}
    (hD : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j,
      θ k j ^ 2 * (arcLen N k j : ℝ) ^ (2 - a) ≤ D) :
    ∫ y, (pos N y i - i) ^ 2 ∂palmLaw a β N ≤ 3 * D / (β * a * (1 - a)) := by
  have hc : 0 < β * a * (1 - a) := mul_pos (mul_pos hβ ha0) (by linarith)
  have hNN : (0 : ℝ) < N * N := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hδ : 0 < η / (N * N) := div_pos hη hNN
  calc ∫ y, (pos N y i - i) ^ 2 ∂palmLaw a β N
      ≤ ∫ y, blQ a β N θ (η / (N * N)) y ∂palmLaw a β N :=
        integral_sq_le_integral_blQ ha0 ha1 hβ hN hi hflow hδ
    _ ≤ 3 / (β * a * (1 - a)) * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j,
          θ k j ^ 2 * (arcLen N k j : ℝ) ^ (2 - a) + N * N * (η / (N * N)) :=
        integral_blQ_le ha0 ha1 hβ hN θ hδ.le
    _ ≤ 3 / (β * a * (1 - a)) * D + N * N * (η / (N * N)) := by gcongr
    _ = 3 * D / (β * a * (1 - a)) + η := by
        field_simp

end

end Peapods.NegativeRiesz
