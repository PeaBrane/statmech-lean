module

public import StatMech.Riesz.Cycle
public import StatMech.Probability.LogConcaveMoments
public import StatMech.Riesz.LogConcave
public import StatMech.Riesz.Rotation

@[expose] public section

/-!
# Arc moments

A nonnegative random variable `R` with log-concave survival `S(t) = P(t ≤ R)` has `S(0) = 1`, so
`S(x + y) ≤ S(x) S(y)`. The layer-cake formula and Tonelli then give `E R² ≤ 2 (E R)²`.

For an edge `k < j` of the anchored configuration, the shorter-arc length `ρ_e` is an affine
statistic with mean `d = min(j - k, N - (j - k))`. With `r^{2-a} ≤ d^{2-a} + d^{-a} r²` this gives
`E ρ_e^{2-a} ≤ 3 d^{2-a}`.
-/

namespace Peapods.NegativeRiesz

noncomputable section

open MeasureTheory Set
open OAI.LeanBlast.KLS
open scoped ENNReal

/-! ### Shorter arcs -/

variable {N : ℕ} {a β : ℝ}

/-- Orientation of the shorter arc of the edge `k < j`. -/
def arcSign (N k j : ℕ) : ℝ := if j - k ≤ N - (j - k) then 1 else -1

/-- Offset of the shorter arc of the edge `k < j`. -/
def arcShift (N k j : ℕ) : ℝ := if j - k ≤ N - (j - k) then 0 else N

/-- Length of the shorter arc of the edge `k < j`, an affine function of the configuration. -/
def arc (N k j : ℕ) (y : Config N) : ℝ :=
  arcSign N k j * (pos N y j - pos N y k) + arcShift N k j

theorem arcSign_cases (N k j : ℕ) :
    (arcSign N k j = 1 ∧ arcShift N k j = 0) ∨ (arcSign N k j = -1 ∧ arcShift N k j = N) := by
  unfold arcSign arcShift
  split_ifs <;> simp

theorem arc_mem (hN : 1 ≤ N) {y : Config N} (hy : y ∈ chamber N) {k j : ℕ} (hkj : k < j)
    (hj : j < N) : arc N k j y ∈ Ioo 0 (N : ℝ) := by
  have h := sep_mem hN hy hkj hj
  rcases arcSign_cases N k j with ⟨h1, h0⟩ | ⟨h1, h0⟩ <;> simp only [arc, h1, h0] <;>
    constructor <;> linarith [h.1, h.2]

theorem continuous_arc (k j : ℕ) : Continuous (arc N k j) :=
  (continuous_const.mul ((continuous_pos j).sub (continuous_pos k))).add continuous_const

theorem arc_eq_affine (k j : ℕ) (y : Config N) :
    arc N k j y = (arcSign N k j • (posL N j - posL N k)) y +
      (arcSign N k j * (posC N j - posC N k) + arcShift N k j) := by
  simp [arc, pos_eq]
  ring

theorem arcLen_cast {k j : ℕ} (hkj : k < j) (hj : j < N) :
    (arcLen N k j : ℝ) = arcSign N k j * ((j : ℝ) - k) + arcShift N k j := by
  unfold arcLen arcSign arcShift
  split_ifs with h
  · rw [min_eq_left h, Nat.cast_sub hkj.le]; ring
  · rw [min_eq_right (by omega), Nat.cast_sub (by omega), Nat.cast_sub hkj.le]; ring

/-- Bounded measurable functions on the chamber are Palm-integrable. -/
theorem integrable_palmLaw_of_bdd (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N)
    {f : Config N → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ y ∈ chamber N, |f y| ≤ M) :
    Integrable f (palmLaw a β N) := by
  have := isProbabilityMeasure_palmLaw ha0 ha1 hβ hN
  refine Integrable.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_palmLaw_chamber a β N] with y hy
  simpa [Real.norm_eq_abs] using hM y hy

theorem abs_pos_le (hN : 1 ≤ N) {y : Config N} (hy : y ∈ chamber N) {i : ℕ} (hi : i ≤ N) :
    |pos N y i| ≤ N := by
  rw [abs_of_nonneg (pos_nonneg hy hi)]
  exact pos_le hN hy hi

theorem integrable_pos (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N) {i : ℕ}
    (hi : i ≤ N) : Integrable (fun y ↦ pos N y i) (palmLaw a β N) :=
  integrable_palmLaw_of_bdd ha0 ha1 hβ hN (continuous_pos i).measurable N
    fun _ hy ↦ abs_pos_le hN hy hi

theorem integral_arc (ha0 : 0 ≤ a) (ha1 : a < 1) (hβ : 0 ≤ β) (hN : 2 ≤ N) {k j : ℕ}
    (hkj : k < j) (hj : j < N) : ∫ y, arc N k j y ∂palmLaw a β N = arcLen N k j := by
  have := isProbabilityMeasure_palmLaw ha0 ha1.le hβ (by omega : 1 ≤ N)
  have hj' := integrable_pos ha0 ha1.le hβ (by omega : 1 ≤ N) (i := j) (by omega)
  have hk' := integrable_pos ha0 ha1.le hβ (by omega : 1 ≤ N) (i := k) (by omega)
  have h1 : Integrable (fun y ↦ arcSign N k j * (pos N y j - pos N y k)) (palmLaw a β N) :=
    (hj'.sub hk').const_mul _
  simp only [arc]
  rw [integral_add h1 (integrable_const _), integral_const_mul,
    integral_sub hj' hk', integral_pos ha0 ha1 hβ hN (by omega),
    integral_pos ha0 ha1 hβ hN (by omega), arcLen_cast hkj hj]
  simp

theorem ae_arc_mem (hN : 1 ≤ N) {k j : ℕ}
    (hkj : k < j) (hj : j < N) : ∀ᵐ y ∂palmLaw a β N, arc N k j y ∈ Ioo 0 (N : ℝ) := by
  filter_upwards [ae_palmLaw_chamber a β N] with y hy
  exact arc_mem hN hy hkj hj

theorem integral_arc_sq_le (ha0 : 0 ≤ a) (ha1 : a < 1) (hβ : 0 ≤ β) (hN : 2 ≤ N) {k j : ℕ}
    (hkj : k < j) (hj : j < N) :
    ∫ y, arc N k j y ^ 2 ∂palmLaw a β N ≤ 2 * (arcLen N k j : ℝ) ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have := isProbabilityMeasure_palmLaw ha0 ha1.le hβ hN1
  have hmem := ae_arc_mem (a := a) (β := β) hN1 hkj hj
  have hR : ∀ᵐ y ∂palmLaw a β N, 0 ≤ arc N k j y := hmem.mono fun y hy ↦ hy.1.le
  have hS : IsLogConcaveFunction fun t ↦ (palmLaw a β N {y | t ≤ arc N k j y}).toReal := by
    simp_rw [arc_eq_affine]
    exact isLogConcaveFunction_palm_survival ha0 ha1.le hβ hN1 _ _
  have hint : Integrable (arc N k j) (palmLaw a β N) :=
    integrable_palmLaw_of_bdd ha0 ha1.le hβ hN1 (continuous_arc k j).measurable N fun y hy ↦ by
      have h := arc_mem hN1 hy hkj hj
      rw [abs_of_pos h.1]; exact h.2.le
  have hl := StatMech.LogConcave.lintegral_sq_le (continuous_arc k j).measurable hR hS
  have e : (2 : ℝ≥0∞) * ENNReal.ofReal ((arcLen N k j : ℝ) ^ 2) =
      ENNReal.ofReal (2 * (arcLen N k j : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hR, integral_arc ha0 ha1 hβ hN hkj hj,
    ← ENNReal.ofReal_pow (Nat.cast_nonneg _), e] at hl
  rw [integral_eq_lintegral_of_nonneg_ae (hR.mono fun y hy ↦ sq_nonneg _)
    ((continuous_arc k j).pow 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hl

/-- `r^{2-a} ≤ d^{2-a} + d^{-a} r²` for `r ≥ 0` and `d > 0`. -/
theorem rpow_two_sub_le {r d : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hr : 0 ≤ r) (hd : 0 < d) :
    r ^ (2 - a) ≤ d ^ (2 - a) + d ^ (-a) * r ^ 2 := by
  rcases le_or_gt r d with h | h
  · have h1 := Real.rpow_le_rpow hr h (by linarith : 0 ≤ 2 - a)
    have h2 : 0 ≤ d ^ (-a) * r ^ 2 := by positivity
    linarith
  · have hr' : 0 < r := hd.trans h
    have h1 : r ^ (-a) ≤ d ^ (-a) := Real.rpow_le_rpow_of_nonpos hd h.le (by linarith)
    have h2 : r ^ (2 - a) = r ^ (-a) * r ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr']; norm_num; ring_nf
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
    have h4 : 0 ≤ d ^ (2 - a) := by positivity
    linarith

theorem integral_arc_rpow_le (ha0 : 0 ≤ a) (ha1 : a < 1) (hβ : 0 ≤ β) (hN : 2 ≤ N) {k j : ℕ}
    (hkj : k < j) (hj : j < N) :
    ∫ y, arc N k j y ^ (2 - a) ∂palmLaw a β N ≤ 3 * (arcLen N k j : ℝ) ^ (2 - a) := by
  have hN1 : 1 ≤ N := by omega
  have := isProbabilityMeasure_palmLaw ha0 ha1.le hβ hN1
  set d : ℝ := (arcLen N k j : ℝ) with hd
  have hd0 : 0 < d := by
    rw [hd]; exact_mod_cast (one_le_arcLen hkj hj : 1 ≤ arcLen N k j)
  have hmem := ae_arc_mem (a := a) (β := β) hN1 hkj hj
  have hsq : Integrable (fun y ↦ arc N k j y ^ 2) (palmLaw a β N) :=
    integrable_palmLaw_of_bdd ha0 ha1.le hβ hN1 ((continuous_arc k j).pow 2).measurable
      ((N : ℝ) ^ 2) fun y hy ↦ by
        have h := arc_mem hN1 hy hkj hj
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ h.1.le h.2.le 2
  have hg : Integrable (fun y ↦ d ^ (2 - a) + d ^ (-a) * arc N k j y ^ 2) (palmLaw a β N) :=
    (integrable_const _).add (hsq.const_mul _)
  calc ∫ y, arc N k j y ^ (2 - a) ∂palmLaw a β N
      ≤ ∫ y, (d ^ (2 - a) + d ^ (-a) * arc N k j y ^ 2) ∂palmLaw a β N := by
        refine integral_mono_of_nonneg (hmem.mono fun y hy ↦ ?_) hg (hmem.mono fun y hy ↦ ?_)
        · exact Real.rpow_nonneg hy.1.le _
        · exact rpow_two_sub_le ha0 (by linarith) hy.1.le hd0
    _ = d ^ (2 - a) + d ^ (-a) * ∫ y, arc N k j y ^ 2 ∂palmLaw a β N := by
        rw [integral_add (integrable_const _) (hsq.const_mul _), integral_const_mul]
        simp
    _ ≤ d ^ (2 - a) + d ^ (-a) * (2 * d ^ 2) := by
        gcongr
        exact integral_arc_sq_le ha0 ha1 hβ hN hkj hj
    _ = 3 * d ^ (2 - a) := by
        have : d ^ (-a) * d ^ 2 = d ^ (2 - a) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hd0]; norm_num; ring_nf
        linear_combination 2 * this

end

end Peapods.NegativeRiesz
