module

public import StatMech.CFT.FourPointModel
public import StatMech.CFT.SpinIdentification
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FinCases

/-!
# Scalar crossing from permutations of the four physical spins

Exchanging the last two points preserves a rational slice through a simple
collision. On each small circle in the root coordinate, real analyticity
continues the lens expansion to the exchanged point. The two scalar limits
on a positive ray then suffice to fix all three matrices. For real-analytic
correlations a single local expansion in the charged order suffices. The
last section derives that expansion from the two chiral ODEs for a local
kernel agreeing with the charged four-point function on the diagonal.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Matrix
namespace StatMech.ThreeState
open FourSpin

variable {F : Correlations} {u : Values} {N : Normalization} {g : ℝ}

/-- Only the lens expansion, with arbitrary complex matrices. -/
structure FourExpansion (N : Normalization) (u : Values) where
  M : Fin 3 → Pairing
  expand : ∀ i z, z ∈ lens → u i z = evaluate (M i) (N.column z)

def FourAnalytic (F : Correlations) : Prop :=
  ∀ i, AnalyticOnNhd ℝ (F 4 (fourWord i)) {x | Function.Injective x}

/-- At zero the last two insertions coalesce at 2. -/
def fourSlice (z : ℂ) : Fin 4 → ℂ := ![0, 1, 2 - z, (2 - z) / (1 - z)]

def fourReduced (F : Correlations) (i : Fin 3) (z : ℂ) : ℂ :=
  F 4 (fourWord i) (fourSlice z) / FourCharts.primary.factor (fourSlice z)

/-- A single scalar expansion at one regular point in one charge order. -/
structure FourGerm (N : Normalization) (F : Correlations) where
  point : ℂ
  mem : point ∈ lens
  P : Pairing
  expand : ∀ᶠ z in 𝓝 point, fourReduced F 0 z = evaluate P (N.column z)

def FourSliceAnalytic (F : Correlations) : Prop :=
  ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℝ (fun w ↦ F 4 (fourWord i) (fourSlice w)) z

/-- The regularity is only required on a single punctured slice.
The ray uses the coordinate whose fifteenth power is the cross ratio. -/
structure FourCollision (F : Correlations) (g : ℝ) : Prop where
  analytic : FourSliceAnalytic F
  vacuum : Tendsto (fun t : ℝ ↦ (t : ℂ)^4 * fourReduced F 1 ((t : ℂ)^15))
    (𝓝[>] 0) (𝓝 1)
  spin : Tendsto (fun t : ℝ ↦ (t : ℂ)^2 * fourReduced F 0 ((t : ℂ)^15))
    (𝓝[>] 0) (𝓝 ((g : ℂ)^2))

theorem fourSlice_injective {z : ℂ} (hz : z ≠ 0) (ho : z ≠ 1) (ht : z ≠ 2) :
    Function.Injective (fourSlice z) := by
  have hd : 1 - z ≠ 0 := sub_ne_zero.mpr ho.symm
  have hn : 2 - z ≠ 0 := sub_ne_zero.mpr ht.symm
  have h₁ : 2 - z ≠ 1 := by intro h; apply ho; linear_combination -h
  have h₂ : (2 - z) / (1 - z) ≠ 0 := div_ne_zero hn hd
  have h₃ : (2 - z) / (1 - z) ≠ 1 := by
    rw [ne_eq, div_eq_iff hd]
    intro h
    apply one_ne_zero (α := ℂ)
    linear_combination h
  have h₄ : (2 - z) / (1 - z) ≠ 2 - z := by
    rw [ne_eq, div_eq_iff hd]
    intro h
    apply mul_ne_zero hn hz
    linear_combination h
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [fourSlice, hn, hn.symm, h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm, h₄, h₄.symm]

theorem spinRatio_fourSlice {z : ℂ} (ho : z ≠ 1) (ht : z ≠ 2) :
    spinRatio (fourSlice z) = z := by
  have hd : 1 - z ≠ 0 := sub_ne_zero.mpr ho.symm
  have hn : 2 - z ≠ 0 := sub_ne_zero.mpr ht.symm
  change (0 - 1) * (2 - z - (2 - z) / (1 - z)) /
    ((0 - (2 - z)) * (1 - (2 - z) / (1 - z))) = z
  rw [show 1 - (2 - z) / (1 - z) = -(1 - z)⁻¹ by field_simp; ring]
  field_simp
  ring

private theorem lens_slice {z : ℂ} (hz : z ∈ lens) :
    Function.Injective (fourSlice z) ∧ spinRatio (fourSlice z) = z := by
  have hn : z ≠ 0 := by rintro rfl; simpa using hz.2
  have ho : z ≠ 1 := by rintro rfl; simpa using hz.1
  have ht : z ≠ 2 := by
    rintro rfl
    have h := hz.1
    norm_num at h
  exact ⟨fourSlice_injective hn ho ht, spinRatio_fourSlice ho ht⟩

theorem FourForm.reduced (h : FourForm FourCharts.primary F u) (i : Fin 3) {z : ℂ}
    (hz : z ∈ lens) : fourReduced F i z = u i z := by
  obtain ⟨hx, hr⟩ := lens_slice hz
  rw [fourReduced, h.value _ _ hx (hr.symm ▸ hz), hr,
    mul_div_cancel_left₀ _ (FourCharts.primary.nonzero _ hx)]

/-- Swapping positions 1 and 3 preserves the primary factor. -/
theorem FourForm.reflect (h : FourForm FourCharts.primary F u) (laws : SpinLaws F)
    (i : Fin 3) (z : ℂ) (hz : z ∈ lens) : u i (1 - z) = u (![2,1,0] i) z := by
  let x := fourSlice z
  let e : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  obtain ⟨hx, hr⟩ := lens_slice hz
  have hw : fourWord (![2,1,0] i) ∘ e = fourWord i := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have hom : spinRatio (x ∘ e) = 1 - z := by
    have hd : (x 0 - x 2) * (x 1 - x 3) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide))) (sub_ne_zero.mpr (hx.ne (by decide)))
    change spinRatio x = z at hr
    rw [← hr, spinRatio, spinRatio, one_sub_div hd]
    change (x 0 - x 3) * (x 2 - x 1) / ((x 0 - x 2) * (x 3 - x 1)) = _
    rw [← neg_sub (x 1) (x 3), mul_neg, div_neg, ← neg_div]
    congr 1
    ring
  have hf : FourCharts.primary.factor (x ∘ e) = FourCharts.primary.factor x := by
    change (↑(‖(x 0 - x 2) * (x 3 - x 1)‖ ^ ((-4 : ℝ) / 15)) : ℂ) =
      ↑(‖(x 0 - x 2) * (x 1 - x 3)‖ ^ ((-4 : ℝ) / 15))
    rw [norm_mul, norm_mul, norm_sub_rev (x 3)]
  have he := laws.permute (fourWord (![2,1,0] i)) (x := x) hx e
  rw [hw, h.value _ _ (hx.comp e.injective) (hom.symm ▸ lens_reflect hz),
    h.value _ _ hx (hr.symm ▸ hz), hom, hr, hf] at he
  exact mul_left_cancel₀ (FourCharts.primary.nonzero x hx) he

private theorem weight (z : ℂ) :
    star (z ^ (-2/15 : ℂ)) * z ^ (-2/15 : ℂ) = ↑(‖z‖ ^ (-4/15 : ℝ)) := by
  rw [Complex.star_def, Complex.conj_mul',
    show (-2/15 : ℂ) = ↑(-2/15 : ℝ) by norm_num, Complex.norm_cpow_real,
    ← Complex.ofReal_pow, ← Real.rpow_mul_natCast (norm_nonneg _)]
  norm_num

private theorem star_analytic {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun x ↦ star (f x)) z :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt (f z)).comp h

private theorem factor_analytic {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℝ (fun w ↦ FourCharts.primary.factor (fourSlice w)) z := by
  let d (z : ℂ) := (0 - (2 - z)) * (1 - (2 - z) / (1 - z))
  have hr : 0 < (1 - z).re := by simpa using sub_pos.mpr ((Complex.re_le_norm z).trans_lt hz)
  have hn : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (.inl hr))
  have hd : AnalyticAt ℂ d z := by unfold d; fun_prop (disch := exact hn)
  have hp : AnalyticAt ℂ (fun w ↦ d w ^ (-2/15 : ℂ)) z := by
    apply hd.cpow analyticAt_const
    rw [show d z = 1 + (1 - z)⁻¹ by unfold d; field_simp; ring]
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.add_re, Complex.one_re, Complex.inv_re]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg hr.le (Complex.normSq_nonneg _))
  have ha := hp.restrictScalars (𝕜 := ℝ)
  refine ((star_analytic ha).fun_mul ha).congr ?_
  exact Eventually.of_forall fun z ↦ weight (d z)

private theorem separated : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Function.Injective (fourSlice z) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (eventually_ne_nhds (zero_ne_one : (0 : ℂ) ≠ 1)),
    mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ 2))] with z hn ho ht
  exact fourSlice_injective hn ho ht

private theorem pow_limit :
    Tendsto (fun ξ : ℂ ↦ ξ ^ 15) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((continuous_pow 15).tendsto (0 : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  filter_upwards [self_mem_nhdsWithin] with ξ hn using pow_ne_zero 15 hn

private theorem slice_analytic {z : ℂ} (hz : z ≠ 1) : AnalyticAt ℝ fourSlice z := by
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  refine AnalyticAt.pi (f := fun i w ↦ fourSlice w i) ?_
  intro i
  fin_cases i <;> simp [fourSlice] <;> fun_prop (disch := exact hn)

theorem FourSliceAnalytic.of_analytic
    (h : ∀ i, AnalyticOnNhd ℝ (F 4 (fourWord i)) {x | Function.Injective x}) :
    FourSliceAnalytic F := by
  have ha := slice_analytic (zero_ne_one : (0 : ℂ) ≠ 1)
  intro i
  filter_upwards [separated, ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with z hx hz using (h i _ hx).comp hz

private theorem reduced_analytic (C : FourSliceAnalytic F) (i : Fin 3) :
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), AnalyticAt ℝ (fun x ↦ fourReduced F i (x ^ 15)) ξ := by
  have hf := factor_analytic (by simp : ‖(0 : ℂ)‖ < 1)
  filter_upwards [pow_limit.eventually (C i), pow_limit.eventually separated,
    pow_limit.eventually (hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)]
    with ξ hc hs ha
  have hp : AnalyticAt ℝ (fun x : ℂ ↦ x ^ 15) ξ := analyticAt_id.fun_pow 15
  exact (hc.fun_div ha (FourCharts.primary.nonzero _ hs)).comp (f := fun x : ℂ ↦ x ^ 15) hp

private theorem six_analytic (i : Fin 6) :
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (six i) ξ := by
  obtain ⟨R, hR, _, he⟩ := six_factor i
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [pow_limit.eventually (hR.eventually_analyticAt.filter_mono nhdsWithin_le_nhds),
    he.eventually_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ξ hr he hn
  refine ((analyticAt_id.fun_zpow (n := power i) (show ξ ≠ 0 from hn)).fun_mul
    (hr.comp (f := fun x : ℂ ↦ x^15) (analyticAt_id.fun_pow 15))).congr ?_
  filter_upwards [he, eventually_ne_nhds (show ξ ≠ 0 from hn)] with x h hx using (h hx).symm

private theorem evaluate_analytic {f : ℂ → Paths} {z : ℂ} (P : Pairing)
    (ha : ∀ i, AnalyticAt ℝ (fun x ↦ f x i) z) :
    AnalyticAt ℝ (fun x ↦ evaluate P (f x)) z := by
  simp only [evaluate, dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum]
  exact univ.analyticAt_fun_sum fun i _ ↦ univ.analyticAt_fun_sum fun j _ ↦
    (star_analytic (ha i)).fun_mul (analyticAt_const.fun_mul (ha j))

private theorem pairing_analytic (N : Normalization) (P : Pairing) :
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), AnalyticAt ℝ (fun x ↦ evaluate P (N.lifted x)) ξ := by
  filter_upwards [eventually_all.mpr six_analytic] with ξ h
  exact evaluate_analytic P fun i ↦ analyticAt_const.fun_mul (h i).restrictScalars

private theorem real_ray :
    Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht using Complex.ofReal_ne_zero.mpr (ne_of_gt ht)

private theorem real_root_germ {t : ℝ} (ht : 0 < t) :
    ∀ᶠ ξ in 𝓝 (t : ℂ), root15 (ξ ^ 15) = ξ := by
  have ha := Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.mpr ht)
  have hm := ha.const_mul (15 : ℝ)
  have h₁ : -Real.pi < 15 * (t : ℂ).arg := by
    simp [Complex.arg_ofReal_of_nonneg ht.le, Real.pi_pos]
  have h₂ : 15 * (t : ℂ).arg < Real.pi := by
    simp [Complex.arg_ofReal_of_nonneg ht.le, Real.pi_pos]
  filter_upwards [hm.eventually (lt_mem_nhds h₁), hm.eventually (gt_mem_nhds h₂)] with ξ h h'
  rw [root15, ← Complex.cpow_ofNat_mul' h (le_of_lt h'),
    show (15 : ℂ) * (1/15) = 1 by norm_num, Complex.cpow_one]

private theorem circle_continuation {f k : ℂ → ℂ}
    (hf : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), AnalyticAt ℝ f ξ)
    (hk : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), AnalyticAt ℝ k ξ)
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, f =ᶠ[𝓝 (t : ℂ)] k) :
    f =ᶠ[𝓝[≠] (0 : ℂ)] k := by
  have h := hf.and hk
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨r, hr, ha⟩ := h
  have hn : Tendsto (fun ξ : ℂ ↦ ‖ξ‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    filter_upwards [self_mem_nhdsWithin] with ξ hξ using norm_pos_iff.mpr hξ
  filter_upwards [hn.eventually he, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)] with ξ hξ hne hlt
  have hpos := norm_pos_iff.mpr (show ξ ≠ 0 from hne)
  have hc := isPreconnected_sphere (show 1 < Module.rank ℝ ℂ by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (0 : ℂ) ‖ξ‖
  have hs (z) (hz : z ∈ Metric.sphere (0 : ℂ) ‖ξ‖) :
      AnalyticAt ℝ f z ∧ AnalyticAt ℝ k z := by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    apply ha
    · simpa only [dist_zero_right, hz] using Metric.mem_ball.mp hlt
    exact norm_pos_iff.mp (hz.symm ▸ hpos)
  have hf' : AnalyticOnNhd ℝ f (Metric.sphere (0 : ℂ) ‖ξ‖) := fun z hz ↦ (hs z hz).1
  exact hf'.eqOn_of_preconnected_of_eventuallyEq (fun z hz ↦ (hs z hz).2) hc
    (show (‖ξ‖ : ℂ) ∈ Metric.sphere (0 : ℂ) ‖ξ‖ by simp) hξ (by simp)

private theorem lift_one (h : FourForm FourCharts.primary F u) (C : FourSliceAnalytic F)
    (i : Fin 3) (P : Pairing) (hex : ∀ z ∈ lens, u i z = evaluate P (N.column z)) :
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), fourReduced F i (ξ ^ 15) = evaluate P (N.lifted ξ) := by
  apply circle_continuation (reduced_analytic C i) (pairing_analytic N P)
  have ht := ((pow_limit.comp real_ray).mono_right nhdsWithin_le_nhds)
  filter_upwards [ht.eventually N.overlap.eventually_nhds, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t he hp hl
  have h₀ : 0 < t := hp
  have hc := (continuous_pow 15).tendsto (t : ℂ)
  filter_upwards [real_root_germ h₀, hc.eventually he,
    hc.eventually (lens_open.mem_nhds (real_in_lens h₀ hl))] with ξ hr he hz
  rw [h.reduced i hz, hex _ hz, he hz, hr]

/-- The lens expansion holds on the entire punctured cover in the physical slice. -/
theorem FourForm.lifted (h : FourForm FourCharts.primary F u) (A : FourExpansion N u)
    (C : FourSliceAnalytic F) (i : Fin 3) :
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), fourReduced F i (ξ ^ 15) = evaluate (A.M i) (N.lifted ξ) :=
  lift_one h C i (A.M i) (A.expand i)

theorem fourSlice_flip {z : ℂ} (hz : z ≠ 1) :
    fourSlice (flip z) = fourSlice z ∘ Equiv.swap 2 3 := by
  have hd : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hf : 1 - flip z = (1 - z)⁻¹ := by
    rw [FourSpin.flip, ← neg_sub 1 z]
    field_simp
    ring
  have he : 2 - flip z = (2 - z) / (1 - z) := by
    rw [FourSpin.flip, ← neg_sub 1 z]
    field_simp
    ring
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact he
  change (2 - flip z) / (1 - flip z) = 2 - z
  rw [hf, he, div_inv_eq_mul, div_mul_cancel₀ _ hd]

private theorem factor_flip {z : ℂ} (hz : z ≠ 1) :
    FourCharts.primary.factor (fourSlice (flip z)) =
      FourCharts.primary.factor (fourSlice z) * ↑(‖1 - z‖ ^ (-4/15 : ℝ)) := by
  rw [fourSlice_flip hz]
  have hd : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have he : (0 - (2 - z) / (1 - z)) * (1 - (2 - z)) =
      (0 - (2 - z)) * (1 - (2 - z) / (1 - z)) * (1 - z) := by
    field_simp
    ring
  change (↑(‖(0 - (2 - z) / (1 - z)) * (1 - (2 - z))‖ ^ (-4/15 : ℝ)) : ℂ) =
    ↑(‖(0 - (2 - z)) * (1 - (2 - z) / (1 - z))‖ ^ (-4/15 : ℝ)) * _
  rw [he, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.ofReal_mul]

theorem fourReduced_flip (laws : SpinLaws F) (i : Fin 3) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      star ((1-z)^(-2/15 : ℂ)) * (1-z)^(-2/15 : ℂ) * fourReduced F i (flip z) =
        fourReduced F (![0,2,1] i) z := by
  let e : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hw : fourWord (![0,2,1] i) ∘ e = fourWord i := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  filter_upwards [separated, mem_nhdsWithin_of_mem_nhds
    (eventually_ne_nhds (zero_ne_one : (0 : ℂ) ≠ 1))] with z hx hz
  have he := laws.permute (fourWord (![0,2,1] i)) hx e
  rw [hw] at he
  have hp : (↑(‖1 - z‖ ^ (-4/15 : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hz.symm) _).ne'
  rw [weight, fourReduced, factor_flip hz, fourSlice_flip hz, he, fourReduced,
    div_mul_eq_div_div, mul_div_cancel₀ _ hp]

private theorem halfRoot_limit : Tendsto halfRoot (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have he : halfRoot 0 = 0 := by simp [halfRoot]
    simpa only [he] using halfRoot_deriv.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  filter_upwards [self_mem_nhdsWithin,
    pow_limit.eventually (mem_nhdsWithin_of_mem_nhds
      (eventually_ne_nhds (zero_ne_one : (0 : ℂ) ≠ 1)))] with ξ hn ho
  intro he
  have hp := halfRoot_pow ξ
  rw [show halfRoot ξ = 0 from he, zero_pow (by decide : 15 ≠ 0)] at hp
  exact div_ne_zero (pow_ne_zero 15 hn) (sub_ne_zero.mpr ho) hp.symm

/-- Exchange on the local cover follows from permutation on the physical slice. -/
theorem FourForm.exchange (h : FourForm FourCharts.primary F u) (laws : SpinLaws F)
    (A : FourExpansion N u) (C : FourSliceAnalytic F) (i : Fin 3) :
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ),
      evaluate (A.M i) ((1 - ξ ^ 15)^(-2/15 : ℂ) • N.lifted (halfRoot ξ)) =
        evaluate (A.M (![0,2,1] i)) (N.lifted ξ) := by
  filter_upwards [halfRoot_limit.eventually (h.lifted A C i),
    h.lifted A C (![0,2,1] i), pow_limit.eventually (fourReduced_flip laws i)] with ξ hl hr hp
  rw [evaluate_smul, ← hl, halfRoot_pow, hp, hr]

/-- A local real-analytic physical germ suffices to force matrix covariance. -/
theorem FourForm.covariant (h : FourForm FourCharts.primary F u) (laws : SpinLaws F)
    (A : FourExpansion N u) (C : FourSliceAnalytic F) :
    Concrete.Covariant (A.M 0) (A.M 1) (A.M 2) := by
  have hr (i : Fin 3) : star ThreeState.exchange * A.M i * ThreeState.exchange =
      A.M (![0,2,1] i) := by
    apply N.lifted_injective
    filter_upwards [h.exchange laws A C i, N.exchange_zero.filter_mono nhdsWithin_le_nhds]
      with ξ he hx
    rw [hx, first, evaluate_pull] at he
    exact he
  have hh (i : Fin 3) : star Concrete.crossing * A.M i * Concrete.crossing =
      A.M (![2,1,0] i) := by
    apply weighted_lens_pairing_injective N.d N.nz
    intro z hz
    have he := h.reflect laws i z hz
    rw [A.expand _ _ (lens_reflect hz), A.expand _ _ hz, N.reflect hz,
      ← Concrete.crossing_apply, evaluate_pull] at he
    exact he
  exact ⟨hr 0, hr 1, hr 2, hh 0, hh 1⟩

private theorem vacuum_ray (h : FourForm FourCharts.primary F u) (A : FourExpansion N u)
    (C : FourCollision F g) (i : Fin 3) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)^4 * fourReduced F i ((t : ℂ)^15)) (𝓝[>] 0)
      (𝓝 (star (N.d 0) * (A.M i 0 0 * N.d 0))) := by
  refine ((N.vacuum_limit (A.M i)).comp real_ray).congr' ?_
  filter_upwards [real_ray.eventually (h.lifted A C.analytic i)] with t he
  simp only [Function.comp_apply, he, star_pow, Complex.star_def, Complex.conj_ofReal]
  ring

private theorem vacuum_charged (C : FourCollision F g) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)^4 * fourReduced F 0 ((t : ℂ)^15)) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((real_ray.mono_right nhdsWithin_le_nhds).pow 2).mul C.spin
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards with t
  ring

/-- These two limits determine the coefficients even in the remaining neutral order. -/
theorem FourForm.matrices (h : FourForm FourCharts.primary F u) (laws : SpinLaws F)
    (A : FourExpansion N u) (C : FourCollision F g) : A.M = N.matrices := by
  have he (i : Fin 3)
      (hi : Tendsto (fun t : ℝ ↦ (t : ℂ)^4 * fourReduced F i ((t : ℂ)^15))
        (𝓝[>] 0) (𝓝 (if i = 0 then 0 else 1))) :
      A.M i 0 0 = N.matrices i 0 0 := by
    have ha := tendsto_nhds_unique (vacuum_ray h A C i) hi
    have hb := tendsto_nhds_unique (N.vacuum_limit (N.matrices i)) (N.model.vacuum i)
    exact mul_right_cancel₀ (N.nz 0) (mul_left_cancel₀ (star_ne_zero.mpr (N.nz 0))
      (ha.trans hb.symm))
  obtain ⟨h₀, h₁, h₂⟩ := (h.covariant laws A C.analytic).vacuum_ext N.matrices_covariant
    (he 0 (vacuum_charged C)) (he 1 C.vacuum)
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

theorem FourForm.coupling_sq (h : FourForm FourCharts.primary F u) (laws : SpinLaws F)
    (A : FourExpansion N u) (C : FourCollision F g) : (g : ℂ)^2 = (N.amplitude : ℂ)^2 := by
  apply tendsto_nhds_unique C.spin
  refine (N.spin_limit.comp real_ray).congr' ?_
  filter_upwards [real_ray.eventually (h.lifted A C.analytic 0)] with t he
  simp only [Function.comp_apply, he, h.matrices laws A C, Complex.star_def, Complex.conj_ofReal]
  ring

/-- No exchange, reflection or complex-direction collision laws need be postulated. -/
def FourForm.toData (h : FourForm FourCharts.primary F u) (laws : SpinLaws F)
    (A : FourExpansion N u) (C : FourCollision F g) : FourData N u g where
  M := A.M
  expand := A.expand
  exchange := h.exchange laws A C.analytic
  reflect := h.reflect laws
  vacuum i := by
    rw [h.matrices laws A C]
    exact N.model.vacuum i
  spin := by
    rw [h.matrices laws A C, h.coupling_sq laws A C]
    exact N.spin_limit

/-- One separated correlation supplies the regularity of the other two orders. -/
theorem FourAnalytic.of_charged (laws : SpinLaws F)
    (ha : AnalyticOnNhd ℝ (F 4 (fourWord 0)) {x | Function.Injective x}) :
    FourAnalytic F := by
  intro i x hx
  let e : Equiv.Perm (Fin 4) := ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 1 3] i
  have hw : fourWord i ∘ e = fourWord 0 := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have hp : AnalyticAt ℝ (fun y : Fin 4 → ℂ ↦ y ∘ e) x := by
    refine AnalyticAt.pi (f := fun j (y : Fin 4 → ℂ) ↦ y (e j)) ?_
    intro j
    exact (ContinuousLinearMap.proj (R := ℝ) (e j)).analyticAt x
  change Function.Injective x at hx
  have hi (j k : Fin 4) : ∀ᶠ y in 𝓝 x, y j = y k → j = k := by
    by_cases he : j = k
    · exact Eventually.of_forall fun _ _ ↦ he
    have ht : ContinuousAt (fun y : Fin 4 → ℂ ↦ y j - y k) x := by fun_prop
    have hn := ht.eventually_ne (sub_ne_zero.mpr (hx.ne he))
    exact hn.mono fun _ hd h ↦ (hd (sub_eq_zero.mpr h)).elim
  refine ((ha _ (hx.comp e.injective)).comp (f := fun y ↦ y ∘ e) hp).congr ?_
  filter_upwards [eventually_all.mpr fun j ↦ eventually_all.mpr (hi j)] with y hy
  have h := laws.permute (fourWord i) (x := y) (fun {j k} ↦ hy j k) e
  rw [hw] at h
  exact h

theorem FourAnalytic.continuous (ha : FourAnalytic F) (i : Fin 3) :
    ContinuousOn (F 4 (fourWord i)) {x | Function.Injective x} :=
  (ha i).continuousOn

private theorem FourAnalytic.reduced (ha : FourAnalytic F) (i : Fin 3) :
    AnalyticOnNhd ℝ (fourReduced F i) lens := by
  intro z hz
  have hn : z ≠ 1 := by rintro rfl; simpa using hz.1
  have hx := (lens_slice hz).1
  exact ((ha i _ hx).comp (slice_analytic hn)).fun_div (factor_analytic hz.1)
    (FourCharts.primary.nonzero _ hx)

theorem FourForm.expand_germ (h : FourForm FourCharts.primary F u) (ha : FourAnalytic F)
    (i : Fin 3) (P : Pairing) {c : ℂ} (hc : c ∈ lens)
    (he : ∀ᶠ z in 𝓝 c, fourReduced F i z = evaluate P (N.column z)) :
    ∀ z ∈ lens, u i z = evaluate P (N.column z) := by
  have hm : AnalyticOnNhd ℝ (fun z ↦ evaluate P (N.column z)) lens := by
    intro z hz
    exact evaluate_analytic P fun j ↦
      analyticAt_const.fun_mul (modes_analytic j z hz).restrictScalars
  intro z hz
  rw [← h.reduced i hz]
  exact (ha.reduced i).eqOn_of_preconnected_of_eventuallyEq hm lens_connected hc he hz

private theorem root_limit : Tendsto root15 (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hr : ContinuousAt root15 0 :=
    Complex.continuousAt_cpow_const_of_re_pos (by simp) (by norm_num)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have he : root15 0 = 0 := by simp [root15]
    simpa only [he] using hr.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  filter_upwards [self_mem_nhdsWithin] with z hz
  intro h
  have hp := root15_pow z
  rw [show root15 z = 0 from h, zero_pow (by decide : 15 ≠ 0)] at hp
  exact hz hp.symm

theorem FourForm.exchange_expansion (h : FourForm FourCharts.primary F u) (laws : SpinLaws F)
    (ha : FourAnalytic F) (P : Pairing) (he : ∀ z ∈ lens, u 2 z = evaluate P (N.column z)) :
    ∀ z ∈ lens, u 1 z = evaluate (star ThreeState.exchange * P * ThreeState.exchange)
      (N.column z) := by
  have hl := lift_one h (FourSliceAnalytic.of_analytic ha) 2 P he
  have ht : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ lens →
      fourReduced F 1 z = evaluate (star ThreeState.exchange * P * ThreeState.exchange)
        (N.column z) := by
    filter_upwards [N.overlap.filter_mono nhdsWithin_le_nhds,
      root_limit.eventually (halfRoot_limit.eventually hl),
      root_limit.eventually (N.exchange_zero.filter_mono nhdsWithin_le_nhds),
      fourReduced_flip laws 2] with z hc hl hx hy hz
    rw [root15_pow] at hx
    rw [halfRoot_pow, root15_pow] at hl
    rw [hc hz, ← evaluate_pull, ← first, ← hx, evaluate_smul, ← hl, hy]
    rfl
  rw [eventually_nhdsWithin_iff] at ht
  have hr := ((pow_limit.comp real_ray).mono_right nhdsWithin_le_nhds).eventually
    ht.eventually_nhds
  have hv : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ)^15 ∈ lens := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t hp hu using real_in_lens hp hu
  obtain ⟨t, ht, hc⟩ := (hr.and hv).exists
  refine h.expand_germ ha 1 _ hc ?_
  filter_upwards [ht, lens_open.mem_nhds hc] with z he hz
  exact he (Complex.slitPlane_ne_zero (slit_of_norm_sub hz.2)) hz

/-- A charged germ fixes the regular order by reflection and the alternating
order by continuing the regular order through the first exchange. -/
def FourForm.expansion (h : FourForm FourCharts.primary F u) (laws : SpinLaws F)
    (ha : FourAnalytic F) (G : FourGerm N F) : FourExpansion N u := by
  let Q := star Concrete.crossing * G.P * Concrete.crossing
  have h₀ := h.expand_germ ha 0 G.P G.mem G.expand
  have h₂ (z : ℂ) (hz : z ∈ lens) : u 2 z = evaluate Q (N.column z) := by
    have hs : u 0 (1 - z) = u 2 z := h.reflect laws 0 z hz
    rw [← hs, h₀ _ (lens_reflect hz), N.reflect hz, ← Concrete.crossing_apply, evaluate_pull]
  refine ⟨![G.P, star ThreeState.exchange * Q * ThreeState.exchange, Q], ?_⟩
  intro i
  fin_cases i
  · exact h₀
  · exact h.exchange_expansion laws ha Q h₂
  · exact h₂

open FourSpin.Channel

/-- A two-variable kernel in the reflected coordinate. Each row and conjugated
column solves the same second-order equation. No finite rank or basis is assumed. -/
structure FourKernel (F : Correlations) where
  U : Set ℂ
  isOpen : IsOpen U
  connected : IsPreconnected U
  subset : U ⊆ lens
  point : ℂ
  mem : point ∈ U
  K : ℂ → ℂ → ℂ
  row : ∀ y ∈ U, SolvesODEOn U crossA crossB crossC (K y)
  col : ∀ x ∈ U, SolvesODEOn U crossA crossB crossC (fun y ↦ star (K y x))
  diagonal : ∀ z ∈ U, fourReduced F 0 (1 - z) = K z z

namespace FourKernel

variable (D : FourKernel F)

private def s (z : ℂ) := chart parafermion (1 - z)
private def t (z : ℂ) := chart spin (1 - z)

private theorem analytic (q : Channel) :
    AnalyticOnNhd ℂ (fun z ↦ chart q (1 - z)) lens := by
  intro z hz
  exact (analytic_chart q (lens_reflect hz).1 (lens_reflect hz).2).comp
    (f := fun z : ℂ ↦ 1 - z) (by fun_prop)

private theorem independent (a b : ℂ) (he : ∀ z ∈ D.U, a * s z + b * t z = 0) :
    a = 0 ∧ b = 0 := by
  have ha : AnalyticOnNhd ℂ (fun z ↦ a * s z + b * t z) lens :=
    fun z hz ↦ (analyticAt_const.fun_mul (analytic parafermion z hz)).fun_add
      (analyticAt_const.fun_mul (analytic spin z hz))
  have hl := ha.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := 0))
    lens_connected (D.subset D.mem) (by
      filter_upwards [D.isOpen.mem_nhds D.mem] with z hz using he z hz)
  exact charged_independent a b fun z hz ↦ by
    simpa [s, t] using hl (lens_reflect hz)

private theorem span {f : ℂ → ℂ} (hf : SolvesODEOn D.U crossA crossB crossC f) :
    ∃ a b : ℂ, ∀ z ∈ D.U, f z = a * s z + b * t z := by
  have hs (q : Channel) (hq : q = spin ∨ q = parafermion) :
      SolvesODEOn D.U crossA crossB crossC (fun z ↦ chart q (1 - z)) :=
    ⟨fun z hz ↦ analytic q z (D.subset hz),
      fun _ hz ↦ chart_reflect_ode hq (D.subset hz).1 (D.subset hz).2⟩
  exact ode_span D.isOpen D.connected (fun _ hz ↦ crossA_ne_zero (D.subset hz).1
    (D.subset hz).2) (hs parafermion (.inr rfl)) (hs spin (.inl rfl)) hf D.independent

private theorem samples : ∃ x ∈ D.U, ∃ y ∈ D.U, s x * t y - t x * s y ≠ 0 := by
  by_contra! hn
  have hs (x) (hx : x ∈ D.U) : s x = 0 :=
    (D.independent (-(t x)) (s x) (fun y hy ↦ by linear_combination hn x hx y hy)).2
  exact one_ne_zero (D.independent 1 0 (fun x hx ↦ by simp [hs x hx])).1

private theorem interpolate (N : Normalization) (a b : ℂ) :
    ∃ v : Paths, ∀ z, v ⬝ᵥ N.column (1 - z) = a * s z + b * t z := by
  refine ⟨![0,0,0,0,b / N.d 4,a / N.d 5], ?_⟩
  intro z
  simp [dotProduct, Fin.sum_univ_succ, Normalization.column, modes, s, t]
  have h4 := N.nz 4
  have h5 := N.nz 5
  field_simp
  ring

private theorem outer (u v x : Paths) :
    evaluate (Matrix.vecMulVec (star u) v) x = star (u ⬝ᵥ x) * (v ⬝ᵥ x) := by
  rw [evaluate, Matrix.vecMulVec_mulVec, dotProduct_smul, Matrix.star_dotProduct_star]
  rfl

/-- Two sample columns suffice by the ODE in each variable. -/
theorem pairing (N : Normalization) :
    ∃ P : Pairing, ∀ z ∈ D.U, D.K z z = evaluate P (N.column (1 - z)) := by
  obtain ⟨x, hx, y, hy, hd⟩ := D.samples
  let d := s x * t y - t x * s y
  obtain ⟨a, b, hab⟩ := D.span (D.col x hx)
  obtain ⟨c, e, hce⟩ := D.span (D.col y hy)
  obtain ⟨p, hp⟩ := interpolate N a b
  obtain ⟨q, hq⟩ := interpolate N c e
  obtain ⟨v, hv⟩ := interpolate N (t y / d) (-s y / d)
  obtain ⟨w, hw⟩ := interpolate N (-t x / d) (s x / d)
  refine ⟨Matrix.vecMulVec (star p) v + Matrix.vecMulVec (star q) w, ?_⟩
  intro z hz
  have hadd (P Q : Pairing) (u : Paths) : evaluate (P + Q) u = evaluate P u + evaluate Q u := by
    rw [evaluate, Matrix.add_mulVec, dotProduct_add]
    rfl
  rw [hadd, outer, outer, hp, hq, hv, hw, ← hab z hz, ← hce z hz, star_star, star_star]
  obtain ⟨l, r, he⟩ := D.span (D.row z hz)
  rw [he z hz, he x hx, he y hy]
  have hd' : d ≠ 0 := hd
  field_simp
  unfold d
  ring

/-- A local separated-variable equation implies the one required scalar germ. -/
def toGerm (N : Normalization) : FourGerm N F where
  point := 1 - D.point
  mem := lens_reflect (D.subset D.mem)
  P := (D.pairing N).choose
  expand := by
    have hc : ContinuousAt (fun z : ℂ ↦ 1 - z) (1 - D.point) := by fun_prop
    have he := hc.eventually (D.isOpen.mem_nhds
      (show 1 - (1 - D.point) ∈ D.U by simpa using D.mem))
    filter_upwards [he] with z hz
    simpa using (D.diagonal (1 - z) hz).trans ((D.pairing N).choose_spec (1 - z) hz)

end FourKernel

end StatMech.ThreeState
