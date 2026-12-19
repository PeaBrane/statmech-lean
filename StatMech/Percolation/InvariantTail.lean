module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
Two uses of approximation by events in growing windows. A lower bound against every
window test extends to the generated σ-field. An invariant event has an exterior
version if each window can be shifted into the exterior.
-/
@[expose] public section
noncomputable section
open MeasureTheory MeasurableSpace Set Filter
open scoped ENNReal symmDiff
namespace StatMech.InvariantTail

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  (w : ℕ → MeasurableSpace Ω) (hw : Monotone w)

include hw in
theorem approx_window (hle : ∀ i, w i ≤ m) {C : Set Ω} (hC : MeasurableSet[⨆ i, w i] C)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ i B, MeasurableSet[w i] B ∧ μ (B ∆ C) < ε := by
  let R : Set (Set Ω) := {B | ∃ i, MeasurableSet[w i] B}
  have hR : IsSetRing R := by
    constructor
    · exact ⟨0, @MeasurableSet.empty _ (w 0)⟩
    · rintro B D ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨max i j, (hw (le_max_left i j) _ hi).union (hw (le_max_right i j) _ hj)⟩
    · rintro B D ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨max i j, MeasurableSet.diff (hw (le_max_left i j) _ hi) (hw (le_max_right i j) _ hj)⟩
  have hgen : (⨆ i, w i) = generateFrom R := by
    apply le_antisymm
    · exact iSup_le fun i B hB => measurableSet_generateFrom (show B ∈ R from ⟨i, hB⟩)
    · apply generateFrom_le
      rintro B ⟨i, hB⟩
      exact le_iSup w i B hB
  have hsub : (⨆ i, w i) ≤ m := iSup_le hle
  obtain ⟨B, ⟨i, hB⟩, hμ⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    Ω (⨆ i, w i) (μ.trim hsub) (isFiniteMeasure_trim hsub) R hR ⟨{univ}, countable_singleton _,
      singleton_subset_iff.mpr ⟨0, MeasurableSet.univ⟩, by simp⟩ hgen C hC ε hε
  rw [trim_measurableSet_eq hsub (MeasurableSet.symmDiff (le_iSup w i B hB) hC)] at hμ
  exact ⟨i, B, hB, hμ⟩

include hw in
theorem le_inter_of_windows (hle : ∀ i, w i ≤ m) {A : Set Ω} {c : ℝ≥0∞}
    (h : ∀ i C, MeasurableSet[w i] C → c * μ C ≤ μ (A ∩ C))
    {C : Set Ω} (hC : MeasurableSet[⨆ i, w i] C) : c * μ C ≤ μ (A ∩ C) := by
  have hsup : μ C = ⨆ b : Iio (μ C), b.val := by
    refine le_antisymm (le_of_not_gt fun hlt => ?_) (iSup_le fun b => b.property.le)
    obtain ⟨b, hb, hb'⟩ := exists_between hlt
    exact hb.not_ge (le_iSup Subtype.val (⟨b, hb'⟩ : Iio (μ C)))
  rw [hsup, ENNReal.mul_iSup]
  refine iSup_le fun b => le_of_not_gt fun hlt => ?_
  obtain ⟨i, B, hB, happrox⟩ := approx_window (μ := μ) w hw hle hC
    (lt_min (tsub_pos_of_lt b.property) (tsub_pos_of_lt hlt))
  have hsize : b.val ≤ μ B := by
    by_contra! hb
    have hh : μ C - b.val ≤ μ (C ∆ B) :=
      (tsub_le_tsub_left hb.le _).trans le_measure_symmDiff
    rw [symmDiff_comm] at hh
    exact (happrox.trans_le (min_le_left _ _)).not_ge hh
  apply (happrox.trans_le (min_le_right _ _)).not_ge
  calc
    c * b.val - μ (A ∩ C) ≤ μ (A ∩ B) - μ (A ∩ C) :=
      tsub_le_tsub_right ((mul_le_mul_right hsize c).trans (h i B hB)) _
    _ ≤ μ ((A ∩ B) ∆ (A ∩ C)) := le_measure_symmDiff
    _ ≤ μ (B ∆ C) := by
      rw [← inter_symmDiff_distrib_left]
      exact measure_mono inter_subset_right

include hw in
theorem real_le_inter_of_windows (hle : ∀ i, w i ≤ m) {A : Set Ω} {c : ℝ}
    (h : ∀ i C, MeasurableSet[w i] C → c * μ.real C ≤ μ.real (A ∩ C))
    {C : Set Ω} (hC : MeasurableSet[⨆ i, w i] C) : c * μ.real C ≤ μ.real (A ∩ C) := by
  rcases le_total c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc measureReal_nonneg).trans measureReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, ENNReal.ofReal_mul hc,
    ofReal_measureReal, ofReal_measureReal]
  refine le_inter_of_windows w hw hle (fun i B hB => ?_) hC
  simpa only [ENNReal.ofReal_mul hc, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using ENNReal.ofReal_le_ofReal (h i B hB)

include hw in
theorem ae_of_windows (hgen : (⨆ i, w i) = m) {A : Set Ω} (hA : MeasurableSet A)
    {c : ℝ≥0∞} (hc : 0 < c) (h : ∀ i C, MeasurableSet[w i] C → c * μ C ≤ μ (A ∩ C)) :
    ∀ᵐ ω ∂μ, ω ∈ A := by
  have ha := le_inter_of_windows w hw (fun i => hgen ▸ le_iSup w i) h
    (show MeasurableSet[⨆ i, w i] Aᶜ by rw [hgen]; exact hA.compl)
  rw [ae_iff]
  change μ Aᶜ = 0
  simpa [hc.ne'] using ha

include hw in
theorem real_ae_of_windows (hle : ∀ i, w i ≤ m) {A : Set Ω} (hA : MeasurableSet[⨆ i, w i] A)
    {c : ℝ} (hc : 0 < c) (h : ∀ i C, MeasurableSet[w i] C → c * μ.real C ≤ μ.real (A ∩ C)) :
    ∀ᵐ ω ∂μ, ω ∈ A := by
  have ha := real_le_inter_of_windows w hw hle h hA.compl
  rw [Set.inter_compl_self, measureReal_empty] at ha
  rw [ae_iff]
  change μ Aᶜ = 0
  by_contra hn
  exact ha.not_gt (mul_pos hc (ENNReal.toReal_pos hn (measure_ne_top _ _)))

omit [IsFiniteMeasure μ] in
/-- Summably accurate exterior approximations agree eventually almost everywhere. -/
theorem exists_measurableSet_ae_eq_of_approx {A : Set Ω} (ext : MeasurableSpace Ω)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : Set Ω, MeasurableSet[ext] B ∧ μ (B ∆ A) < ε) :
    ∃ B : Set Ω, MeasurableSet[ext] B ∧ B =ᵐ[μ] A := by
  obtain ⟨ε, hε, hs⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  choose B hB hd using fun n => h (ε n) (ENNReal.coe_pos.mpr (hε n))
  have ht : (∑' n, μ (B n ∆ A)) ≠ ∞ :=
    ((tsum_le_tsum fun n => (hd n).le).trans_lt hs).ne
  refine ⟨limsup B atTop, @MeasurableSet.measurableSet_limsup _ ext B hB,
    eventuallyEqSet_iff.mpr ?_⟩
  filter_upwards [ae_eventually_notMem (s := fun n => B n ∆ A) ht] with ω hω
  rw [mem_limsup_iff_frequently_mem]
  constructor
  · intro hfreq
    obtain ⟨n, hn, hn'⟩ := (hfreq.and_eventually hω).exists
    exact by_contra fun hna => hn' (Set.mem_symmDiff.mpr (Or.inl ⟨hn, hna⟩))
  · intro ha
    exact (hω.mono fun n hn => by_contra fun hnb =>
      hn (Set.mem_symmDiff.mpr (Or.inr ⟨ha, hnb⟩))).frequently

include hw in
/-- The shifts may depend on the approximating window. No ergodicity is needed. -/
theorem exists_measurableSet_ae_eq_of_le (hle : ∀ i, w i ≤ m) {A : Set Ω}
    (hA : MeasurableSet[⨆ i, w i] A) (ext : MeasurableSpace Ω)
    (hshift : ∀ i, ∃ T : Ω → Ω, @MeasurePreserving Ω Ω m m T μ μ ∧
      T ⁻¹' A =ᵐ[μ] A ∧ @Measurable Ω Ω ext (w i) T) :
    ∃ B : Set Ω, MeasurableSet[ext] B ∧ B =ᵐ[μ] A := by
  let _ : MeasurableSpace Ω := m
  apply exists_measurableSet_ae_eq_of_approx ext
  intro ε hε
  obtain ⟨i, B, hB, hd⟩ := approx_window (μ := μ) w hw hle hA hε
  obtain ⟨T, hT, hinv, hwin⟩ := hshift i
  have hm : MeasurableSet (B ∆ A) :=
    MeasurableSet.symmDiff (hle i _ hB) (iSup_le hle _ hA)
  refine ⟨T ⁻¹' B, hwin hB, ?_⟩
  calc
    μ ((T ⁻¹' B) ∆ A) = μ ((T ⁻¹' B) ∆ (T ⁻¹' A)) :=
      measure_congr (EventuallyEqSet.symmDiff .rfl hinv.symm)
    _ = μ (B ∆ A) := by rw [← preimage_symmDiff, hT.measure_preimage hm.nullMeasurableSet]
    _ < ε := hd

theorem exists_measurableSet_ae_eq {A : Set Ω} (hA : MeasurableSet A)
    (windows : ℕ → MeasurableSpace Ω) (hmono : Monotone windows)
    (hgen : (⨆ i, windows i) = m) (ext : MeasurableSpace Ω)
    (hshift : ∀ i, ∃ T : Ω → Ω, @MeasurePreserving Ω Ω m m T μ μ ∧
      T ⁻¹' A =ᵐ[μ] A ∧ @Measurable Ω Ω ext (windows i) T) :
    ∃ B : Set Ω, MeasurableSet[ext] B ∧ B =ᵐ[μ] A :=
  exists_measurableSet_ae_eq_of_le (m := m) windows hmono (fun i => hgen ▸ le_iSup windows i)
    (by rw [hgen]; exact hA) ext hshift

end StatMech.InvariantTail
