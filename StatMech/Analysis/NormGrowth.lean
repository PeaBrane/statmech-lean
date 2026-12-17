module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A maximum principle for single-valued norms of locally branched holomorphic vectors. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech

/-- A chart may be ramified. The scalar norm, unlike the vector, must descend. -/
def NormCharts (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (u : ℂ → ℝ) : Prop :=
  ∀ z, ∃ (π : ℂ → ℂ) (g : ℂ → F), π 0 = z ∧ IsOpenMap π ∧
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℂ g t) ∧ ∀ᶠ t in 𝓝 0, u (π t) = ‖g t‖

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {u : ℂ → ℝ}

lemma NormCharts.constant_near_peak (charts : NormCharts F u) {z : ℂ}
    (h : ∀ w, u w ≤ u z) : ∀ᶠ w in 𝓝 z, u w = u z := by
  obtain ⟨π, g, rfl, ho, hd, he⟩ := charts z
  have hm : IsLocalMax (norm ∘ g) 0 := by
    show ∀ᶠ t in 𝓝 0, ‖g t‖ ≤ ‖g 0‖
    filter_upwards [he] with t ht
    rw [← ht, ← he.self_of_nhds]
    exact h _
  have hn := Complex.norm_eventually_eq_of_isLocalMax hd hm
  have hp : ∀ᶠ t in 𝓝 0, u (π t) = u (π 0) := by
    filter_upwards [he, hn] with t ht hgt
    rw [ht, hgt, he.self_of_nhds]
  exact Filter.mem_of_superset (ho.image_mem_nhds hp) (by
    rintro _ ⟨t, ht, rfl⟩
    exact ht)

/-- On the plane a continuous profile with locally constant global peaks cannot
have a positive value and decay to zero at infinity. -/
theorem exponent_nonneg_of_peak (hc : Continuous u)
    (peak : ∀ z, (∀ w, u w ≤ u z) → ∀ᶠ w in 𝓝 z, u w = u z)
    (hne : ∃ z, 0 < u z) {K d : ℝ}
    (hg : ∀ᶠ z in cocompact ℂ, u z ≤ K * ‖z‖ ^ d) : 0 ≤ d := by
  by_contra! hd
  obtain ⟨z, hz⟩ := hne
  have hlim : Tendsto (fun z : ℂ => K * ‖z‖ ^ d) (cocompact ℂ) (𝓝 0) := by
    have ht := tendsto_rpow_neg_atTop (neg_pos.mpr hd)
    simpa only [neg_neg, Function.comp_def, mul_zero] using
      (ht.comp (tendsto_norm_cocompact_atTop (E := ℂ))).const_mul K
  have hsmall : ∀ᶠ w in cocompact ℂ, u w < u z := by
    filter_upwards [hg, hlim.eventually (gt_mem_nhds hz)] with w h₁ h₂
    exact lt_of_le_of_lt h₁ h₂
  obtain ⟨s, hs, hsub⟩ := mem_cocompact.mp hsmall
  have hzs : z ∈ s := by
    by_contra h
    exact lt_irrefl (u z) (hsub h)
  obtain ⟨a, _, ham⟩ := hs.exists_isMaxOn ⟨z, hzs⟩ hc.continuousOn
  have hmax (w : ℂ) : u w ≤ u a := by
    by_cases hw : w ∈ s
    · exact ham hw
    exact (le_of_lt (show u w < u z from hsub hw)).trans (ham hzs)
  have hcl : IsClopen {w | u w = u a} := by
    refine ⟨isClosed_eq hc continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro w hw
    change u w = u a at hw
    exact (peak w (fun t => (hmax t).trans_eq hw.symm)).mono
      (fun _ h => h.trans hw)
  obtain ⟨b, hb⟩ := hsmall.exists
  have heq : u b = u a := Set.eq_univ_iff_forall.mp (hcl.eq_univ ⟨a, rfl⟩) b
  exact hb.not_ge ((hmax z).trans_eq heq.symm)

/-- An upper power bound at infinity for a nonzero continuous norm cannot decay. -/
theorem NormCharts.exponent_nonneg (charts : NormCharts F u) (hc : Continuous u)
    (hne : ∃ z, 0 < u z) {K d : ℝ}
    (hg : ∀ᶠ z in cocompact ℂ, u z ≤ K * ‖z‖ ^ d) : 0 ≤ d :=
  exponent_nonneg_of_peak hc (fun _ => charts.constant_near_peak) hne hg

/-- The global sub-mean inequality makes sense even for a scalar extension
that is not given in holomorphic charts at exceptional points. -/
def CircleMeans (u : ℂ → ℝ) : Prop :=
  ∀ z : ℂ, ∀ r : ℝ, 0 < r → CircleIntegrable u z r ∧ u z ≤ Real.circleAverage u z r

theorem CircleMeans.exponent_nonneg (hm : CircleMeans u) (hne : ∃ z, 0 < u z)
    {K d : ℝ} (hg : ∀ᶠ z in cocompact ℂ, u z ≤ K * ‖z‖ ^ d) : 0 ≤ d := by
  by_contra! hd
  obtain ⟨z, hz⟩ := hne
  have hlim : Tendsto (fun z : ℂ => K * ‖z‖ ^ d) (cocompact ℂ) (𝓝 0) := by
    have ht := tendsto_rpow_neg_atTop (neg_pos.mpr hd)
    simpa only [neg_neg, Function.comp_def, mul_zero] using
      (ht.comp (tendsto_norm_cocompact_atTop (E := ℂ))).const_mul K
  have hsml : ∀ᶠ w in cocompact ℂ, u w ≤ u z / 2 := by
    filter_upwards [hg, hlim.eventually (gt_mem_nhds (half_pos hz))] with w h₁ h₂
    exact (lt_of_le_of_lt h₁ h₂).le
  obtain ⟨s, hs, hsub⟩ := mem_cocompact.mp hsml
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall z
  obtain ⟨r, hr⟩ := exists_gt (max 0 R)
  have hr0 := (le_max_left 0 R).trans_lt hr
  obtain ⟨hi, hav⟩ := hm z r hr0
  apply (half_lt_self hz).not_ge
  apply hav.trans
  apply Real.circleAverage_mono_on_of_le_circle hi
  intro w hw
  apply hsub
  intro hws
  have hwR := Metric.mem_closedBall.mp (hR hws)
  rw [Metric.mem_sphere.mp hw, abs_of_pos hr0] at hwR
  exact ((le_max_right 0 R).trans_lt hr).not_ge hwR

end StatMech
