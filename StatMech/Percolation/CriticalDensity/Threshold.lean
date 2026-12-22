module

public import StatMech.Percolation.CriticalDensity.ThresholdRenorm
public import StatMech.Percolation.LongRange.Supercritical

/-!
# The infinite cluster at the critical point of inverse-square percolation

Pairs `{x, y}` of integers are open with probability `1 - exp (-β J |x - y|)`, where `J` is summable
and `d ^ 2 J d → B > 0`.

* `exists_theta_pos`: percolation occurs for some `β ≥ 0`.
* `critical_mul_theta_sq_le_of_dense_cluster`: the density `θ` of the infinite cluster at the
  critical point satisfies `β_c B θ(β_c) ^ 2 ≤ 1`, provided that above this value one internal
  cluster fills long intervals evenly.

Both follow from the renormalization `theta_pos_of_dense_block`, which needs one dense block of
fixed length.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open OAI.ProductCylinder (law)
open Peapods.LongRange (Config)
namespace StatMech.Excess

variable {J : ℕ → ℝ≥0}

namespace Threshold

open ThresholdBlocks ThresholdLayers ThresholdRenorm

/-- The event that one internal cluster of `{0, …, L - 1}` fills all `m` cells at density `t`. -/
def denseEvent (L m : ℕ) (t : ℝ) : Set (Config 1) :=
  {ω | ∃ x : Fin L, ∀ u < m, Fills L m t ω x u}

theorem measurableSet_denseEvent (L m : ℕ) (t : ℝ) : MeasurableSet (denseEvent L m t) :=
  measurable_see 0 L (Set.toFinite {ξ | Dense L m t ξ}).measurableSet

/-- The probability of a dense block is continuous in `β`. -/
theorem continuous_denseEvent (J : ℕ → ℝ≥0) (L m : ℕ) (t : ℝ) :
    Continuous fun β : ℝ≥0 ↦ (lineLaw (β • J)).real (denseEvent L m t) := by
  have h (β : ℝ≥0) : (lineLaw (β • J)).real (denseEvent L m t) =
      bitMean (fun e ↦ rate (β • J) L e) fun ξ ↦ if Dense L m t ξ then 1 else 0 :=
    lineLaw_see (β • J) 0 L (Dense L m t)
  simp only [h, bitMean, weight, rate, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  refine continuous_finsetSum _ fun ξ _ ↦ (continuous_finsetProd _ fun e _ ↦ ?_).mul
    continuous_const
  split_ifs <;> fun_prop

/-- A pair of rate `r` is closed with probability `exp (-r)`. -/
theorem lineLaw_closed (K : ℕ → ℝ≥0) (L : ℕ) (e : IntervalEdge L) :
    (lineLaw K).real {ω | see 0 L ω e = false} = Real.exp (-rate K L e) := by
  have hm : MeasurableSet {ω : Config 1 | see 0 L ω e = true} :=
    measurableSet_eq_fun ((measurable_pi_apply e).comp (measurable_see 0 L)) measurable_const
  have hc : {ω : Config 1 | see 0 L ω e = false} = {ω | see 0 L ω e = true}ᶜ := by
    ext ω
    simp
  have hp : (lineLaw K).real {ω | see 0 L ω e = true} = 1 - Real.exp (-rate K L e) := by
    refine (map_measureReal_apply (s := {ξ : IntervalEdge L → Bool | ξ e = true})
      (measurable_see 0 L) (Set.toFinite _).measurableSet).symm.trans ?_
    rw [lineLaw_map_see]
    have := law_exists (fun e ↦ openProb (rate K L e)) {e}
    simpa [openProb, Bond.activation] using this
  rw [hc, probReal_compl_eq_one_sub hm, hp]
  ring

/-- If all pairs at distance at least `n₀` in an interval with more than `2 n₀` points are open,
then the interval is one cluster. -/
theorem mem_denseEvent_of_open {L m n₀ : ℕ} (hn : 0 < n₀) (hL : 2 * n₀ < L) {ω : Config 1}
    (h : ∀ e : IntervalEdge L, n₀ ≤ separation e → see 0 L ω e = true) :
    ω ∈ denseEvent L m 1 := by
  have hopen (x y : Fin L) (hxy : (x : ℕ) + n₀ ≤ y) :
      (interval L).Linked (openBonds (see 0 L ω)) x y := by
    have hlt : x < y := Fin.lt_def.mpr (by omega)
    refine (interval L).edge_linked _ (e := ⟨(x, y), hlt⟩) (mem_filter.mpr ⟨mem_univ _, h _ ?_⟩)
    simp only [separation]
    omega
  have hall (y : Fin L) : (interval L).Linked (openBonds (see 0 L ω)) ⟨0, by omega⟩ y := by
    by_cases hy : n₀ ≤ y
    · exact hopen _ _ (by simpa using hy)
    · have h1 := hopen ⟨0, by omega⟩ ⟨L - 1, by omega⟩ (by simp only; omega)
      have h2 := hopen y ⟨L - 1, by omega⟩ (by simp only; omega)
      exact h1.trans h2.symm
  refine ⟨⟨0, by omega⟩, fun u _ ↦ ?_⟩
  have huniv : internalCluster L ω ⟨0, by omega⟩ = univ :=
    filter_true_of_mem fun y _ ↦ hall y
  rw [Fills, huniv, univ_inter, one_mul]

/-- If `J d > 0` for `d ≥ n₀`, an interval with more than `2 n₀` points becomes one cluster as
`β → ∞`. -/
theorem tendsto_denseEvent {L m n₀ : ℕ} (hn : 0 < n₀) (hL : 2 * n₀ < L)
    (hJ : ∀ d ≥ n₀, 0 < J d) :
    Tendsto (fun β : ℝ≥0 ↦ (lineLaw (β • J)).real (denseEvent L m 1)) atTop (𝓝 1) := by
  let S : Finset (IntervalEdge L) := univ.filter fun e ↦ n₀ ≤ separation e
  have hlow (β : ℝ≥0) : 1 - ∑ e ∈ S, Real.exp (-(β * J (separation e))) ≤
      (lineLaw (β • J)).real (denseEvent L m 1) := by
    have hsub : (denseEvent L m 1)ᶜ ⊆ ⋃ e ∈ S, {ω | see 0 L ω e = false} := fun ω hω ↦ by
      by_contra hno
      refine hω (mem_denseEvent_of_open hn hL fun e he ↦ ?_)
      by_contra hcl
      refine hno (Set.mem_iUnion₂.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩, ?_⟩)
      simpa using hcl
    have h1 := (measureReal_mono hsub (measure_ne_top (lineLaw (β • J)) _)).trans
      (measureReal_biUnion_finset_le _ _)
    rw [probReal_compl_eq_one_sub (measurableSet_denseEvent L m 1)] at h1
    simp only [lineLaw_closed, rate, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] at h1
    linarith
  have hlim : Tendsto (fun β : ℝ≥0 ↦ 1 - ∑ e ∈ S, Real.exp (-(β * J (separation e) : ℝ))) atTop
      (𝓝 (1 - ∑ _e ∈ S, 0)) := by
    refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun e he ↦ ?_)
    have hpos : (0 : ℝ) < J (separation e) := NNReal.coe_pos.mpr (hJ _ (mem_filter.mp he).2)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_mul_const hpos)
  rw [sum_const_zero, sub_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow
    fun _ ↦ measureReal_le_one

/-- For large distances `d ^ 2 J d` exceeds any number below its limit. -/
theorem exists_forall_le {B B' : ℝ} (hB : B' < B)
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop (𝓝 B)) :
    ∃ n₀ : ℕ, ∀ d ≥ n₀, B' ≤ (d : ℝ) ^ 2 * J d :=
  eventually_atTop.mp ((hlim.eventually_const_lt hB).mono fun _ h ↦ h.le)

end Threshold

open Threshold

/-- Percolation occurs at some inverse temperature: for summable `J` with `d ^ 2 J d → B > 0` there
is `β ≥ 0` at which the cluster of `0` is infinite with positive probability. -/
theorem exists_theta_pos (hJ : Summable J) {B : ℝ} (hB : 0 < B)
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop (𝓝 B)) :
    ∃ β : ℝ, 0 ≤ β ∧ 0 < (kernel J hJ).theta β := by
  obtain ⟨pstar, m₀, h1, h⟩ := theta_pos_of_dense_block one_lt_two
  obtain ⟨n₁, hn₁⟩ := exists_forall_le (half_lt_self hB) hlim
  set n₀ := max n₁ 1
  set m := max m₀ 1
  have hn0 : 0 < n₀ := one_pos.trans_le (le_max_right n₁ 1)
  have hm0 : 0 < m := one_pos.trans_le (le_max_right m₀ 1)
  have hn (d : ℕ) (hd : n₀ ≤ d) : B / 2 ≤ (d : ℝ) ^ 2 * J d := hn₁ d ((le_max_left _ _).trans hd)
  have hpos (d : ℕ) (hd : n₀ ≤ d) : 0 < J d := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have := hn d hd
    rw [h0] at this
    simp only [NNReal.coe_zero, mul_zero] at this
    linarith
  have hL : 2 * n₀ < 4 * n₀ * m := by nlinarith
  have hev := ((tendsto_denseEvent (m := m) hn0 hL hpos).eventually_const_lt h1).and
    ((NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually_ge_atTop (4 / B))
  obtain ⟨β, hβ, hβB⟩ := hev.exists
  refine ⟨β, β.2, ?_⟩
  rw [← theta_smul hJ]
  refine h (β • J) (4 * n₀ * m) m n₀ 2 1 (le_max_left _ _) hm0 (dvd_mul_left _ _) (by positivity)
    (by nlinarith) zero_le_one (by norm_num) (fun d hd ↦ ?_) hβ.le
  have h2 := hn d hd
  have h3 : 4 / B * (B / 2) = 2 := by
    field_simp
    norm_num
  calc (2 : ℝ) = 4 / B * (B / 2) := h3.symm
    _ ≤ β * ((d : ℝ) ^ 2 * J d) := by
        refine mul_le_mul hβB h2 (by positivity) β.2
    _ = _ := by
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
        ring

/-- **Upper bound at the critical point, from evenly filled intervals.** Assume that for every
summable `K` with `d ^ 2 K d → β` and `β θ_K ^ 2 > 1` there are scales `2 ^ k s → ∞` on which, with
probability tending to `1`, one internal cluster of `{0, …, 2 ^ k s - 1}` has density at least `t`
in all of its `m` cells, for all `m` and all `t < θ_K`. Consider percolation on `ℤ` with
probabilities `1 - exp (-β J |x - y|)`, where `J` is summable and `d ^ 2 J d → B > 0`. Then the
density `θ` of the infinite cluster at the critical point satisfies `β_c B θ(β_c) ^ 2 ≤ 1`. -/
theorem critical_mul_theta_sq_le_of_dense_cluster
    (hdense : ∀ (K : ℕ → ℝ≥0) (β : ℝ), Summable K →
      Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop (𝓝 β) → 1 < β * theta K ^ 2 →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ m, 1 ≤ m → ∀ t < theta K,
        Tendsto (fun s ↦ (lineLaw K).real
          {ω | ∃ x : Fin (2 ^ k s), ∀ i < m, Fills (2 ^ k s) m t ω x i}) atTop (𝓝 1))
    (hJ : Summable J) {B : ℝ} (hB : 0 < B)
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop (𝓝 B)) :
    (kernel J hJ).critical * B * (kernel J hJ).theta (kernel J hJ).critical ^ 2 ≤ 1 := by
  by_contra! hlt
  set c := (kernel J hJ).critical
  set θ := (kernel J hJ).theta c
  have hc0 : 0 ≤ c := Real.sInf_nonneg fun _ h ↦ h.1
  have hc : 0 < c := hc0.lt_of_ne fun h ↦ by
    rw [← h] at hlt
    norm_num at hlt
  have hθ : 0 < θ := lt_of_le_of_ne measureReal_nonneg fun h ↦ by
    rw [← h] at hlt
    norm_num at hlt
  obtain ⟨a, ha, haX⟩ := exists_between hlt
  -- Shrink `c`, `B` and `θ` by a common factor `s < 1`.
  obtain ⟨s, hs, hs0, hs1⟩ : ∃ s : ℝ, a < s ^ 4 * (c * B * θ ^ 2) ∧ 0 < s ∧ s < 1 := by
    have hcont : Tendsto (fun s : ℝ ↦ s ^ 4 * (c * B * θ ^ 2)) (𝓝[<] 1)
        (𝓝 (1 ^ 4 * (c * B * θ ^ 2))) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 4 * (c * B * θ ^ 2)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    rw [one_pow, one_mul] at hcont
    exact ((hcont.eventually_const_lt haX).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨pstar, m₀, h1, h⟩ := theta_pos_of_dense_block ha
  obtain ⟨n₀, hn₀⟩ := exists_forall_le (show s * B < B by nlinarith) hlim
  have hcθ : theta (c.toNNReal • J) = θ := by rw [theta_smul hJ, Real.coe_toNNReal c hc0]
  have hK : Summable (c.toNNReal • J) := hJ.const_smul c.toNNReal
  have hKlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * (c.toNNReal • J) d) atTop (𝓝 (c * B)) := by
    refine (hlim.const_mul c).congr fun d ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal c hc0]
    ring
  obtain ⟨k, hk, hk1⟩ := hdense _ _ hK hKlim (by rwa [hcθ])
  have hm0 : 0 < 2 ^ m₀ := by positivity
  have hev := ((hk1 (2 ^ m₀) hm0 (s * θ) (by rw [hcθ]; nlinarith)).eventually_const_lt h1).and
    (hk.tendsto_atTop.eventually_ge_atTop (n₀ * 2 ^ m₀ + m₀))
  obtain ⟨S, hS, hSk⟩ := hev.exists
  have hL : n₀ * 2 ^ m₀ ≤ 2 ^ k S := by
    have := (k S).lt_two_pow_self
    omega
  -- The probability of a dense block of this length is still above `pstar` a little below `c`.
  have hcont : Tendsto (fun r : ℝ ↦ (lineLaw (r.toNNReal • J)).real
      (denseEvent (2 ^ k S) (2 ^ m₀) (s * θ))) (𝓝[<] c)
      (𝓝 ((lineLaw (c.toNNReal • J)).real (denseEvent (2 ^ k S) (2 ^ m₀) (s * θ)))) :=
    (((continuous_denseEvent J _ _ _).comp continuous_real_toNNReal).tendsto c).mono_left
      nhdsWithin_le_nhds
  obtain ⟨r, hr, hrs, hrc⟩ := ((hcont.eventually_const_lt hS).and
    (Ioo_mem_nhdsLT (show s * c < c by nlinarith))).exists
  have hr0 : 0 ≤ r := (mul_pos hs0 hc).le.trans hrs.le
  have hpos := h (r.toNNReal • J) (2 ^ k S) (2 ^ m₀) n₀ (s * c * (s * B)) (s * θ)
    m₀.lt_two_pow_self.le hm0 (pow_dvd_pow 2 (by omega)) (by positivity) hL (by positivity)
    (by
      refine hs.le.trans (le_of_eq ?_)
      ring)
    (fun d hd ↦ by
      calc s * c * (s * B) ≤ r * ((d : ℝ) ^ 2 * J d) :=
            mul_le_mul hrs.le (hn₀ d hd) (by positivity) hr0
        _ = _ := by
            simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal r hr0]
            ring)
    hr.le
  rw [theta_smul hJ, Real.coe_toNNReal r hr0] at hpos
  exact absurd ((kernel J hJ).critical_le hr0 hpos) hrc.not_ge

end StatMech.Excess
