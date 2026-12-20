module

public import StatMech.CFT.Reflection.Dilation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strong continuity and injectivity of radial dilation

Convergence on the generating pair words determines strong convergence because
the dilation operators are contractions. The limit from below at radius one is
the identity. A vector killed by a positive radius is also killed by every
iterated square root of that radius, hence vanishes.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.ThreeState.ThermalPair.PairSpace

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Strong convergence of eventual contractions can be tested on a total family. -/
theorem tendsto_of_total {ι : Type*} {l : Filter ι} {S : Set H}
    (hd : Dense (Submodule.span ℂ S : Set H))
    (D : ι → H →L[ℂ] H) (hD : ∀ᶠ r in l, ‖D r‖ ≤ 1) (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (h : ∀ x ∈ S, Tendsto (fun r ↦ D r x) l (𝓝 (T x))) (x : H) :
    Tendsto (fun r ↦ D r x) l (𝓝 (T x)) := by
  have lim (y : H) (hy : y ∈ Submodule.span ℂ S) :
      Tendsto (fun r ↦ D r y) l (𝓝 (T y)) := by
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simpa using (tendsto_const_nhds (x := (0 : H)) (f := l))
    | add y z _ _ hy hz => simpa only [map_add] using hy.add hz
    | smul c y _ hy => simpa only [map_smul] using hy.const_smul c
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨y, hy, hxy⟩ := hd.exists_dist_lt x hp
  have near (U : H →L[ℂ] H) (hu : ‖U‖ ≤ 1) : dist (U x) (U y) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (U.le_of_opNorm_le hu _).trans_lt (by simpa [dist_eq_norm] using hxy)
  filter_upwards [Metric.tendsto_nhds.mp (lim y hy) _ hp, hD] with r hr hb
  apply (dist_triangle4 _ (D r y) (T y) _).trans_lt
  rw [dist_comm (T y)]
  linarith [near (D r) hb, near T hT]

variable [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {W : ℂ → ℂ → H} (A : SquareBox.ArmInput) (R : PairSpace A.F W K)
  (hu : NeutralPairUpper A.F)

private theorem strong_limit {l : Filter ℝ} {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hl : Tendsto id l (𝓝 s))
    (hp : ∀ᶠ r in l, r ∈ Set.Ioo (0 : ℝ) 1)
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (ht : ∀ x y, Interior x y → T (W x y) = (↑(s ^ ((4 : ℝ) / 15)) : ℂ) • W (s * x) (s * y))
    (w : H) : Tendsto (fun r ↦ R.dilation A hu r w) l (𝓝 (T w)) := by
  refine tendsto_of_total R.dense_interior _ (.of_forall (R.dilation_norm A hu)) T hT ?_ w
  rintro _ ⟨x, y, h, rfl⟩
  have hq : Interior (s * x) (s * y) := by
    rcases hs'.eq_or_lt with he | hlt
    · simpa [he] using h
    exact h.scaled hs hlt
  have hw := (R.continuity (s * x, s * y) ⟨hq.left, hq.right, hq.ne⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(hl.ofReal.mul_const x).prodMk_nhds (hl.ofReal.mul_const y),
      hp.mono fun _ hr ↦ by
        have hi := h.scaled hr.1 hr.2
        exact ⟨hi.left, hi.right, hi.ne⟩⟩)
  rw [ht x y h]
  exact ((hl.rpow_const (Or.inl hs.ne')).ofReal.smul hw).congr'
    (hp.mono fun r hr ↦ (R.dilation_interior A hu h r hr.1 hr.2).symm)

/-- Strong continuity at all radii strictly between zero and one. -/
theorem dilation_continuous (w : H) :
    ContinuousOn (fun r ↦ R.dilation A hu r w) (Set.Ioo (0 : ℝ) 1) := by
  intro s hs
  refine strong_limit A R hu hs.1 hs.2.le (tendsto_id.mono_left nhdsWithin_le_nhds)
    self_mem_nhdsWithin _ (R.dilation_norm A hu s) ?_ w
  exact fun _ _ h ↦ R.dilation_interior A hu h s hs.1 hs.2

/-- The limit of the open-interval action at the outer boundary is the identity. -/
theorem dilation_tendsto_one (w : H) :
    Tendsto (fun r ↦ R.dilation A hu r w) (𝓝[<] 1) (𝓝 w) := by
  refine strong_limit A R hu zero_lt_one le_rfl (tendsto_id.mono_left nhdsWithin_le_nhds)
    ?_ (ContinuousLinearMap.id ℂ H) ContinuousLinearMap.norm_id_le ?_ w
  · exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      self_mem_nhdsWithin
  · simp

theorem dilation_injective (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    Function.Injective (R.dilation A hu r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  let t (n : ℕ) := r ^ ((1 / 2 : ℝ) ^ n)
  have hpos (n) : 0 < t n := Real.rpow_pos_of_pos hr _
  have hlt (n) : t n < 1 := Real.rpow_lt_one hr.le hr' (by positivity)
  have ht : Tendsto t atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hlt⟩
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := r)).rpow hlim (Or.inl hr.ne')
  have vanish (n : ℕ) : R.dilation A hu (t n) w = 0 := by
    induction n with
    | zero => simpa [t] using hw
    | succ n ih =>
      have he : t (n + 1) * t (n + 1) = t n := by
        unfold t
        rw [← Real.rpow_add hr, pow_succ, ← mul_add, add_halves, mul_one]
      have h := (R.dilation_selfAdjoint A hu _ (hpos (n + 1)) (hlt _)).isSymmetric
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [← he, R.dilation_mul A hu _ _ (hpos _) (hlt _) (hpos _) (hlt _),
        ContinuousLinearMap.comp_apply] at ih
      exact (h w _).trans (by simpa using congrArg (fun z ↦ ⟪w, z⟫_ℂ) ih)
  exact tendsto_nhds_unique_of_eventuallyEq ((R.dilation_tendsto_one A hu w).comp ht)
    tendsto_const_nhds (Eventually.of_forall vanish)

theorem dilation_denseRange (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    DenseRange (R.dilation A hu r) := by
  have h : (R.dilation A hu r).toLinearMap.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (R.dilation_selfAdjoint A hu r hr hr'),
      LinearMap.ker_eq_bot]
    exact R.dilation_injective A hu r hr hr'
  exact fun x ↦ (show x ∈ (R.dilation A hu r).toLinearMap.range.topologicalClosure by simp [h])

end StatMech.ThreeState.ThermalPair.PairSpace
