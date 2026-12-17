module

public import StatMech.Analysis.NormGrowth
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! An exponent bound for locally holomorphic norms with finitely many bounded punctures.
A power of the profile times a linear factor removes one puncture at a time.
No analytic extension of the vector or continuity of its norm at a puncture is needed. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech

/-- A continuous profile touched from below by the modulus of a holomorphic scalar. -/
def SupportedAt (u : ℂ → ℝ) (z : ℂ) : Prop :=
  ContinuousAt u z ∧ ∃ f : ℂ → ℂ, ‖f z‖ = u z ∧
    (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) ∧ ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ u w

variable {u : ℂ → ℝ} {z : ℂ}

theorem SupportedAt.of_local_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℂ → F} (hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w)
    (he : ∀ᶠ w in 𝓝 z, u w = ‖g w‖) : SupportedAt u z := by
  obtain ⟨l, hl, hlz⟩ := exists_dual_vector'' ℂ (g z)
  refine ⟨hd.self_of_nhds.continuousAt.norm.congr_of_eventuallyEq he, l ∘ g, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hlz, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), he.self_of_nhds]
  · exact hd.mono fun w hw => l.differentiableAt.comp w hw
  · filter_upwards [he] with w hw
    simpa only [hw, one_mul, Function.comp_apply] using l.le_of_opNorm_le hl (g w)

theorem SupportedAt.peak (h : SupportedAt u z) (hm : ∀ w, u w ≤ u z) :
    ∀ᶠ w in 𝓝 z, u w = u z := by
  obtain ⟨_, f, he, hd, hl⟩ := h
  have hmax : IsLocalMax (norm ∘ f) z :=
    hl.mono fun w hw => (hw.trans (hm w)).trans_eq he.symm
  filter_upwards [hl, Complex.norm_eventually_eq_of_isLocalMax hd hmax] with w hw h'
  exact le_antisymm (hm w) ((h'.trans he).symm.le.trans hw)

/-- A barrier that vanishes at a bounded puncture a. -/
def barrier (u : ℂ → ℝ) (a : ℂ) (m : ℕ) (w : ℂ) := ‖w - a‖ * u w ^ m

theorem SupportedAt.barrier (h : SupportedAt u z) (a : ℂ) (m : ℕ) :
    SupportedAt (StatMech.barrier u a m) z := by
  obtain ⟨hc, f, he, hd, hl⟩ := h
  refine ⟨((continuousAt_id.sub continuousAt_const).norm.mul (hc.pow m)),
    fun w => (w - a) * f w ^ m, ?_, ?_, ?_⟩
  · simp only [norm_mul, norm_pow, he, StatMech.barrier]
  · filter_upwards [hd] with w hw
    exact ((differentiableAt_id.sub_const a).mul (hw.fun_pow m))
  · filter_upwards [hl] with w hw
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw m) (norm_nonneg _)

theorem barrier_at_puncture (hu : ∀ w, 0 ≤ u w) {a : ℂ} {M : ℝ}
    (hb : ∀ᶠ w in 𝓝 a, u w ≤ M) (m : ℕ) : SupportedAt (barrier u a m) a := by
  have h0 : barrier u a m a = 0 := by simp [barrier]
  have hn (w : ℂ) : 0 ≤ barrier u a m w :=
    mul_nonneg (norm_nonneg _) (pow_nonneg (hu w) _)
  refine ⟨?_, fun _ => 0, by simp [h0], Eventually.of_forall fun _ =>
    differentiableAt_const _, Eventually.of_forall fun w => by simpa using hn w⟩
  change Tendsto _ _ (𝓝 (barrier u a m a))
  rw [h0]
  have ht : Tendsto (fun w : ℂ => ‖w - a‖ * M ^ m) (𝓝 a) (𝓝 0) := by
    simpa using ((continuousAt_id (x := a)).sub (continuousAt_const (y := a))).norm.tendsto.mul_const (M ^ m)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall hn)
  exact hb.mono fun w hw =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu w) hw m) (norm_nonneg _)

theorem barrier_growth (hu : ∀ w, 0 ≤ u w) {K d : ℝ}
    (hg : ∀ᶠ w in cocompact ℂ, u w ≤ K * ‖w‖ ^ d) (a : ℂ) (m : ℕ) :
    ∀ᶠ w in cocompact ℂ, barrier u a m w ≤ (2 * K ^ m) * ‖w‖ ^ (1 + d * m) := by
  filter_upwards [hg, (tendsto_norm_cocompact_atTop (E := ℂ)).eventually
    (eventually_gt_atTop ‖a‖)] with w hw ha
  have hp := (norm_nonneg a).trans_lt ha
  have hl : ‖w - a‖ ≤ 2 * ‖w‖ := (norm_sub_le w a).trans (by linarith)
  rw [Real.rpow_add hp, Real.rpow_one, Real.rpow_mul_natCast hp.le]
  calc
    _ ≤ (2 * ‖w‖) * (K * ‖w‖ ^ d) ^ m :=
      mul_le_mul hl (pow_le_pow_left₀ (hu w) hw m) (pow_nonneg (hu w) _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- A nonzero profile with a local support at every point cannot decay at infinity. -/
theorem SupportedAt.exponent_nonneg (hs : ∀ w, SupportedAt u w) (hne : ∃ w, 0 < u w)
    {K d : ℝ} (hg : ∀ᶠ w in cocompact ℂ, u w ≤ K * ‖w‖ ^ d) : 0 ≤ d :=
  exponent_nonneg_of_peak (continuous_iff_continuousAt.mpr fun w => (hs w).1)
    (fun w => (hs w).peak) hne hg

/-- A finite exceptional set needs only local bounds. The positive point must be regular. -/
theorem punctured_exponent_nonneg (S : Finset ℂ) (hu : ∀ w, 0 ≤ u w)
    (hs : ∀ w ∉ S, SupportedAt u w)
    (hb : ∀ a ∈ S, ∃ M : ℝ, ∀ᶠ w in 𝓝 a, u w ≤ M)
    (hne : ∃ w ∉ S, 0 < u w) {K d : ℝ}
    (hg : ∀ᶠ w in cocompact ℂ, u w ≤ K * ‖w‖ ^ d) : 0 ≤ d := by
  classical
  induction S using Finset.induction_on generalizing u K d with
  | empty =>
    obtain ⟨w, _, hw⟩ := hne
    exact SupportedAt.exponent_nonneg (fun t => hs t (by simp)) ⟨w, hw⟩ hg
  | @insert a S _ ih =>
    by_contra! hd
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / -d)
    have hneg : 1 + d * (m : ℝ) < 0 := by
      have h := (div_lt_iff₀ (neg_pos.mpr hd)).mp hm
      linarith
    apply hneg.not_ge
    refine ih (u := barrier u a m) ?_ ?_ ?_ ?_ (barrier_growth hu hg a m)
    · exact fun w => mul_nonneg (norm_nonneg _) (pow_nonneg (hu w) _)
    · intro w hw
      by_cases hwa : w = a
      · subst w
        obtain ⟨M, hM⟩ := hb a (Finset.mem_insert_self a S)
        exact barrier_at_puncture hu hM m
      exact (hs w (by simp [hwa, hw])).barrier a m
    · intro b hbs
      obtain ⟨M, hM⟩ := hb b (Finset.mem_insert_of_mem hbs)
      have hc : ContinuousAt (fun w : ℂ => ‖w - a‖ * M ^ m) b :=
        (continuousAt_id.sub continuousAt_const).norm.mul continuousAt_const
      refine ⟨‖b - a‖ * M ^ m + 1, ?_⟩
      filter_upwards [hM, hc.eventually (gt_mem_nhds (lt_add_one (‖b - a‖ * M ^ m)))]
        with w hw hw'
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu w) hw m)
        (norm_nonneg (w - a))).trans hw'.le
    · obtain ⟨w, hw, hp⟩ := hne
      simp only [Finset.mem_insert, not_or] at hw
      exact ⟨w, hw.2, mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw.1)) (pow_pos hp m)⟩

end StatMech
