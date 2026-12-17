module

public import StatMech.CFT.HalfTurn
public import StatMech.Analysis.ODEBasis
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FinCases

/-!
# A basis on the overlap of the zero and one collision charts

Testing the explicit functions along just the positive radius suffices.
After the pole is cleared a sequence of zeros tending to zero determines
the holomorphic germ on the whole cover.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Matrix
namespace StatMech.ThreeState.FourSpin

def lens : Set ℂ := {z | ‖z‖ < 1 ∧ ‖1 - z‖ < 1}

theorem lens_reflect {z : ℂ} (hz : z ∈ lens) : 1 - z ∈ lens :=
  ⟨hz.2, by simpa using hz.1⟩

theorem lens_open : IsOpen lens :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const)

theorem lens_connected : IsPreconnected lens := by
  have he : lens = Metric.ball (0:ℂ) 1 ∩ Metric.ball (1:ℂ) 1 := by
    ext z
    simp [lens, Metric.mem_ball, dist_eq_norm, norm_sub_rev (1:ℂ) z]
  rw [he]
  exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected

/-- The fifteenth root chosen by the principal logarithm. -/
def root15 (z : ℂ) := z ^ (1/15 : ℂ)

theorem root15_pow (z : ℂ) : root15 z ^ 15 = z := by
  rw [root15, ← Complex.cpow_mul_nat, show (1/15:ℂ) * (↑(15:ℕ):ℂ) = 1 by norm_num,
    Complex.cpow_one]

theorem root15_real {t : ℝ} (ht : 0 < t) : root15 ((t:ℂ) ^ 15) = t := by
  have ha := Complex.arg_ofReal_of_nonneg ht.le
  rw [root15, ← Complex.cpow_ofNat_mul' (by rw [ha]; simp [Real.pi_pos])
    (by rw [ha]; simp [Real.pi_pos.le]), show (15:ℂ) * (1/15) = 1 by norm_num,
    Complex.cpow_one]

theorem real_in_lens {t : ℝ} (ht : 0 < t) (ht' : t < 1) : (t:ℂ)^15 ∈ lens := by
  have hl := pow_lt_one₀ ht.le ht' (by decide : 15 ≠ 0)
  have hp := pow_pos ht 15
  constructor
  · simpa [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using hl
  · rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith

private theorem clear_six (i : Fin 6) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ ξ in 𝓝[≠] (0:ℂ), f ξ = ξ ^ 2 * six i ξ := by
  obtain ⟨R, hR, _, he⟩ := six_factor i
  have hp : ∀ j, 0 ≤ power j + 2 := by decide
  refine ⟨fun ξ ↦ ξ ^ (power i + 2).toNat * R (ξ ^ 15),
    (analyticAt_id.fun_pow _).mul (hR.comp_of_eq (analyticAt_id.fun_pow 15) (by simp)), ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with ξ hi hn
  rw [hi, ← zpow_natCast, Int.toNat_of_nonneg (hp i), zpow_add₀ (show ξ ≠ 0 from hn)]
  simp [mul_left_comm, mul_assoc]

/-- Even a set accumulating at zero distinguishes all six channels. -/
theorem six_frequent (v : Paths)
    (h : ∃ᶠ ξ in 𝓝[≠] (0:ℂ), ∑ i, v i * six i ξ = 0) : ∀ i, v i = 0 := by
  choose f hf he using clear_six
  have ha : AnalyticAt ℂ (fun ξ ↦ ∑ i, v i * f i ξ) 0 :=
    univ.analyticAt_fun_sum fun i _ ↦ analyticAt_const.mul (hf i)
  have hid : ∀ᶠ ξ in 𝓝[≠] (0:ℂ), ∑ i, v i * f i ξ = ξ ^ 2 * ∑ i, v i * six i ξ := by
    filter_upwards [eventually_all.mpr he] with ξ hξ
    simp only [hξ, mul_sum, mul_left_comm]
  have hz := ha.frequently_zero_iff_eventually_zero.mp <|
    (h.and_eventually hid).mono fun _ ⟨hv, hi⟩ ↦ hi.trans (by rw [hv, mul_zero])
  apply six_independent v
  filter_upwards [hid, hz.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ξ hi hv hn
  exact (mul_eq_zero.mp (hi.symm.trans hv)).resolve_left (pow_ne_zero 2 hn)

/-- A realization of the six local modes on the overlap. -/
def RealizesSix (F : ℂ → Paths) : Prop :=
  ∀ᶠ z in 𝓝 (0:ℂ), z ∈ lens → ∀ i, F z i = six i (root15 z)

theorem RealizesSix.independent {F : ℂ → Paths} (hF : RealizesSix F) (v : Paths)
    (h : ∀ z ∈ lens, ∑ i, v i * F z i = 0) : ∀ i, v i = 0 := by
  have ht : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hp : Tendsto (fun t : ℝ ↦ (t:ℂ)^15) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.mono_right nhdsWithin_le_nhds).pow 15
  apply six_frequent v
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [hp.eventually hF, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t he ht hu
  have ht' : 0 < t := ht
  have hl := real_in_lens ht' hu
  simpa only [he hl, root15_real ht'] using h _ hl

end StatMech.ThreeState.FourSpin
