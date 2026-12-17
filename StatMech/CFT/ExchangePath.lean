module

public import StatMech.CFT.HalfTurn
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp

/-!
# A noncolliding first exchange on the fifteenfold cover

The first two marks rotate about their midpoint, with the other two fixed at one and
infinity. Normalizing the moving first mark back to zero gives a path in the cross ratio.
Along it the six lifted functions have local analytic charts in the cross ratio itself.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Real

namespace StatMech.ThreeState.FourSpin
namespace ExchangePath

def turn (t : ℂ) := Complex.exp (t * (π * Complex.I))
def left (ξ t : ℂ) := ξ ^ 15 * (1 - turn t) / 2
def right (ξ t : ℂ) := ξ ^ 15 * (1 + turn t) / 2
def frame (ξ t : ℂ) := 1 - left ξ t
def coord (ξ t : ℂ) := turn t * ξ ^ 15 / frame ξ t
def lift (ξ t : ℂ) :=
  Complex.exp (t * (π * Complex.I / 15)) * ξ * frame ξ t ^ (-1 / 15 : ℂ)
def factor (ξ t : ℂ) := frame ξ t ^ (-2 / 15 : ℂ)
def values (ξ t : ℂ) (i : Fin 6) := factor ξ t * six i (lift ξ t)

variable {ξ t : ℂ}

theorem midpoint (ξ t : ℂ) : left ξ t + right ξ t = ξ ^ 15 := by
  unfold left right
  ring

theorem displacement (ξ t : ℂ) : right ξ t - left ξ t = turn t * ξ ^ 15 := by
  unfold left right
  ring

theorem marks_continuous (ξ : ℂ) : Continuous (fun t : ℝ ↦ (left ξ t, right ξ t)) := by
  unfold left right turn
  fun_prop

theorem separation (ξ : ℂ) (t : ℝ) : dist (right ξ t) (left ξ t) = ‖ξ ^ 15‖ := by
  rw [dist_eq_norm, displacement, norm_mul, turn, Complex.norm_exp]
  simp

theorem cross_ratio (ξ t : ℂ) :
    coord ξ t = (right ξ t - left ξ t) / (1 - left ξ t) := by
  rw [displacement, coord, frame]

theorem lift_pow (ξ t : ℂ) : lift ξ t ^ 15 = coord ξ t := by
  rw [lift, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.cpow_mul_nat,
    show (-1 / 15 : ℂ) * (↑(15 : ℕ) : ℂ) = -1 by norm_num, Complex.cpow_neg_one,
    show (↑(15 : ℕ) : ℂ) * (t * (π * Complex.I / 15)) = t * (π * Complex.I) by
      push_cast; ring, coord, turn, div_eq_mul_inv]

theorem start (ξ : ℂ) :
    left ξ 0 = 0 ∧ right ξ 0 = ξ ^ 15 ∧ coord ξ 0 = ξ ^ 15 ∧ lift ξ 0 = ξ ∧
      factor ξ 0 = 1 := by
  simp [left, right, coord, lift, factor, frame, turn]
  ring

theorem finish (ξ : ℂ) :
    left ξ 1 = ξ ^ 15 ∧ right ξ 1 = 0 ∧ coord ξ 1 = flip (ξ ^ 15) ∧
      lift ξ 1 = halfRoot ξ ∧ factor ξ 1 = (1 - ξ ^ 15) ^ (-2 / 15 : ℂ) := by
  have hl : left ξ 1 = ξ ^ 15 := by simp [left, turn, Complex.exp_pi_mul_I]; ring
  have hr : right ξ 1 = 0 := by simp [right, turn, Complex.exp_pi_mul_I]
  refine ⟨hl, hr, ?_, ?_, ?_⟩
  · rw [cross_ratio, hl, hr, zero_sub, flip, ← neg_sub 1 (ξ ^ 15), neg_div, div_neg]
  · simp [lift, halfRoot, spinRotation, frame, hl]
  · rw [factor, frame, hl]

private theorem part_analytic (i : Fin 6) : AnalyticAt ℂ (part i) 0 := by
  obtain ⟨R, hR, _, he⟩ := part_factor i
  exact ((analyticAt_id.fun_pow (offset i)).fun_mul hR).congr
    (show part i =ᶠ[𝓝 0] fun z ↦ z ^ offset i * R z from he).symm

private theorem frame_analytic (ξ t : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ frame p.1 p.2) (ξ, t) := by
  refine analyticAt_const.fun_sub (AnalyticAt.fun_div ?_ analyticAt_const (by norm_num))
  exact (analyticAt_fst.fun_pow 15).fun_mul (analyticAt_const.fun_sub
    (analyticAt_snd.fun_mul analyticAt_const).cexp')

private theorem coord_analytic (hn : frame ξ t ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ coord p.1 p.2) (ξ, t) := by
  unfold coord turn
  exact ((analyticAt_snd.fun_mul analyticAt_const).cexp'.fun_mul
    (analyticAt_fst.fun_pow 15)).fun_div (frame_analytic ξ t) hn

private theorem lift_analytic (hs : frame ξ t ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ lift p.1 p.2) (ξ, t) :=
  ((analyticAt_snd.fun_mul analyticAt_const).cexp'.fun_mul analyticAt_fst).fun_mul
    ((frame_analytic ξ t).cpow analyticAt_const hs)

private theorem along {f : ℂ → ℂ → ℂ}
    (hf : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ f p.1 p.2) (ξ, t)) :
    AnalyticAt ℂ (f ξ) t :=
  hf.comp (f := fun s ↦ (ξ, s)) (analyticAt_const.prod analyticAt_id)

-- Compactness chooses one punctured neighborhood valid simultaneously at every time.
private theorem tube :
    ∀ᶠ ξ in 𝓝 (0 : ℂ), ∀ t ∈ Set.Icc (0 : ℝ) 1, frame ξ t ∈ Complex.slitPlane ∧
      coord ξ t ≠ 1 ∧ coord ξ t ≠ 2 ∧ ∀ i, AnalyticAt ℂ (part i) (coord ξ t) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  have hs : frame 0 t ∈ Complex.slitPlane := by simp [frame, left]
  have hf : ContinuousAt (fun p : ℂ × ℝ ↦ frame p.1 p.2) (0, t) := by
    unfold frame left turn
    fun_prop
  have hc : ContinuousAt (fun p : ℂ × ℝ ↦ coord p.1 p.2) (0, t) :=
    ContinuousAt.div (by unfold turn; fun_prop) hf (Complex.slitPlane_ne_zero hs)
  have ht : Tendsto (fun p : ℂ × ℝ ↦ coord p.1 p.2) (𝓝 (0, t)) (𝓝 0) := by
    simpa only [show coord 0 t = 0 by simp [coord]] using hc.tendsto
  exact (hf.eventually (Complex.isOpen_slitPlane.mem_nhds hs)).and
    ((ht.eventually (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ 1))).and
      ((ht.eventually (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ 2))).and
        (eventually_all.mpr fun i ↦ ht.eventually (part_analytic i).eventually_analyticAt)))

/-- The affine normalization recovered directly from the moving cross ratio. -/
def scale (ξ z : ℂ) := (2 - ξ ^ 15) / (2 - z)

theorem scale_coord (hn : frame ξ t ≠ 0) (hz : coord ξ t ≠ 2) :
    scale ξ (coord ξ t) = frame ξ t := by
  refine (div_eq_iff (sub_ne_zero.mpr hz.symm)).mpr ?_
  rw [coord, mul_sub, mul_div_cancel₀ _ hn]
  unfold frame left
  ring

/-- One analytic root works for all six channels near the current cross ratio.
At each nearby complex time it agrees as a germ with every continuous local root
through the lifted point. Thus successive charts give the same branch on overlaps. -/
def HasChart (ξ t : ℂ) : Prop :=
  ∃ r : ℂ → ℂ, AnalyticAt ℂ r (coord ξ t) ∧
    (∀ᶠ z in 𝓝 (coord ξ t), r z ^ 15 = z) ∧
    (∀ᶠ s in 𝓝 t, r (coord ξ s) = lift ξ s) ∧
    (∀ᶠ s in 𝓝 t, ∀ q : ℂ → ℂ, ContinuousAt q (coord ξ s) → q (coord ξ s) = lift ξ s →
      (∀ᶠ z in 𝓝 (coord ξ s), q z ^ 15 = z) → r =ᶠ[𝓝 (coord ξ s)] q) ∧
    ∀ i, let F := fun z ↦ scale ξ z ^ (-2 / 15 : ℂ) * six i (r z)
         AnalyticAt ℂ F (coord ξ t) ∧ (∀ᶠ s in 𝓝 t, F (coord ξ s) = values ξ s i)

private theorem local_chart (hs : frame ξ t ∈ Complex.slitPlane) (hz : coord ξ t ≠ 2)
    (hl : lift ξ t ≠ 0) (ha : ∀ i, AnalyticAt ℂ (six i) (lift ξ t)) : HasChart ξ t := by
  let p := fun x : ℂ ↦ x ^ 15
  have hp : AnalyticAt ℂ p (lift ξ t) := analyticAt_id.fun_pow 15
  have hd : deriv p (lift ξ t) ≠ 0 := by
    rw [show deriv p (lift ξ t) = _ from (hasDerivAt_pow 15 (lift ξ t)).deriv]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hl)
  let r := hp.hasStrictDerivAt.localInverse _ _ _ hd
  have hr : AnalyticAt ℂ r (coord ξ t) := by
    rw [← lift_pow]
    exact hp.analyticAt_localInverse hd
  have hi : ∀ᶠ z in 𝓝 (coord ξ t), r z ^ 15 = z := by
    rw [← lift_pow]
    exact hp.hasStrictDerivAt.eventually_right_inverse hd
  have hinv : ∀ᶠ y in 𝓝 (lift ξ t), r (y ^ 15) = y :=
    hp.hasStrictDerivAt.eventually_left_inverse hd
  have hc := (along (lift_analytic hs)).continuousAt
  have he : ∀ᶠ s in 𝓝 t, r (coord ξ s) = lift ξ s := by
    filter_upwards [hc.eventually hinv] with s hs'
    rw [← lift_pow]
    exact hs'
  have hn := Complex.slitPlane_ne_zero hs
  have hscale : AnalyticAt ℂ (scale ξ) (coord ξ t) :=
    analyticAt_const.fun_div (analyticAt_const.fun_sub analyticAt_id) (sub_ne_zero.mpr hz.symm)
  have hslit : scale ξ (coord ξ t) ∈ Complex.slitPlane := (scale_coord hn hz).symm ▸ hs
  refine ⟨r, hr, hi, he, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [hc.eventually (eventually_eventually_nhds.mpr hinv)] with s hs'
    intro q hq hv hpq
    have ht : Tendsto q (𝓝 (coord ξ s)) (𝓝 (lift ξ s)) := hv ▸ hq.tendsto
    filter_upwards [ht.eventually hs', hpq] with z hz hqz
    rw [hqz] at hz
    exact hz
  · exact (hscale.cpow analyticAt_const hslit).fun_mul
      ((ha i).comp_of_eq hr he.self_of_nhds)
  · filter_upwards [he, (along (frame_analytic ξ t)).continuousAt.eventually_ne hn,
      (along (coord_analytic hn)).continuousAt.eventually_ne hz] with s hes hns hzs
    simp only [scale_coord hns hzs, hes, values, factor]

/-- Joint regularity in the starting point and complex time, and an unramified chart
on the base. The first two marks stay distinct from one another and from the third. -/
structure Regular (ξ t : ℂ) : Prop where
  distinct : right ξ t ≠ left ξ t
  left_ne_one : left ξ t ≠ 1
  right_ne_one : right ξ t ≠ 1
  frame_slit : frame ξ t ∈ Complex.slitPlane
  coord_ne_zero : coord ξ t ≠ 0
  coord_ne_one : coord ξ t ≠ 1
  lift_ne_zero : lift ξ t ≠ 0
  analytic_coord : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ coord p.1 p.2) (ξ, t)
  analytic_lift : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ lift p.1 p.2) (ξ, t)
  analytic_values : ∀ i, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ values p.1 p.2 i) (ξ, t)
  chart : HasChart ξ t

theorem Regular.analytic_time (h : Regular ξ t) (i : Fin 6) :
    AnalyticAt ℂ (fun s ↦ values ξ s i) t :=
  along (f := fun x s ↦ values x s i) (h.analytic_values i)

private theorem regular (hξ : ξ ≠ 0) (hs : frame ξ t ∈ Complex.slitPlane)
    (h1 : coord ξ t ≠ 1) (h2 : coord ξ t ≠ 2)
    (ha : ∀ i, AnalyticAt ℂ (part i) (coord ξ t)) : Regular ξ t := by
  have hn := Complex.slitPlane_ne_zero hs
  have hd : turn t * ξ ^ 15 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ hξ)
  have hz : coord ξ t ≠ 0 := div_ne_zero hd hn
  have hl : lift ξ t ≠ 0 := by
    intro he
    exact hz (by rw [← lift_pow, he]; norm_num)
  have has : ∀ i, AnalyticAt ℂ (six i) (lift ξ t) := by
    intro i
    exact (analyticAt_id.fun_zpow hl).fun_mul
      ((ha i).comp_of_eq (analyticAt_id.fun_pow 15) (lift_pow ξ t))
  refine ⟨sub_ne_zero.mp ((displacement ξ t).symm ▸ hd), (sub_ne_zero.mp hn).symm, ?_,
    hs, hz, h1, hl, coord_analytic hn, lift_analytic hs, ?_, local_chart hs h2 hl has⟩
  · intro he
    apply h1
    rw [cross_ratio, he]
    exact div_self hn
  · intro i
    exact ((frame_analytic ξ t).cpow analyticAt_const hs).fun_mul
      ((has i).comp (g := six i) (f := fun p : ℂ × ℂ ↦ lift p.1 p.2) (lift_analytic hs))

end ExchangePath

open ExchangePath

/-- A single punctured neighborhood works for all six channels throughout the exchange. -/
theorem six_exchange_path :
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ∀ t ∈ Set.Icc (0 : ℝ) 1, Regular ξ t := by
  filter_upwards [tube.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ξ he hn
  intro t ht
  obtain ⟨hs, h1, h2, ha⟩ := he t ht
  exact regular hn hs h1 h2 ha

/-- The lifted cross ratio and the six normalized values vary continuously in real time. -/
theorem six_exchange_continuous :
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ContinuousOn
      (fun t : ℝ ↦ (coord ξ t, lift ξ t, values ξ t)) (Set.Icc 0 1) := by
  filter_upwards [six_exchange_path] with ξ h
  intro t ht
  have hr := h t ht
  have hc := (along hr.analytic_coord).continuousAt
  have hl := (along hr.analytic_lift).continuousAt
  have hv : ContinuousAt (values ξ) (t : ℂ) :=
    continuousAt_pi.mpr fun i ↦ (hr.analytic_time i).continuousAt
  exact ((hc.prodMk_nhds (hl.prodMk_nhds hv)).comp
    Complex.continuous_ofReal.continuousAt).mono_left nhdsWithin_le_nhds

/-- The terminal value is the first exchange matrix applied to the starting values,
including the moving-frame prefactor and the odd neutral signs. -/
theorem six_exchange_endpoints :
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), values ξ 0 = (fun i ↦ six i ξ) ∧
      values ξ 1 = first (values ξ 0) := by
  filter_upwards [six_exchange.filter_mono nhdsWithin_le_nhds] with ξ he
  obtain ⟨_, _, _, h0, hf0⟩ := start ξ
  obtain ⟨_, _, _, h1, hf1⟩ := finish ξ
  have hx : values ξ 0 = (fun i ↦ six i ξ) := by funext i; simp [values, h0, hf0]
  refine ⟨hx, ?_⟩
  rw [hx, ← he]
  funext i
  rw [values, h1, hf1]

end StatMech.ThreeState.FourSpin
