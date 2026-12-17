module

public import StatMech.CFT.Exchange
public import StatMech.Analysis.Gauss
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import StatMech.Analysis.Polarization
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Linarith

/-!
Local four-spin functions for the three-state model, from E. Ardonne and K. Schoutens,
*Wavefunctions for topological quantum registers*, arXiv:cond-mat/0606217v2, Appendix A.3,
(A.11)–(A.12), pp. 23–24. We remove (w₁₂ w₃₄ / x)^(-2/15) and normalize the first
coefficient of every channel to one. In the paper's phase convention, the additional
factors removed for σ₁σ₁σ₂σ₂ are 2C(-1)^(1/15) for spin and (-1)^(2/3)/3 for parafermion.
For σ₁σ₂σ₁σ₂ they are 1 for vacuum and C(-1)^(2/5) for energy.

We use ξ¹⁵ = x on the punctured unit disk and the principal branch for powers of 1 - x.
The results concern these explicit functions. Identification with lattice correlations
and continuation between different collision charts are separate questions.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset

namespace StatMech

/-- Distinct eigenvalues of a change of variable separate nonzero germs. The
change need only preserve the filter defining the germs. -/
theorem independent_eigengerms {X ι : Type*} {l : Filter X} [l.NeBot] {T : X → X}
    (ht : Tendsto T l l) {μ : ι → ℂ} (hμ : Function.Injective μ)
    {f : ι → X → ℂ} (he : ∀ i x, f i (T x) = μ i * f i x)
    (hn : ∀ i, ∀ᶠ x in l, f i x ≠ 0)
    (s : Finset ι) (u : ι → ℂ) (h : ∀ᶠ x in l, ∑ i ∈ s, u i * f i x = 0) :
    ∀ i ∈ s, u i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    intro i hi
    by_cases hall : ∀ j ∈ s, j = i
    · obtain ⟨x, hx, hx'⟩ := (h.and (hn i)).exists
      rw [sum_eq_single_of_mem i hi (fun j hj hji ↦ (hji (hall j hj)).elim)] at hx
      exact (mul_eq_zero.mp hx).resolve_right hx'
    push Not at hall
    obtain ⟨j, hj, hji⟩ := hall
    let v := fun k ↦ (μ k - μ j) * u k
    have hv : ∀ᶠ x in l, ∑ k ∈ s.erase j, v k * f k x = 0 := by
      filter_upwards [h, ht.eventually h] with x hx htx
      rw [sum_erase s (f := fun k ↦ v k * f k x) (a := j) (by simp [v])]
      calc
        _ = ∑ k ∈ s, (u k * f k (T x) - μ j * (u k * f k x)) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [he]
          unfold v
          ring
        _ = 0 := by rw [sum_sub_distrib, ← mul_sum, hx, htx, mul_zero, sub_zero]
    have hi' := ih _ (erase_ssubset hj) v hv i (mem_erase.mpr ⟨hji.symm, hi⟩)
    exact (mul_eq_zero.mp hi').resolve_left (sub_ne_zero.mpr (hμ.ne hji.symm))

namespace ThreeState.FourSpin

inductive Channel
  | spin
  | parafermion
  | vacuum
  | energy
  deriving DecidableEq

open Channel

instance : Fintype Channel where
  elems := {spin, parafermion, vacuum, energy}
  complete q := by cases q <;> decide

/-- Position in the six-dimensional pair basis of the exchange calculation. -/
def index : Channel → Fin 6
  | spin => 4
  | parafermion => 5
  | vacuum => 0
  | energy => 2

def order (q : Channel) : ℤ := scaledWeight (index q) - 2

def exponent : Channel → ℂ
  | spin | parafermion => 4 / 15
  | vacuum | energy => -1 / 15

def a : Channel → ℂ
  | parafermion => 6 / 5
  | _ => 1 / 5

def b : Channel → ℂ
  | spin | energy => 3 / 5
  | parafermion => 4 / 5
  | vacuum => -1 / 5

def c : Channel → ℂ
  | spin => 2 / 5
  | parafermion => 8 / 5
  | vacuum => 3 / 5
  | energy => 7 / 5

def gauss (q : Channel) (x : ℂ) := ordinaryHypergeometric (a q) (b q) (c q) x

def residual (q : Channel) (x : ℂ) := (1 - x) ^ exponent q * gauss q x

def branch (q : Channel) (ξ : ℂ) := ξ ^ order q * residual q (ξ ^ 15)

theorem parameters (q : Channel) (n : ℕ) :
    (n : ℂ) ≠ -a q ∧ (n : ℂ) ≠ -b q ∧ (n : ℂ) ≠ -c q := by
  have hn : (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := by
    exact_mod_cast (show n = 0 ∨ 1 ≤ n by omega)
  cases q <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> apply_fun Complex.re at h <;>
    norm_num [a, b, c] at h <;> rcases hn with hn | hn <;> linarith

theorem radius (q : Channel) :
    (ordinaryHypergeometricSeries ℂ (a q) (b q) (c q)).radius = 1 :=
  ordinaryHypergeometricSeries_radius_eq_one ℂ _ _ _ (parameters q)

theorem analytic_gauss (q : Channel) {x : ℂ} (hx : ‖x‖ < 1) :
    AnalyticAt ℂ (gauss q) x := by
  apply (FormalMultilinearSeries.analyticOnNhd
    (p := ordinaryHypergeometricSeries ℂ (a q) (b q) (c q))) x
  rwa [Metric.mem_eball, radius, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]

/-- The Gauss factors in all four channels solve the differential equation
throughout the open disk, including its regular singular point at zero. -/
theorem ode (q : Channel) {x : ℂ} (hx : ‖x‖ < 1) :
    x * (1 - x) * deriv (deriv (gauss q)) x +
      (c q - (a q + b q + 1) * x) * deriv (gauss q) x - a q * b q * gauss q x = 0 :=
  gauss_ode (a := a q) (b := b q) (c := c q) (fun n ↦ (parameters q n).2.2) hx

/-- Channel pairs for the two charge orders (leading, subleading). -/
def Partners (q r : Channel) : Prop :=
  (q = spin ∧ r = parafermion) ∨ (q = vacuum ∧ r = energy)

/-- After extracting the first branch's common powers, the second solution
of the same Gauss equation has the characteristic power 1 - c. -/
def partner (q r : Channel) (x : ℂ) := x ^ (1 - c q) * gauss r x

theorem partner_ode {q r : Channel} (h : Partners q r) {x : ℂ}
    (hs : x ∈ Complex.slitPlane) (hx : ‖x‖ < 1) :
    x * (1 - x) * deriv (deriv (partner q r)) x +
      (c q - (a q + b q + 1) * x) * deriv (partner q r) x -
      a q * b q * partner q r x = 0 := by
  have hp : a r = b q + 1 - c q ∧ b r = a q + 1 - c q ∧ c r = 2 - c q := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [a, b, c]
  apply gauss_shift_swap (a := a q) (b := b q) (c := c q) hs (analytic_gauss r hx)
  rw [← hp.1, ← hp.2.1, ← hp.2.2]
  exact ode r hx

theorem partner_wronskian {q r : Channel} (h : Partners q r) :
    ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ Complex.slitPlane →
      gauss q x * deriv (partner q r) x - deriv (gauss q) x * partner q r x ≠ 0 := by
  have hc : 1 - c q ≠ 0 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [c]
  exact cpow_wronskian_ne_zero hc (analytic_gauss q (by simp)) (analytic_gauss r (by simp))
    (ordinaryHypergeometric_zero _ _ _) (ordinaryHypergeometric_zero _ _ _)

/-- On the principal sheet the two normalized branches have exactly the same
prefactor multiplying the two independent solutions of the first Gauss equation. -/
theorem branch_partner {q r : Channel} (h : Partners q r) {x : ℂ} (hx : x ≠ 0) :
    let ξ := x ^ (((15 : ℕ) : ℂ)⁻¹)
    branch r ξ = ξ ^ order q * ((1 - x) ^ exponent q * partner q r x) := by
  intro ξ
  have hr : ξ ^ 15 = x := Complex.cpow_nat_inv_pow x (by decide)
  have hn : ξ ≠ 0 := by
    intro he
    apply hx
    rw [← hr, he, zero_pow (by decide : 15 ≠ 0)]
  obtain ⟨k, hk, he, hc⟩ : ∃ k : ℕ, order r = order q + k ∧ exponent r = exponent q ∧
      1 - c q = (((15 : ℕ) : ℂ)⁻¹) * k := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨9, by decide, rfl, by norm_num [c]⟩
    · exact ⟨6, by decide, rfl, by norm_num [c]⟩
  rw [branch, residual, hr, he, hk, zpow_add₀ hn, zpow_natCast, partner, hc,
    Complex.cpow_mul_nat]
  unfold ξ
  ring

theorem analytic_residual (q : Channel) {x : ℂ} (hx : ‖x‖ < 1) :
    AnalyticAt ℂ (residual q) x := by
  have h : 1 - x ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (by simpa using sub_pos.mpr ((Complex.re_le_norm x).trans_lt hx))
  have h₁ : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) x := by fun_prop
  exact (h₁.cpow (analyticAt_const (v := exponent q)) h).mul (analytic_gauss q hx)

@[simp] theorem residual_zero (q : Channel) : residual q 0 = 1 := by
  simp [residual, gauss, ordinaryHypergeometric_zero]

theorem analytic_branch (q : Channel) {ξ : ℂ} (hξ : ξ ≠ 0) (h : ‖ξ‖ < 1) :
    AnalyticAt ℂ (branch q) ξ := by
  have hx : ‖ξ ^ 15‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  exact (analyticAt_id.fun_zpow (n := order q) hξ).mul
    ((analytic_residual q hx).comp (f := fun z : ℂ ↦ z ^ 15) (analyticAt_id.fun_pow 15))

theorem leading_limit (q : Channel) :
    Tendsto (fun ξ : ℂ ↦ ξ ^ (-order q) * branch q ξ) (𝓝[≠] 0) (𝓝 1) := by
  have hc := (analytic_residual q (x := 0) (by simp)).continuousAt
  have ht : Tendsto (fun ξ : ℂ ↦ ξ ^ 15) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto id (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.pow 15
  rw [← residual_zero q]
  apply (hc.tendsto.comp ht).congr'
  filter_upwards [eventually_mem_nhdsWithin] with ξ hξ
  rw [branch, ← mul_assoc, ← zpow_add₀ (show ξ ≠ 0 from hξ), neg_add_cancel, zpow_zero, one_mul]
  rfl

theorem eventually_ne_zero (q : Channel) : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), branch q ξ ≠ 0 := by
  filter_upwards [(leading_limit q).eventually_ne one_ne_zero] with ξ hξ
  exact right_ne_zero_of_mul hξ

/-- A positive loop about zero in x multiplies its fifteenth root by this number. -/
def deck : ℂ := spinRotation 2

theorem deck_pow : deck ^ 15 = 1 := by
  rw [deck, spinRotation_pow]
  have h : spinRotation 0 = 1 := by simp [spinRotation]
  rw [← h, spinRotation_eq_iff]
  decide

theorem deck_phase (q : Channel) : deck ^ order q = phase (index q) ^ 2 := by
  rw [deck, phase, spinRotation_pow]
  unfold spinRotation
  rw [← Complex.exp_int_mul, Int.cast_mul, Int.cast_natCast, order]
  congr 1
  push_cast
  ring

theorem branch_deck (q : Channel) (ξ : ℂ) :
    branch q (deck * ξ) = phase (index q) ^ 2 * branch q ξ := by
  rw [branch, branch, mul_pow, deck_pow, one_mul, mul_zpow, deck_phase, mul_assoc]

theorem deck_injective : Function.Injective (fun q ↦ phase (index q) ^ 2) := by
  have h : ∀ i j : Channel, index i = index j ∨ Opposite (index i) (index j) → i = j :=
    by decide
  exact fun i j he ↦ h i j ((phase_sq_eq_iff _ _).mp he)

/-- Independence of all four functions as germs on the punctured cover. -/
theorem independent (u : Channel → ℂ)
    (h : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ∑ q, u q * branch q ξ = 0) :
    ∀ q, u q = 0 := by
  have ht : Tendsto (fun ξ : ℂ ↦ deck * ξ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have hd : deck ≠ 0 := Complex.exp_ne_zero _
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_id.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)).const_mul deck
    · exact eventually_mem_nhdsWithin.mono fun ξ hξ ↦ mul_ne_zero hd hξ
  exact fun q ↦ independent_eigengerms ht deck_injective branch_deck eventually_ne_zero
    univ u h q (mem_univ q)

/-- Every choice of the fifteenth root gives the same modulus. -/
theorem norm_branch_eq (q : Channel) {ξ η : ℂ} (h : ξ ^ 15 = η ^ 15) :
    ‖branch q ξ‖ = ‖branch q η‖ := by
  have hnorm : ‖ξ‖ = ‖η‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (show 15 ≠ 0 by decide)).mp
    rw [← norm_pow, ← norm_pow, h]
  rw [branch, branch, norm_mul, norm_mul, norm_zpow, norm_zpow, hnorm, h]

/-- Fixed channel constants may include zeros to select either charge assignment. -/
def column (k : Channel → ℂ) (ξ : ℂ) : EuclideanSpace ℂ Channel :=
  WithLp.toLp 2 (fun q ↦ k q * branch q ξ)

theorem norm_column_eq (k : Channel → ℂ) {ξ η : ℂ} (h : ξ ^ 15 = η ^ 15) :
    ‖column k ξ‖ = ‖column k η‖ := by
  simp only [EuclideanSpace.norm_eq, column, norm_mul, norm_branch_eq _ h]

/-- Lift one turn about x = 0 by varying the real parameter from 0 to 1. -/
def liftLoop (ξ : ℂ) (t : ℝ) :=
  Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I / 15)) * ξ

theorem liftLoop_pow (ξ : ℂ) (t : ℝ) :
    liftLoop ξ t ^ 15 = Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I)) * ξ ^ 15 := by
  rw [liftLoop, mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat]
  congr 2
  ring

theorem norm_liftLoop (ξ : ℂ) (t : ℝ) : ‖liftLoop ξ t‖ = ‖ξ‖ := by
  rw [liftLoop, norm_mul, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- A continuous lift in the punctured disk, starting on the chosen sheet and
ending on the sheet given by the square of the pair exchange. -/
theorem loop_monodromy (q : Channel) {ξ : ℂ} (hξ : ξ ≠ 0) (h : ‖ξ‖ < 1) :
    Continuous (fun t ↦ branch q (liftLoop ξ t)) ∧
    branch q (liftLoop ξ 0) = branch q ξ ∧
    branch q (liftLoop ξ 1) = phase (index q) ^ 2 * branch q ξ := by
  refine ⟨continuous_iff_continuousAt.mpr fun t ↦ ?_, by simp [liftLoop], ?_⟩
  · have ht : liftLoop ξ t ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hξ
    have hc : Continuous (liftLoop ξ) := by unfold liftLoop; fun_prop
    exact (analytic_branch q ht (by rwa [norm_liftLoop])).continuousAt.comp hc.continuousAt
  have h1 : liftLoop ξ 1 = deck * ξ := by
    rw [liftLoop, deck, spinRotation, Int.cast_ofNat, Complex.ofReal_one, one_mul]
    congr 2
    ring
  rw [h1, branch_deck]

end ThreeState.FourSpin

/-- A common scalar, nonvanishing on the punctured germ, clears the functions to
analytic germs vanishing at zero. Punctured independence then gives independence
of all products with their conjugates on the real slice. -/
theorem independent_pairings_of_clearing {ι : Type*} [Fintype ι] {f : ι → ℂ → ℂ}
    (g : ℂ → ℂ) (hg : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), g ξ ≠ 0)
    (hc : ∀ i, ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = 0 ∧
      ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), A ξ = g ξ * f i ξ)
    (hi : ∀ u : ι → ℂ, (∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ∑ i, u i * f i ξ = 0) → ∀ i, u i = 0)
    (M : ι → ι → ℂ)
    (h : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ∑ i, ∑ j, star (f i ξ) * M i j * f j ξ = 0) :
    ∀ i j, M i j = 0 := by
  choose cleared analytic_cleared zero he using hc
  have he' : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ∀ i, cleared i ξ = g ξ * f i ξ :=
    eventually_all.mpr he
  have independent_cleared (u : ι → ℂ)
      (hu : ∀ᶠ ξ in 𝓝 (0 : ℂ), ∑ i, u i * cleared i ξ = 0) : ∀ i, u i = 0 := by
    apply hi
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hu, hg, he'] with ξ hx hξ hclear
    apply mul_left_cancel₀ hξ
    rw [mul_zero, ← hx, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [hclear, mul_left_comm]
  let L (i : ι) (x : ℂ) := ∑ j, M i j * cleared j x
  let R (i : ι) (x : ℂ) := star (cleared i (star x))
  let H (p : ℂ × ℂ) := ∑ i, L i p.1 * R i p.2
  have ha : AnalyticAt ℂ H (0, star (0 : ℂ)) := by
    refine univ.analyticAt_fun_sum fun i _ ↦ ?_
    have hl : AnalyticAt ℂ (L i) 0 :=
      univ.analyticAt_fun_sum fun j _ ↦ analyticAt_const.mul (analytic_cleared j)
    have hr : AnalyticAt ℂ (R i) (star 0) := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      have ht : Tendsto star (𝓝 (star (0 : ℂ))) (𝓝 0) := by
        simpa using (continuous_star.tendsto (star (0 : ℂ)))
      filter_upwards [ht.eventually (analytic_cleared i).eventually_analyticAt] with z hz
      exact differentiableAt_star_conj_iff.mpr hz.differentiableAt
    exact (hl.comp (x := (0, star (0 : ℂ))) (f := Prod.fst) analyticAt_fst).mul
      (hr.comp (x := (0, star (0 : ℂ))) (f := Prod.snd) analyticAt_snd)
  have hz : ∀ᶠ ξ in 𝓝 (0 : ℂ), H (ξ, star ξ) = 0 := by
    rw [eventually_nhdsWithin_iff] at h he'
    filter_upwards [h, he'] with ξ hx hclear
    by_cases hξ : ξ = 0
    · simp [H, R, hξ, zero]
    calc
      _ = (star (g ξ) * g ξ) * ∑ i, ∑ j, star (f i ξ) * M i j * f j ξ := by
        simp only [H, L, R, star_star, hclear hξ, star_mul, sum_mul, mul_sum]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hx hξ, mul_zero]
  have hp := polarize_star ha hz
  rw [nhds_prod_eq] at hp
  intro i
  apply independent_cleared
  filter_upwards [hp.curry] with x hx
  have hr : ∀ᶠ y in 𝓝 (0 : ℂ), ∑ j, star (L j x) * cleared j y = 0 := by
    filter_upwards [(continuous_star.tendsto (0 : ℂ)).eventually hx] with y hy
    simpa only [H, R, star_sum, star_mul, star_star, star_zero, mul_comm] using congrArg star hy
  exact star_eq_zero.mp (independent_cleared _ hr i)

/-- A common positive shift of the Laurent orders makes the clearing automatic. -/
theorem independent_pairings_of_orders {ι : Type*} [Fintype ι] {f : ι → ℂ → ℂ}
    (m : ι → ℤ) (k : ℕ) (hk : ∀ i, 0 < m i + k)
    (hf : ∀ i, ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
      ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), f i ξ = ξ ^ m i * R ξ)
    (hi : ∀ u : ι → ℂ, (∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ∑ i, u i * f i ξ = 0) → ∀ i, u i = 0)
    (M : ι → ι → ℂ)
    (h : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ∑ i, ∑ j, star (f i ξ) * M i j * f j ξ = 0) :
    ∀ i j, M i j = 0 := by
  refine independent_pairings_of_clearing (fun ξ ↦ ξ ^ k) ?_ ?_ hi M h
  · exact eventually_mem_nhdsWithin.mono fun ξ hξ ↦ pow_ne_zero k hξ
  intro i
  obtain ⟨R, hR, he⟩ := hf i
  refine ⟨fun ξ ↦ ξ ^ (m i + k).toNat * R ξ, (analyticAt_id.fun_pow _).mul hR, ?_, ?_⟩
  · simp [hk i]
  filter_upwards [he, self_mem_nhdsWithin] with ξ hx hξ
  rw [← zpow_natCast, Int.toNat_of_nonneg (hk i).le, zpow_add₀ (show ξ ≠ 0 from hξ),
    zpow_natCast, mul_comm (ξ ^ m i), mul_assoc, hx]

namespace ThreeState.FourSpin

/-- Even on the real slice, the four normalized branches and their conjugates
determine all sixteen scalar pairing coefficients. -/
theorem independent_pairings (M : Channel → Channel → ℂ)
    (h : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ∑ i, ∑ j, star (branch i ξ) * M i j * branch j ξ = 0) :
    ∀ i j, M i j = 0 := by
  refine independent_pairings_of_orders order 3 (by intro i; cases i <;> decide) ?_ independent M h
  intro i
  have h0 : ‖(0 : ℂ) ^ 15‖ < 1 := by simp
  exact ⟨fun ξ ↦ residual i (ξ ^ 15),
    (analytic_residual i h0).comp (f := fun ξ : ℂ ↦ ξ ^ 15) (analyticAt_id.fun_pow 15),
    Eventually.of_forall fun _ ↦ rfl⟩

def pairing (M : Channel → Channel → ℂ) (ξ : ℂ) :=
  ∑ i, ∑ j, star (branch i ξ) * M i j * branch j ξ

/-- For these explicit branches single-valuedness under one local loop forces
a diagonal pairing. There is no positivity condition on its coefficients. -/
theorem loop_invariant_iff (M : Channel → Channel → ℂ) :
    (∀ᶠ ξ in 𝓝[≠] (0 : ℂ), pairing M (deck * ξ) = pairing M ξ) ↔
      ∀ i j, M i j ≠ 0 → i = j := by
  let N := fun i j ↦ star (phase (index i) ^ 2) * M i j * phase (index j) ^ 2 - M i j
  have hd (ξ : ℂ) : pairing M (deck * ξ) - pairing M ξ = pairing N ξ := by
    simp only [pairing, branch_deck, star_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by unfold N; ring
  have hz (i j : Channel) : N i j = 0 ↔ (M i j ≠ 0 → i = j) := by
    have h := phase_pairing_iff 2 (index i) (index j) (M i j) 1
    rw [one_mul, one_mul] at h
    exact sub_eq_zero.trans (h.trans (imp_congr_right fun _ ↦ deck_injective.eq_iff))
  constructor
  · intro h i j
    apply (hz i j).mp
    refine independent_pairings N ?_ i j
    filter_upwards [h] with ξ hξ
    exact (hd ξ).symm.trans (sub_eq_zero.mpr hξ)
  · intro h
    apply Eventually.of_forall
    intro ξ
    rw [← sub_eq_zero, hd]
    have hzero : ∀ i j, N i j = 0 := fun i j ↦ (hz i j).mpr (h i j)
    simp [pairing, hzero]

/-- The local loop test suffices for descent to the full punctured unit disk. -/
theorem pairing_descends (M : Channel → Channel → ℂ)
    (h : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), pairing M (deck * ξ) = pairing M ξ)
    {ξ η : ℂ} (he : ξ ^ 15 = η ^ 15) : pairing M ξ = pairing M η := by
  have hd := (loop_invariant_iff M).mp h
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hm : M i j = 0
  · simp [hm]
  rw [← hd i j hm, mul_right_comm, mul_right_comm (star (branch i η)), Complex.star_def,
    Complex.conj_mul', Complex.conj_mul', norm_branch_eq _ he]

end ThreeState.FourSpin
end StatMech
