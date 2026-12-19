module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corollary C of the FK-Ising one-arm paper. The field within a window is varied
from zero to h with the exterior held fixed. The truncated-correlation comparison,
susceptibility estimate, and exterior-field comparison are explicit inputs. -/
@[expose] public section
noncomputable section
open Filter Finset Real Topology
namespace StatMech.RandomCurrent.FieldRate

section Finite

variable {Ω I : Type*} [Fintype Ω] (H S f : Ω → ℝ)

/-- Unnormalized observable with log weight H and field coupled to S. -/
def moment (t : ℝ) : ℝ := ∑ ω, Real.exp (H ω + t * S ω) * f ω

def mean (t : ℝ) : ℝ := moment H S f t / moment H S (fun _ ↦ 1) t

def covariance (g : Ω → ℝ) (t : ℝ) : ℝ :=
  mean H S (fun ω ↦ f ω * g ω) t - mean H S f t * mean H S g t

theorem moment_deriv (t : ℝ) :
    HasDerivAt (moment H S f) (moment H S (fun ω ↦ f ω * S ω) t) t := by
  unfold moment
  apply HasDerivAt.fun_sum
  intro ω _
  have hd := (((hasDerivAt_mul_const (x := t) (S ω)).const_add (H ω)).exp).mul_const (f ω)
  simpa only [mul_assoc, mul_comm (S ω) (f ω)] using hd

variable [Nonempty Ω]

theorem partition_pos (t : ℝ) : 0 < moment H S (fun _ ↦ 1) t :=
  sum_pos (fun _ _ ↦ mul_pos (Real.exp_pos _) one_pos) univ_nonempty

/-- Linear response at arbitrary real field. -/
theorem mean_deriv (t : ℝ) :
    HasDerivAt (mean H S f) (covariance H S f S t) t := by
  have hd := (moment_deriv H S f t).div (moment_deriv H S (fun _ ↦ 1) t)
    (partition_pos H S t).ne'
  simp only [one_mul] at hd
  unfold covariance mean
  convert hd using 1
  have h := (partition_pos H S t).ne'
  field_simp

omit [Nonempty Ω] in
theorem covariance_sum (W : Finset I) (σ : I → Ω → ℝ) (t : ℝ) :
    covariance H S f (fun ω ↦ ∑ i ∈ W, σ i ω) t =
      ∑ i ∈ W, covariance H S f (σ i) t := by
  have h (g : I → Ω → ℝ) :
      mean H S (fun ω ↦ ∑ i ∈ W, g i ω) t = ∑ i ∈ W, mean H S (g i) t := by
    simp only [mean, moment, mul_sum, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
  unfold covariance
  simp only [mul_sum, h, sum_sub_distrib]

/-- In the Ising application H includes the field outside W, f is the origin spin
and σ lists the spins in W. Only the interior of the interpolation interval needs
the covariance estimate. -/
theorem field_comparison (W : Finset I) (σ : I → Ω → ℝ) {h m b : ℝ} (hh : 0 < h)
    (hzero : mean H (fun ω ↦ ∑ i ∈ W, σ i ω) f 0 ≤ m)
    (ρ : I → ℝ) (hbound : ∑ i ∈ W, ρ i ≤ b)
    (hcov : ∀ t ∈ Set.Ioo 0 h, ∀ i ∈ W,
      covariance H (fun ω ↦ ∑ j ∈ W, σ j ω) f (σ i) t ≤ ρ i) :
    mean H (fun ω ↦ ∑ i ∈ W, σ i ω) f h ≤ m + h * b := by
  let X := fun ω ↦ ∑ i ∈ W, σ i ω
  have hc : Continuous (mean H X f) :=
    continuous_iff_continuousAt.mpr fun t ↦ (mean_deriv H X f t).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (mean H X f) (covariance H X f X)
    hh hc.continuousOn (fun t _ ↦ mean_deriv H X f t)
  rw [sub_zero, eq_div_iff hh.ne'] at he
  have hcb : covariance H X f X t ≤ b := by
    rw [show covariance H X f X t = _ from covariance_sum H X f W σ t]
    exact (sum_le_sum (hcov t ht)).trans hbound
  change mean H X f 0 ≤ m at hzero
  change mean H X f h ≤ _
  linarith only [mul_le_mul_of_nonneg_left hcb hh.le, he, hzero]

end Finite

/-- Balancing the wired bound A n⁻ᶜ and the integrated susceptibility B h n².
The ceiling is charged only to the susceptibility term. -/
theorem optimize {h c A B value : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      value ≤ A * (n : ℝ) ^ (-c) + h * (B * (n : ℝ) ^ 2)) :
    value ≤ (A + 4 * B) * h ^ (c / (2 + c)) := by
  let x := h ^ (-1 / (2 + c))
  have hden : 0 < 2 + c := by positivity
  have hx : 1 ≤ x :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hh hh'
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le)
  have hx' : 0 < x := zero_lt_one.trans_le hx
  let n := ⌈x⌉₊
  have hn : 1 ≤ n := Nat.one_le_ceil_iff.mpr hx'
  have hnx : (n : ℝ) ≤ 2 * x :=
    (Nat.ceil_lt_add_one hx'.le).le.trans (by linarith only [hx])
  have hsmall : (n : ℝ) ^ (-c) ≤ h ^ (c / (2 + c)) := by
    refine (rpow_le_rpow_of_nonpos hx' (Nat.le_ceil x) (neg_nonpos.mpr hc.le)).trans_eq ?_
    unfold x
    rw [← rpow_mul hh.le]
    congr 1
    ring
  have hlarge : h * x ^ 2 = h ^ (c / (2 + c)) := by
    calc
      _ = h ^ ((1 : ℝ) + (-1 / (2 + c) + -1 / (2 + c))) := by
        rw [rpow_add hh, rpow_one, rpow_add hh, sq]
      _ = _ := by congr 1; field_simp; ring
  refine (hbound n hn).trans ?_
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 2
  calc
    _ ≤ A * h ^ (c / (2 + c)) + h * (B * (2 * x) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hsmall hA)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hB) hh.le)
    _ = _ := by rw [← hlarge]; ring

/-- Critical magnetization in a field from a wired power bound. The finite-volume
comparison is needed only eventually for each fixed window. -/
theorem field_rate {m : ℝ → ℝ} {wired : ℕ → ℝ} {M : ℝ → ℕ → ℝ}
    {A B c : ℝ} (hc : 0 < c) (hA : 0 < A) (hB : 0 ≤ B)
    (hw : ∀ n : ℕ, 1 ≤ n → wired n ≤ A * (n : ℝ) ^ (-c))
    (hlim : ∀ h ∈ Set.Ioc (0 : ℝ) 1, Tendsto (M h) atTop (𝓝 (m h)))
    (hfinite : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n →
      ∀ᶠ N in atTop, M h N ≤ wired n + h * (B * (n : ℝ) ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, m h ≤ C * h ^ (c / (2 + c)) := by
  refine ⟨A + 4 * B, by positivity, ?_⟩
  intro h hh
  apply optimize hh.1 hh.2 hc hA.le hB
  intro n hn
  exact (le_of_tendsto (hlim h hh) (hfinite h hh n hn)).trans (add_le_add_left (hw n hn) _)

end StatMech.RandomCurrent.FieldRate
