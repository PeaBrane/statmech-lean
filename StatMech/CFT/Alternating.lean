module

public import StatMech.CFT.Neutral
public import StatMech.CFT.CrossODE
public import StatMech.Analysis.Pfaff
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Alternating neutral four-spin blocks

Pfaff's transformation identifies the two alternating blocks with the crossed neutral
germs. Their common differential equation is invariant under reflection about 1/2,
so both local bases solve it on the overlap of the two unit disks.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState.FourSpin
open Channel

/-- Alternating block with identity leading channel at zero. -/
def altVacuum (z : ℂ) :=
  z ^ (-2 / 15 : ℂ) * (1 - z) ^ (4 / 15 : ℂ) * ordinaryHypergeometric (1/5 : ℂ) (4/5) (3/5) z

/-- Alternating block with energy leading channel at zero. -/
def altEnergy (z : ℂ) :=
  z ^ (4 / 15 : ℂ) * (1 - z) ^ (4 / 15 : ℂ) * ordinaryHypergeometric (3/5 : ℂ) (6/5) (7/5) z

private theorem alt_pfaff (q : Channel) (h r α β : ℂ)
    (he : 4 / 15 + -α = -h + -exponent q)
    (hg : ordinaryHypergeometric α (c q - β) (c q) = gauss q) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ^ r * (1 - z) ^ (4 / 15 : ℂ) * ordinaryHypergeometric α β (c q) z =
      z ^ r * crossed h (residual q) z := by
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - z ∈ Complex.slitPlane :=
    (show ContinuousAt (fun z : ℂ ↦ 1 - z) 0 by fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
  have hp := gauss_pfaff (a := α) (b := β) (c := c q) (fun n ↦ (parameters q n).2.2)
  filter_upwards [hs, hp] with z hz hpz
  have hn := Complex.slitPlane_ne_zero hz
  have ht : 1 - flip z = (1 - z)⁻¹ := by
    rw [flip, ← neg_sub 1 z]
    field_simp
    ring
  rw [hpz, hg, mul_assoc, crossed, residual, ht,
    Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hz), ← Complex.cpow_neg,
    ← mul_assoc _ _ (gauss q (flip z)), ← mul_assoc _ _ (gauss q (z / (z - 1))),
    ← Complex.cpow_add _ _ hn, ← Complex.cpow_add _ _ hn, he]
  rfl

/-- The vacuum formula represents the crossed vacuum near zero. -/
theorem altVacuum_crossed :
    ∀ᶠ z in 𝓝 (0 : ℂ), altVacuum z = z ^ (-2 / 15 : ℂ) * crossed 0 (residual vacuum) z := by
  apply alt_pfaff vacuum 0 (-2/15) (1/5) (4/5) (by norm_num [exponent])
  rw [show c vacuum - 4 / 5 = b vacuum by norm_num [b, c]]
  rfl

/-- The energy formula includes the crossing factor of weight 2/5. -/
theorem altEnergy_crossed :
    ∀ᶠ z in 𝓝 (0 : ℂ), altEnergy z =
      z ^ (4 / 15 : ℂ) * crossed (2/5) (residual energy) z := by
  apply alt_pfaff energy (2/5) (4/15) (3/5) (6/5) (by norm_num [exponent])
  rw [show c energy - 6 / 5 = a energy by norm_num [a, c]]
  funext z
  rw [gauss, ordinaryHypergeometric, ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]
  rfl

/-- Leading coefficient after clearing the poles at the two singularities. -/
def altA (z : ℂ) := (z * (1 - z)) ^ 2

/-- First derivative coefficient, odd under reflection. -/
def altB (z : ℂ) := z * (1 - z) * (13 / 15 * (1 - 2 * z))

/-- Coefficient on the right-hand side, even under reflection. -/
def altC (z : ℂ) := 8 / 225 + 2 / 45 * (z * (1 - z))

/-- The alternating equation at a point. -/
def AltODE (f : ℂ → ℂ) (z : ℂ) : Prop :=
  altA z * deriv (deriv f) z + altB z * deriv f z - altC z * f z = 0

variable {z : ℂ} {f : ℂ → ℂ}

/-- Reflection preserves the equation since the first derivative changes sign. -/
theorem AltODE.reflect (he : AltODE f (1 - z)) : AltODE (fun x ↦ f (1 - x)) z := by
  have hd : deriv (fun x ↦ f (1 - x)) = -(fun x ↦ deriv f (1 - x)) :=
    funext fun x ↦ deriv_comp_const_sub f 1 x
  unfold AltODE altA altB altC at *
  rw [hd, deriv.neg, deriv_comp_const_sub, Pi.neg_apply]
  linear_combination he

/-- Both disks exclude the opposite center. -/
theorem altA_ne_zero (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) : altA z ≠ 0 :=
  crossA_ne_zero hz hw

private def altLift (f : ℂ → ℂ) (x : ℂ) :=
  x ^ (-2 / 15 : ℂ) * ((1 - x) ^ (4 / 15 : ℂ) * f x)

private theorem altVacuum_eq :
    altVacuum = altLift (ordinaryHypergeometric (1/5 : ℂ) (4/5) (3/5)) :=
  funext fun _ ↦ mul_assoc _ _ _

private theorem altEnergy_eq :
    altEnergy = altLift (gaussSecond (1/5) (4/5) (3/5)) := by
  funext x
  have hp : x ^ (-2 / 15 : ℂ) * x ^ (1 - 3/5 : ℂ) = x ^ (4 / 15 : ℂ) := by
    by_cases hx : x = 0
    · rw [hx, Complex.zero_cpow (by norm_num : (-2 / 15 : ℂ) ≠ 0),
        Complex.zero_cpow (by norm_num : (4 / 15 : ℂ) ≠ 0), zero_mul]
    rw [← Complex.cpow_add _ _ hx, show (-2 / 15 : ℂ) + (1 - 3 / 5) = 4 / 15 by norm_num]
  rw [altEnergy, altLift, gaussSecond, show (1/5 : ℂ) + 1 - 3/5 = 3/5 by norm_num,
    show (4/5 : ℂ) + 1 - 3/5 = 6/5 by norm_num, show (2 : ℂ) - 3/5 = 7/5 by norm_num,
    ← hp]
  ring

private theorem altLift_analytic (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (altLift f) z := by
  have hs : 1 - z ∈ Complex.slitPlane := slit_of_norm_sub (by simpa using hz)
  have ht : AnalyticAt ℂ (fun x : ℂ ↦ 1 - x) z := by fun_prop
  exact (analyticAt_id.cpow (analyticAt_const (v := (-2/15 : ℂ))) (slit_of_norm_sub hw)).mul
    ((ht.cpow (analyticAt_const (v := (4/15 : ℂ))) hs).mul hf)

private theorem altSecond_analytic (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    AnalyticAt ℂ (gaussSecond (1/5) (4/5) (3/5)) z :=
  (analyticAt_id.cpow (analyticAt_const (v := (1 - 3/5 : ℂ))) (slit_of_norm_sub hw)).mul
    (gauss_analyticAt hz)

/-- Holomorphy of the principal vacuum block on the overlap. -/
theorem altVacuum_analytic (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) : AnalyticAt ℂ altVacuum z := by
  rw [altVacuum_eq]
  exact altLift_analytic hz hw (gauss_analyticAt hz)

/-- Holomorphy of the principal energy block on the overlap. -/
theorem altEnergy_analytic (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) : AnalyticAt ℂ altEnergy z := by
  rw [altEnergy_eq]
  exact altLift_analytic hz hw (altSecond_analytic hz hw)

private theorem altLift_ode (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) (hf : AnalyticAt ℂ f z)
    (he : z * (1 - z) * deriv (deriv f) z + (3/5 - (1/5 + 4/5 + 1) * z) * deriv f z -
      1/5 * (4/5) * f z = 0) : AltODE (altLift f) z := by
  have hs : 1 - z ∈ Complex.slitPlane := slit_of_norm_sub (by simpa using hz)
  have ht := cpow_gauss_ode (-2/15) (4/15) (slit_of_norm_sub hw) hs hf he
  dsimp only at ht
  unfold AltODE altA altB altC altLift
  linear_combination ht

/-- The first Gauss solution yields the alternating vacuum block. -/
theorem altVacuum_ode (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) : AltODE altVacuum z := by
  rw [altVacuum_eq]
  exact altLift_ode hz hw (gauss_analyticAt hz) (gauss_ode (a := 1/5) (b := 4/5)
    (c := 3/5) (fun n ↦ (parameters vacuum n).2.2) hz)

/-- The second Frobenius solution gives the energy block in the same equation. -/
theorem altEnergy_ode (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) : AltODE altEnergy z := by
  have hc : ∀ n : ℕ, (n : ℂ) ≠ -(2 - 3/5) := by
    rw [show (2 : ℂ) - 3/5 = c energy by norm_num [c]]
    exact fun n ↦ (parameters energy n).2.2
  rw [altEnergy_eq]
  exact altLift_ode hz hw (altSecond_analytic hz hw)
    (gaussSecond_ode (a := 1/5) (b := 4/5) (c := 3/5) hc hz (slit_of_norm_sub hw))

/-- The vacuum block at the other singularity solves the same equation. -/
theorem altVacuum_reflect_ode (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    AltODE (fun x ↦ altVacuum (1 - x)) z :=
  (altVacuum_ode hw (by simpa using hz)).reflect

/-- The energy block at the other singularity solves the same equation. -/
theorem altEnergy_reflect_ode (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    AltODE (fun x ↦ altEnergy (1 - x)) z :=
  (altEnergy_ode hw (by simpa using hz)).reflect

end StatMech.ThreeState.FourSpin
