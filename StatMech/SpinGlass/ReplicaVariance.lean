module

public import StatMech.SpinGlass.Overlap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Comparing total and thermal overlap fluctuations

The same disorder is used for every replica. We compare moments of two pairs that
share one replica with those of two disjoint pairs. The only model-specific input to
the comparison is the sign of the three-replica discrepancy for the chosen observable.

This is an independent implementation of the variance comparison in Franz, Parisi and
Ricci-Tersenghi, arXiv:2612.47081v1, (2.5), Lemma 1.8 and §6.8. See their Lean
distribution, DOI 10.5281/zenodo.25771197, DenseLean/src/ThermalPair.lean and
ThermalBL.lean. We use instead the discrepancy of Pei, DOI 10.5281/zenodo.25124289,
Theorem 1, as an explicit hypothesis. No Gaussian input or positive lower bound
on the total variance is assumed by the definitions or established here.

For a probabilistic interpretation, take a disorder probability and a measurable
kernel of Gibbs laws. The algebraic comparisons need only integrability of the
displayed moments and also hold for general measures satisfying those assumptions.
-/

@[expose] public section
open StatMech MeasureTheory
noncomputable section
namespace StatMech.SpinGlass.ReplicaVariance

variable {S : Type*} [Fintype S] (μ : Weight S) (F : S → S → ℝ)

/-- The conditional mean of F₁₂ at fixed disorder. -/
def pairMean : ℝ := μ.expect fun s => μ.expect (F s)

/-- The conditional moment of F₁₂ F₁₃, given disorder. -/
def shared : ℝ := μ.expect fun s => (μ.expect (F s)) ^ 2

/-- Conditioning also on the first spin sample increases the second moment of the mean. -/
theorem disjoint_le_shared : (pairMean μ F) ^ 2 ≤ shared μ F := by
  let f := fun s => μ.expect (F s)
  let a := μ.expect f
  have h := μ.expect_mono (f := fun _ => (0 : ℝ))
    (g := fun s => f s ^ 2 + (-2 * a) • f s + a ^ 2)
    (fun s => by simp only [smul_eq_mul]; nlinarith [sq_nonneg (f s - a)])
  rw [μ.expect_const, μ.expect_add, μ.expect_add, μ.expect_smul, μ.expect_const,
    smul_eq_mul] at h
  change (μ.expect f) ^ 2 ≤ μ.expect (fun s => f s ^ 2)
  dsimp only [a] at h
  linarith

variable {J : Type*} [MeasurableSpace J] (P : Measure J) [IsProbabilityMeasure P]
  (w : J → Weight S)

/-- Total variance under the joint law of disorder and two replicas. -/
def joint : ℝ :=
  (∫ j, pairMean (w j) (fun s t => F s t ^ 2) ∂P) - (∫ j, pairMean (w j) F ∂P) ^ 2

/-- The disorder average of the conditional variance at fixed disorder. -/
def thermal : ℝ :=
  ∫ j, pairMean (w j) (fun s t => F s t ^ 2) - pairMean (w j) F ^ 2 ∂P

/-- Exactly the scalar discrepancy for the common-first-replica statistic. -/
def discrepancy : ℝ :=
  joint F P w - 2 * ((∫ j, shared (w j) F ∂P) - (∫ j, pairMean (w j) F ∂P) ^ 2)

omit [IsProbabilityMeasure P] in
/-- Given the three-replica inequality, the factor-two comparison follows for any geometry. -/
theorem thermal_comparison
    (_h₁ : Integrable (fun j => pairMean (w j) F) P)
    (h₂ : Integrable (fun j => pairMean (w j) (fun s t => F s t ^ 2)) P)
    (h₃ : Integrable (fun j => shared (w j) F) P)
    (h₄ : Integrable (fun j => pairMean (w j) F ^ 2) P)
    (hd : 0 ≤ discrepancy F P w) :
    joint F P w ≤ 2 * thermal F P w := by
  have h := integral_mono h₄ h₃ (fun j => disjoint_le_shared (w j) F)
  unfold discrepancy joint at hd
  unfold joint thermal
  rw [integral_sub h₂ h₄]
  linarith only [hd, h]

private theorem pair_add (G : S → S → ℝ) :
    pairMean μ (fun s t => F s t + G s t) = pairMean μ F + pairMean μ G := by
  simp only [pairMean, Weight.expect_add]

private theorem pair_scale (c : ℝ) :
    pairMean μ (fun s t => c * F s t) = c * pairMean μ F := by
  simp only [pairMean, ← smul_eq_mul, Weight.expect_smul]

private theorem pair_const (c : ℝ) : pairMean μ (fun _ _ => c) = c := by
  simp [pairMean]

private theorem pair_mono {G H : S → S → ℝ} (h : ∀ s t, G s t ≤ H s t) :
    pairMean μ G ≤ pairMean μ H :=
  μ.expect_mono fun s => μ.expect_mono (h s)

private theorem center (a : ℝ) :
    pairMean μ (fun s t => (F s t - a) ^ 2) =
      pairMean μ (fun s t => F s t ^ 2) + (-2 * a) * pairMean μ F + a ^ 2 := by
  have h (x : ℝ) : (x - a) ^ 2 = x ^ 2 + (-2 * a) * x + a ^ 2 := by ring
  simp_rw [h (F _ _)]
  rw [pair_add, pair_add, pair_const, pair_scale]

private theorem square_cost (hF : ∀ s t, |F s t| ≤ 1) :
    pairMean μ (fun s t => (F s t ^ 2) ^ 2) - pairMean μ (fun s t => F s t ^ 2) ^ 2 ≤
    4 * (pairMean μ (fun s t => |F s t| ^ 2) - pairMean μ (fun s t => |F s t|) ^ 2) := by
  let a := pairMean μ (fun s t => |F s t|)
  have ha : 0 ≤ a := (pair_const μ 0).symm.le.trans (pair_mono μ fun _ _ => abs_nonneg _)
  have hb : a ≤ 1 := (pair_mono μ hF).trans (pair_const μ 1).le
  have hp (s t : S) : (F s t ^ 2 - a ^ 2) ^ 2 ≤ 4 * (|F s t| - a) ^ 2 := by
    rw [← sq_abs (F s t), sq_sub_sq, mul_pow]
    have hs : (|F s t| + a) ^ 2 ≤ 4 := by
      nlinarith only [hF s t, abs_nonneg (F s t), ha, hb]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have h := pair_mono μ hp
  rw [pair_scale, center, center] at h
  change _ ≤ 4 * (_ - a ^ 2)
  dsimp only [a] at h ⊢
  nlinarith only [h, sq_nonneg (pairMean μ (fun s t => F s t ^ 2) -
    pairMean μ (fun s t => |F s t|) ^ 2)]

omit [IsProbabilityMeasure P] in
/-- For a bounded overlap, Pei's discrepancy sign on its square suffices for W/8 ≤ T_N.
The lower bound on W itself is an independent input. -/
theorem squared_le_thermal_abs (hF : ∀ s t, |F s t| ≤ 1)
    (h₂ : Integrable (fun j => pairMean (w j) (fun s t => F s t ^ 2)) P)
    (h₄ : Integrable (fun j => pairMean (w j) (fun s t => (F s t ^ 2) ^ 2)) P)
    (hs : Integrable (fun j => shared (w j) (fun s t => F s t ^ 2)) P)
    (hd : Integrable (fun j => pairMean (w j) (fun s t => F s t ^ 2) ^ 2) P)
    (ha : Integrable (fun j => pairMean (w j) (fun s t => |F s t|) ^ 2) P)
    (hdisc : 0 ≤ discrepancy (fun s t => F s t ^ 2) P w) :
    joint (fun s t => F s t ^ 2) P w / 8 ≤ thermal (fun s t => |F s t|) P w := by
  have hab : Integrable (fun j => pairMean (w j) (fun s t => |F s t| ^ 2)) P := by
    simpa only [sq_abs] using h₂
  have key := integral_mono (h₄.sub hd) ((hab.sub ha).const_mul 4)
    (fun j => square_cost (w j) F hF)
  simp only [Pi.sub_apply, integral_const_mul] at key
  have h := thermal_comparison (fun s t => F s t ^ 2) P w h₂ h₄ hs hd hdisc
  unfold thermal at h ⊢
  linarith only [key, h]

/-- With four independent replicas at fixed disorder, the mean squared difference of
the two pair observations is exactly twice their conditional variance. -/
theorem four_replica_gap :
    pairMean μ (fun s t => pairMean μ (fun u v => (F u v - F s t) ^ 2)) =
      2 * (pairMean μ (fun s t => F s t ^ 2) - pairMean μ F ^ 2) := by
  have h (s t : S) : pairMean μ (fun u v => (F u v - F s t) ^ 2) =
      pairMean μ (fun u v => F u v ^ 2) + (-2 * pairMean μ F) * F s t + F s t ^ 2 := by
    rw [center]
    ring
  simp_rw [h]
  rw [pair_add, pair_add, pair_const, pair_scale]
  ring

/-- The normalized overlap is a valid bounded test for the comparison. -/
theorem abs_siteOverlap_le_one {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (σ τ : V → Bool) : |siteOverlap σ τ| ≤ 1 := by
  have pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [siteOverlap, abs_div, abs_of_pos pos, div_le_iff₀ pos, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hab (u v : Bool) : |Tilt.sign u * Tilt.sign v| = 1 := by
    cases u <;> cases v <;> norm_num [Tilt.sign]
  simp [hab]

end StatMech.SpinGlass.ReplicaVariance
