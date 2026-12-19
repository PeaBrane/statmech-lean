module

public import StatMech.RandomCurrent.TorusTranslation
public import StatMech.RandomCurrent.TorusVariance
public import StatMech.RandomCurrent.GreenLap
import Mathlib.Tactic.Ring

/-!
# The infrared bound on the three-dimensional torus

ADCS (3.13) for real test functions. We invert the nearest-neighbor Laplacian on
the centered function. The constant mode is orthogonal to it by translation invariance.
The coefficient uses the normalization of the graph Laplacian in `Torus.lap`.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Torus
open Box NearestNeighbor

variable {N : ℕ} [NeZero N]

/-- The constant mode has no cross term with a mean-zero field. -/
theorem form_add_const (β : ℝ) (u : Vertex N → ℝ) (hu : ∑ x, u x = 0) (c : ℝ) :
    form β (fun x => u x + c) =
      form β u + c ^ 2 * (∑ x : Vertex N, ∑ y, two β x y) := by
  have h₁ : (∑ x, ∑ y, u x * c * two β x y) = 0 := by
    calc
      _ = ∑ x, u x * c * ∑ y, two β (0 : Vertex N) y := by
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, row_sum_eq β x 0]
      _ = 0 := by rw [← sum_mul, ← sum_mul, hu, zero_mul, zero_mul]
  have h₂ : (∑ x, ∑ y, u y * c * two β x y) = 0 := by
    rw [sum_comm]
    refine Eq.trans ?_ h₁
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [two_comm β y x]
  rw [← add_zero (form β u), ← h₁, ← add_zero (form β u), ← h₂]
  simp only [form, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem lap_scale (a : ℝ) (u : Vertex N → ℝ) (x : Vertex N) :
    lap (fun y => a * u y) x = a * lap u x := by
  simp only [lap, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {n : ℕ} [NeZero n] {β : ℝ}

/-- The finite Green operator acts as an inverse of the graph Laplacian on mean-zero
fields, since the Fourier mode at frequency zero has weight zero. -/
def potential (a : Vertex (2*n) → ℝ) (x : Vertex (2*n)) : ℝ :=
  ∑ y, a y * g y x

theorem lap_potential (a : Vertex (2*n) → ℝ) (x : Vertex (2*n)) :
    lap (potential a) x = a x - (∑ y, a y) / ((2 * (n : ℝ)) ^ 3) := by
  unfold potential
  rw [lap_sum univ (fun y z => a y * g y z)]
  simp only [lap_scale, lap_g, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [← sum_mul, ← mul_div_assoc, mul_one]
  simp

theorem sum_potential (a : Vertex (2*n) → ℝ) : ∑ x, potential a x = 0 := by
  unfold potential
  rw [sum_comm]
  exact sum_eq_zero fun y _ => by rw [← mul_sum, sum_g, mul_zero]

theorem potential_energy (a : Vertex (2*n) → ℝ) :
    ∑ x, potential a x * lap (potential a) x =
      ∑ x, ∑ y, a x * a y * greenSum n (coord x - coord y) := by
  simp only [lap_potential, mul_sub, sum_sub_distrib]
  rw [← sum_mul, sum_potential, zero_mul, sub_zero]
  refine sum_congr rfl fun x _ => ?_
  rw [potential, sum_mul]
  exact sum_congr rfl fun _ _ => by unfold g; ring

/-- Gaussian domination bounds the two-point quadratic form for arbitrary signed weights. -/
theorem torus_bound_weighted (hβ : 0 < β) (hg : Gaussian (2 * n) β)
    (a : Vertex (2 * n) → ℝ) :
    form β a ≤ (1 / β) * (∑ x, ∑ y, a x * a y * greenSum n (coord x - coord y)) +
      zeroMode (2 * n) β * (∑ x, a x) ^ 2 := by
  let c := (∑ y, a y) / ((2 * (n : ℝ)) ^ 3)
  have hsplit : (fun x => lap (potential a) x + c) = a :=
    funext fun x => by rw [lap_potential]; exact sub_add_cancel _ _
  have hform := form_add_const β _ (sum_lap (potential a)) c
  have hbound := form_lap_le hβ hg (potential a)
  rw [hsplit] at hform
  rw [hform]
  rw [potential_energy] at hbound
  refine add_le_add hbound (le_of_eq ?_)
  unfold c zeroMode
  push_cast
  ring

section Samples
variable {ι : Type*}

/-- Multiplicities of sampled sites. The sampling map can have repetitions. -/
def samples (B : Finset ι) (f : ι → Vertex N) (x : Vertex N) : ℝ :=
  ∑ i ∈ B, if x = f i then 1 else 0

omit [NeZero N] in
theorem sum_samples_mul (B : Finset ι) (f : ι → Vertex N) (w : Vertex N → ℝ) :
    ∑ x, samples B f x * w x = ∑ i ∈ B, w (f i) := by
  simp only [samples, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

omit [NeZero N] in
theorem sum_samples (B : Finset ι) (f : ι → Vertex N) :
    ∑ x, samples B f x = B.card := by
  simpa using sum_samples_mul B f (fun _ => 1)

omit [NeZero N] in
theorem samples_pair (B : Finset ι) (f : ι → Vertex N) (w : Vertex N → Vertex N → ℝ) :
    ∑ x, ∑ y, samples B f x * samples B f y * w x y =
      ∑ i ∈ B, ∑ j ∈ B, w (f i) (f j) := by
  simp only [mul_assoc, ← mul_sum]
  rw [sum_samples_mul B f (fun x => ∑ y, samples B f y * w x y)]
  exact sum_congr rfl fun i _ => sum_samples_mul B f (w (f i))

/-- Periodic two-point bound for any finite family of sites. -/
theorem torus_bound_exact (hβ : 0 < β) (hg : Gaussian (2 * n) β) (B : Finset ι)
    (f : ι → Vertex (2 * n)) :
    (∑ i ∈ B, ∑ j ∈ B, two β (f i) (f j)) ≤
      (1 / β) * (∑ i ∈ B, ∑ j ∈ B, greenSum n (coord (f i) - coord (f j))) +
      zeroMode (2 * n) β * (B.card : ℝ) ^ 2 := by
  have h := torus_bound_weighted hβ hg (samples B f)
  rwa [form, samples_pair B f (two β), samples_pair B f (fun x y => greenSum n
    (coord x - coord y)), sum_samples] at h

/-- A relaxed version for estimates that split the two modes by Cauchy–Schwarz. -/
theorem torus_bound (hβ : 0 < β) (hg : Gaussian (2 * n) β) (B : Finset ι)
    (f : ι → Vertex (2 * n)) :
    (∑ i ∈ B, ∑ j ∈ B, two β (f i) (f j)) ≤
      (2 / β) * (∑ i ∈ B, ∑ j ∈ B, greenSum n (coord (f i) - coord (f j))) +
      2 * zeroMode (2 * n) β * (B.card : ℝ) ^ 2 := by
  have h := torus_bound_exact hβ hg B f
  have hn := form_nonneg β (samples B f)
  rw [form, samples_pair] at hn
  exact h.trans ((le_add_of_nonneg_right (hn.trans h)).trans_eq (by ring))

end Samples

end StatMech.RandomCurrent.Torus
