module

public import StatMech.SpinGlass.PowerLaw.MetricData

/-!
# Cancellation across one refinement

The loss estimate in the proof of Theorem 1 of Pei, *Power-law spin-glass order on
positive-density sets without moment assumptions*, adapting Chan's equation (16).
Keeping the child masses in both sums permits an arbitrary partition of each parent.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.SpinGlass.PowerLaw.Metric

private theorem loss_sq {ι : Type*} (S : Finset ι) (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ((∑ i ∈ S, w i * |x i|) - |∑ i ∈ S, w i * x i|) ^ 2 ≤
      2 * ∑ i ∈ S, ∑ j ∈ S, w i * w j * max 0 (-(x i * x j)) := by
  have ht : |∑ i ∈ S, w i * x i| ≤ ∑ i ∈ S, w i * |x i| := by
    simpa only [abs_mul, abs_of_nonneg (hw _)] using abs_sum_le_sum_abs (fun i ↦ w i * x i) S
  calc
    _ ≤ (∑ i ∈ S, w i * |x i|) ^ 2 - |∑ i ∈ S, w i * x i| ^ 2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr ht) (abs_nonneg (∑ i ∈ S, w i * x i))]
    _ = _ := by
      rw [sq_abs, sq, sq, sum_mul, sum_mul]
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      rw [mul_mul_mul_comm (w i) |x i| (w j), mul_mul_mul_comm (w i) (x i) (w j), ← abs_mul]
      rcases le_total 0 (x i * x j) with h | h
      · rw [abs_of_nonneg h, max_eq_left (neg_nonpos.mpr h)]
        ring
      · rw [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]
        ring

private theorem loss_le {D N m u : ℝ} (hs : D ^ 2 ≤ 2 * N) (hm : 0 < m) (hu : 0 < u) :
    D ≤ m * u + N / m / u := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hu, le_div_iff₀ hm]
  linarith only [hs, sq_nonneg (D - m * u), sq_nonneg (m * u)]

section
variable {Ω : Type*} [Fintype Ω] (μ : Weight Ω)

private theorem expect_sum {ι : Type*} (S : Finset ι) (f : ι → Ω → ℝ) :
    μ.expect (fun s ↦ ∑ i ∈ S, f i s) = ∑ i ∈ S, μ.expect (f i) := by
  simp only [Weight.expect_prob, mul_sum]
  exact sum_comm

private theorem expect_mul (a : ℝ) (f : Ω → ℝ) :
    μ.expect (fun s ↦ a * f s) = a * μ.expect f := μ.expect_smul a f

private theorem expect_div (a : ℝ) (f : Ω → ℝ) :
    μ.expect (fun s ↦ f s / a) = μ.expect f / a := by
  simp only [Weight.expect_prob, ← mul_div_assoc, ← sum_div]

private theorem expect_one_sub (f : Ω → ℝ) :
    μ.expect (fun s ↦ 1 - f s) = 1 - μ.expect f := by
  simp only [Weight.expect_prob, mul_sub, mul_one, sum_sub_distrib, μ.sum_prob]

end

variable {V : Type*}

private theorem mass_overlap (A : Finset V) (s : Pair V) :
    mass A * overlap A s = ∑ i ∈ A, Tilt.sign (s.1 i) * Tilt.sign (s.2 i) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [mass]
  have hm : 0 < mass A := Nat.cast_pos.mpr (card_pos.mpr hA)
  rw [overlap, mul_comm, div_mul_cancel₀ _ hm.ne']

private theorem sum_mass [DecidableEq V] {C : Blocks V} {I : Finset V}
    (hd : Set.PairwiseDisjoint (↑C : Set (Finset V)) id)
    (hc : C.biUnion id = I) : ∑ A ∈ C, mass A = mass I := by
  simp only [mass, ← hc, card_biUnion hd, Nat.cast_sum, id_eq]

private theorem mass_univ [Fintype V] : mass (univ : Finset V) = pop V := by simp [mass, pop]

variable [Fintype V] [DecidableEq V] {P C : Blocks V}

private theorem parent_loss (μ : Law V) (h : Refines C P) {u : ℝ} (hu : 0 < u)
    (I : Finset V) (hI : I ∈ P) :
    mass I * gap μ I ≤ (∑ A ∈ below C I, mass A * gap μ A) + mass I * u +
      (∑ A ∈ below C I, ∑ B ∈ below C I, mass A * mass B * neg μ A B) / mass I / u := by
  have hm : 0 < mass I := Nat.cast_pos.mpr (card_pos.mpr (h.coarse.inhabited I hI))
  have hd : Set.PairwiseDisjoint (↑(below C I) : Set (Finset V)) id :=
    fun _ ha _ hb hab ↦ h.fine.separate (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
  have hs (s : Pair V) :
      mass I * (1 - |overlap I s|) ≤
        (∑ A ∈ below C I, mass A * (1 - |overlap A s|)) + mass I * u +
        (∑ A ∈ below C I, ∑ B ∈ below C I,
          mass A * mass B * max 0 (-(overlap A s * overlap B s))) / mass I / u := by
    have ho : ∑ A ∈ below C I, mass A * overlap A s = mass I * overlap I s := by
      simpa only [mass_overlap, h.covers I hI, id_eq] using
        (sum_biUnion (f := fun i ↦ Tilt.sign (s.1 i) * Tilt.sign (s.2 i)) hd).symm
    have hq := loss_sq (below C I) mass (fun A ↦ overlap A s) (fun A ↦ Nat.cast_nonneg _)
    rw [ho, abs_mul, abs_of_pos hm] at hq
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_mass hd (h.covers I hI)]
    linarith only [loss_le hq hm hu]
  simpa only [Weight.expect_add, Weight.expect_const, expect_mul, expect_one_sub,
    expect_sum, expect_div, gap, neg] using μ.expect_mono hs

/-- At any positive tolerance, the charge for a split is its total mass times the
tolerance plus the average negative product weighted by the reciprocal tolerance. -/
theorem one_loss (μ : Law V) (h : Refines C P) {u : ℝ} (hu : 0 < u) :
    deficit μ P ≤ deficit μ C + pop V * u + load μ C P / u := by
  have hs := sum_le_sum (parent_loss μ h hu)
  rw [sum_add_distrib, sum_add_distrib, ← sum_biUnion h.separate, h.exhaust, ← sum_mul,
    sum_mass h.coarse.separate h.coarse.full, mass_univ, ← sum_div] at hs
  exact hs

/-- The absolute-overlap deficit at the root controls the second moment deficit. -/
theorem root_gap (μ : Law V) :
    pop V * (1 - μ.expect (fun s ↦ overlap univ s ^ 2)) ≤
      2 * deficit μ {univ} := by
  have hs (s : Pair V) : 1 - overlap univ s ^ 2 ≤ 2 * (1 - |overlap univ s|) := by
    linarith only [sq_nonneg (1 - |overlap univ s|), sq_abs (overlap univ s)]
  have h := μ.expect_mono hs
  simp only [expect_mul, expect_one_sub] at h
  rw [deficit, sum_singleton, gap, mass_univ, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

end StatMech.SpinGlass.PowerLaw.Metric
