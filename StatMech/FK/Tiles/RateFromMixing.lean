module

public import StatMech.FK.Tiles.TransferLaw
public import Mathlib.Data.Nat.Dist
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Function.DependsOn

/-!
# Variance of square averages from mixing

For a centered cylinder test, the expectation of the squared average is an average of
two-point functions. At any fixed separation threshold, each row has only a bounded number
of nearby partners. Qualitative mixing controls all other terms.
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace StatMech.Tiles.LocalLaw

variable {f : Plane → ℝ}

private theorem IsCylinder.factor (hf : IsCylinder f) :
    ∃ (s : Finset (ℤ × ℤ)) (g : (↥s → Bool) → ℝ), f = fun ω ↦ g fun x ↦ ω x.val := by
  obtain ⟨s, hs⟩ := hf
  have hd : DependsOn f (s : Set (ℤ × ℤ)) := fun {_ _} ↦ hs _ _
  obtain ⟨g, hg⟩ := dependsOn_iff_exists_comp.mp hd
  exact ⟨s, g, hg⟩

/-- A real cylinder test is measurable in the product σ-algebra. -/
theorem IsCylinder.measurable (hf : IsCylinder f) : Measurable f := by
  obtain ⟨s, g, rfl⟩ := hf.factor
  have hm : Measurable (fun ω : Plane ↦ fun x : ↥s ↦ ω x.val) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply x.val
  exact (measurable_of_finite g).comp hm

/-- The bound for a cylinder test is uniform over all plane configurations. -/
theorem IsCylinder.bounded (hf : IsCylinder f) : ∃ B : ℝ, ∀ ω, |f ω| ≤ B := by
  obtain ⟨s, g, rfl⟩ := hf.factor
  obtain ⟨B, hB⟩ := (Set.finite_range fun t ↦ |g t|).bddAbove
  exact ⟨B, fun ω ↦ hB ⟨fun x ↦ ω x.val, rfl⟩⟩

/-- No moment assumption is needed for cylinder tests under finite laws. -/
theorem IsCylinder.integrable (hf : IsCylinder f) (μ : Measure Plane) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨B, hB⟩ := hf.bounded
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable B
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hB ω)

private def sep (i j : ℕ × ℕ) := max (Nat.dist i.1 j.1) (Nat.dist i.2 j.2)

private def offsets (R : ℕ) := Icc (-(R : ℤ)) R ×ˢ Icc (-(R : ℤ)) R

private theorem card_near (H R : ℕ) (i : ℕ × ℕ) :
    ((window H).filter fun j ↦ sep i j < R).card ≤ (offsets R).card := by
  refine card_le_card_of_injOn (fun j ↦ ((j.1 : ℤ) - i.1, (j.2 : ℤ) - i.2)) ?_ ?_
  · intro j hj
    have h := (mem_filter.mp hj).2
    simp only [sep, max_lt_iff, Nat.dist] at h
    exact mem_product.mpr ⟨mem_Icc.mpr (by dsimp; omega), mem_Icc.mpr (by dsimp; omega)⟩
  · intro j _ k _ he
    simp only [Prod.mk.injEq, sub_left_inj, Nat.cast_inj] at he
    exact Prod.ext he.1 he.2

private theorem row_bound {C : ℕ × ℕ → ℕ × ℕ → ℝ} {B δ : ℝ} {R : ℕ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hb : ∀ i j, |C i j| ≤ B)
    (hR : ∀ i j, R ≤ sep i j → |C i j| ≤ δ) (H : ℕ) (i : ℕ × ℕ) :
    |∑ j ∈ window H, C i j| ≤ (window H).card * δ + (offsets R).card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ window H, (δ + if sep i j < R then B else 0) := by
      refine sum_le_sum fun j _ ↦ ?_
      split_ifs with h
      · exact (hb i j).trans (le_add_of_nonneg_left hδ)
      · rw [add_zero]
        exact hR i j (le_of_not_gt h)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast card_near H R i) hB)

private theorem tendsto_pairs {C : ℕ × ℕ → ℕ × ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i j, |C i j| ≤ B)
    (hc : Tendsto (fun ij : (ℕ × ℕ) × (ℕ × ℕ) ↦ C ij.1 ij.2)
      (comap (fun ij ↦ sep ij.1 ij.2) atTop) (𝓝 0)) :
    Tendsto (fun H ↦ (∑ i ∈ window H, ∑ j ∈ window H, C i j) / ((window H).card : ℝ) ^ 2)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hδ := half_pos hε
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 (Metric.tendsto_nhds.1 hc _ hδ))
  have hfar (i j : ℕ × ℕ) (h : R ≤ sep i j) : |C i j| ≤ ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using (hR _ h (i, j) rfl).le
  obtain ⟨K, hK⟩ := exists_nat_gt ((offsets R).card * B / (ε / 2))
  filter_upwards [eventually_ge_atTop K] with H hH
  have hN : H < (window H).card := by
    rw [window, card_product, card_range]
    nlinarith
  have hp : 0 < ((window H).card : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hsmall : (offsets R).card * B < (window H).card * (ε / 2) :=
    (div_lt_iff₀ hδ).mp (hK.trans (by exact_mod_cast hH.trans_lt hN))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hp 2)]
  apply (div_lt_iff₀ (pow_pos hp 2)).2
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (sum_le_sum fun i _ ↦ row_bound hB hδ.le hb hfar H i).trans_lt ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_lt_mul_of_pos_left (add_lt_add_right hsmall _) hp).trans_eq (by ring)

private theorem integral_sq_average (μ : Measure Plane) [IsFiniteMeasure μ] (hf : IsCylinder f)
    (H : ℕ) :
    (∫ ω, (average H f ω) ^ 2 ∂μ) =
      (∑ i ∈ window H, ∑ j ∈ window H,
        ∫ ω, f (ω ∘ translate i) * f (ω ∘ translate j) ∂μ) / ((window H).card : ℝ) ^ 2 := by
  have hi (i j : ℕ × ℕ) :
      Integrable (fun ω ↦ f (ω ∘ translate i) * f (ω ∘ translate j)) μ := by
    apply IsCylinder.integrable
    obtain ⟨s, hs⟩ := hf
    refine ⟨s.image (translate i) ∪ s.image (translate j), fun ω η h ↦ ?_⟩
    exact congrArg₂ (· * ·)
      (hs _ _ fun x hx ↦ h _ (mem_union_left _ (mem_image_of_mem _ hx)))
      (hs _ _ fun x hx ↦ h _ (mem_union_right _ (mem_image_of_mem _ hx)))
  simp only [average, div_pow, integral_div]
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  exact congrArg (· / _) (sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hi i j)

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- It suffices that each mean-zero cylinder test has vanishing correlation with its
even translates, uniformly in the two locations as their separation tends to infinity. -/
theorem varianceDecay_of_centered
    (hmix : ∀ g, IsCylinder g → (∫ ω, g ω ∂μ) = 0 →
      Tendsto (fun ij : (ℕ × ℕ) × (ℕ × ℕ) ↦
        ∫ ω, g (ω ∘ translate ij.1) * g (ω ∘ translate ij.2) ∂μ)
        (comap (fun ij ↦ max (Nat.dist ij.1.1 ij.2.1) (Nat.dist ij.1.2 ij.2.2)) atTop) (𝓝 0)) :
    VarianceDecay (fun f ↦ ∫ ω, f ω ∂μ) := by
  intro f hf
  let g : Plane → ℝ := fun ω ↦ f ω - ∫ η, f η ∂μ
  have hg : IsCylinder g := by
    obtain ⟨s, hs⟩ := hf
    exact ⟨s, fun ω η h ↦ congrArg (· - ∫ ξ, f ξ ∂μ) (hs ω η h)⟩
  have hz : (∫ ω, g ω ∂μ) = 0 := by
    simp [g, integral_sub (hf.integrable μ) (integrable_const _)]
  obtain ⟨B, hB⟩ := hg.bounded
  let C (i j : ℕ × ℕ) := ∫ ω, g (ω ∘ translate i) * g (ω ∘ translate j) ∂μ
  have hb (i j : ℕ × ℕ) : |C i j| ≤ B ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := μ) (C := B ^ 2)
      (f := fun ω ↦ g (ω ∘ translate i) * g (ω ∘ translate j)) (ae_of_all _ ?_)).trans_eq
        (by simp)
    intro ω
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hB _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hB ω))
  refine (tendsto_pairs (sq_nonneg B) hb (hmix g hg hz)).congr fun H ↦ ?_
  rw [← integral_sq_average μ hg]
  have hp : ((window H).card : ℝ) ≠ 0 := by
    rw [window, card_product, card_range]
    positivity
  simp only [average, g, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hp]

/-- Uniform mixing of even translates of real cylinder tests gives the mean-square decay
used to transfer the local limit from the reference law. No quantitative rate is required. -/
theorem varianceDecay_of_mixing
    (hmix : ∀ f g, IsCylinder f → IsCylinder g →
      Tendsto (fun ij : (ℕ × ℕ) × (ℕ × ℕ) ↦
        ∫ ω, f (ω ∘ translate ij.1) * g (ω ∘ translate ij.2) ∂μ)
        (comap (fun ij ↦ max (Nat.dist ij.1.1 ij.2.1) (Nat.dist ij.1.2 ij.2.2)) atTop)
        (𝓝 ((∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ)))) :
    VarianceDecay (fun f ↦ ∫ ω, f ω ∂μ) := by
  apply varianceDecay_of_centered
  intro g hg hz
  simpa only [hz, zero_mul] using hmix g g hg hg

end StatMech.Tiles.LocalLaw
