module

public import StatMech.Percolation.PowersOfTwo.OneDistance

/-!
# The choice of the scale

Percolation on the line with a kernel `K`, on intervals of length `2^s` with `k / 2 < s ≤ k`. The
increments `c_K(2^s) - c_K(2^(s - t))` add up to at most `t c_K(2^k)`. Each cluster size lies
between `2^(s - v - u)` and `2^(s - v)` for at most `u` values of `s`. So for some `s` both the
increment and the probability of a cluster size in this range are at most four times their averages.

* `sum_increment_le`: the increments of a monotone function.
* `exists_scale`: the choice of `s`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
open StatMech.Network (openBonds)
namespace StatMech.Excess.ScaleSelection

variable {K : ℕ → ℝ≥0} {f : ℕ → ℝ} {k t u v R n : ℕ} {X : ℝ}

theorem sum_step_le (hf : Monotone f) (h₀ : 0 ≤ f 0) (a k : ℕ) :
    ∑ s ∈ Ioc a k, (f s - f (s - 1)) ≤ f k := by
  rcases le_total k a with h | h
  · rw [Ioc_eq_empty_of_le h, sum_empty]
    exact h₀.trans (hf k.zero_le)
  have h' : ∑ s ∈ Ioc a k, (f s - f (s - 1)) = f k - f a := by
    induction k, h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [← insert_Ioc_right_eq_Ioc_add_one hk, sum_insert (by simp), ih, Nat.add_sub_cancel]
      ring
  have : 0 ≤ f a := h₀.trans (hf a.zero_le)
  linarith

/-- The increments of a monotone function over steps of length `t`. -/
theorem sum_increment_le (hf : Monotone f) (h₀ : 0 ≤ f 0) (a t k : ℕ) :
    ∑ s ∈ Ioc a k, (f s - f (s - t)) ≤ t * f k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₁ := sum_step_le (f := fun s ↦ f (s - t)) (fun _ _ h ↦ hf (Nat.sub_le_sub_right h t))
      (by simpa using h₀) a k
    have h₂ : f (k - t) ≤ f k := hf (Nat.sub_le k t)
    have h₃ : ∑ s ∈ Ioc a k, (f s - f (s - (t + 1))) = ∑ s ∈ Ioc a k, (f s - f (s - t)) +
        ∑ s ∈ Ioc a k, (f (s - t) - f (s - 1 - t)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [show s - 1 - t = s - (t + 1) by omega]
      ring
    rw [h₃]
    push_cast
    linarith

/-- The cluster of `0` has at least `2^j` points. -/
def Big (j : ℕ) : Set (Config 1) := {ω | ((2 ^ j : ℕ) : ℕ∞) ≤ (cluster ω (point 0)).encard}

theorem measurableSet_big (j : ℕ) : MeasurableSet (Big j) :=
  OneDistance.measurableSet_le_encard _ _

theorem big_anti {i j : ℕ} (h : i ≤ j) : Big j ⊆ Big i := fun ω hω ↦ by
  have hω : ((2 ^ j : ℕ) : ℕ∞) ≤ (cluster ω (point 0)).encard := hω
  exact (Nat.cast_le.mpr (Nat.pow_le_pow_right two_pos h)).trans hω

/-- **The choice of the scale.** -/
theorem exists_scale (hK : Summable K) (hk : 2 ≤ k) (hX : 0 < X) (hdef : deficit K (2 ^ k) ≤ X)
    (ht : 0 < t) (hu : 0 < u) (v : ℕ) : ∃ s, k < 2 * s ∧ s ≤ k ∧
      deficit K (2 ^ s) - deficit K (2 ^ (s - t)) ≤ 4 * t * X / k ∧
      (lineLaw K).real (Big (s - v - u) \ Big (s - v)) ≤ 4 * u / k := by
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ht₀ : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hu₀ : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  let D (s : ℕ) : ℝ := deficit K (2 ^ s) - deficit K (2 ^ (s - t))
  let p (s : ℕ) : ℝ := (lineLaw K).real (Big (s - v - u) \ Big (s - v))
  have hD : ∑ s ∈ Ioc (k / 2) k, D s ≤ t * X :=
    (sum_increment_le (f := fun s ↦ deficit K (2 ^ s)) (fun _ _ h ↦ deficit_monotone hK
      (Nat.pow_le_pow_right two_pos h)) (deficit_nonneg hK _) _ _ _).trans
        (mul_le_mul_of_nonneg_left hdef ht₀.le)
  have hp : ∑ s ∈ Ioc (k / 2) k, p s ≤ u := by
    let f (s : ℕ) : ℝ := 1 - (lineLaw K).real (Big (s - v))
    have hf : Monotone f := fun _ _ h ↦
      sub_le_sub_left (measureReal_mono (big_anti (Nat.sub_le_sub_right h v))) 1
    have h₁ := sum_increment_le hf (sub_nonneg.mpr measureReal_le_one) (k / 2) u k
    have h₂ (s : ℕ) : p s = f s - f (s - u) := by
      simp only [p, f]
      rw [measureReal_sdiff (big_anti (Nat.sub_le _ _)) (measurableSet_big _),
        Nat.sub_right_comm s u v]
      ring
    rw [sum_congr rfl fun s _ ↦ h₂ s]
    refine h₁.trans (mul_le_of_le_one_right hu₀.le ?_)
    simp only [f, sub_le_self_iff]
    exact measureReal_nonneg
  have hcard : (k : ℝ) / 2 ≤ #(Ioc (k / 2) k) := by
    rw [Nat.card_Ioc, div_le_iff₀ two_pos]
    exact_mod_cast (by omega : k ≤ (k - k / 2) * 2)
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (s := Ioc (k / 2) k)
    (f := fun s ↦ D s / (t * X) + p s / u) (g := fun _ ↦ 4 / (k : ℝ))
    ⟨k, mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩ (by
      rw [sum_add_distrib, ← sum_div, ← sum_div, sum_const, nsmul_eq_mul]
      have h₁ : (∑ s ∈ Ioc (k / 2) k, D s) / (t * X) ≤ 1 := div_le_one_of_le₀ hD (by positivity)
      have h₂ : (∑ s ∈ Ioc (k / 2) k, p s) / u ≤ 1 := div_le_one_of_le₀ hp (by positivity)
      have h₃ : (2 : ℝ) = k / 2 * (4 / k) := by
        field_simp
        norm_num
      have h₄ := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 4 / (k : ℝ))
      linarith)
  have hs := mem_Ioc.mp hs
  have hD₀ : 0 ≤ D s := sub_nonneg.mpr (deficit_monotone hK
    (Nat.pow_le_pow_right two_pos (Nat.sub_le s t)))
  have hp₀ : 0 ≤ p s := measureReal_nonneg
  refine ⟨s, by omega, hs.2, ?_, ?_⟩
  · have h₁ : D s / (t * X) ≤ 4 / k := le_trans (le_add_of_nonneg_right (by positivity)) hle
    rw [div_le_iff₀ (by positivity)] at h₁
    refine h₁.trans_eq ?_
    ring
  · have h₁ : p s / u ≤ 4 / k := le_trans (le_add_of_nonneg_left (by positivity)) hle
    rw [div_le_iff₀ hu₀] at h₁
    refine h₁.trans_eq ?_
    ring

/-- A rich point has a cluster with at least `n` points. -/
theorem le_encard_of_rich {ω : Config 1} (h : ω ∈ Rich R n 0) :
    (n : ℕ∞) ≤ (cluster ω (point 0)).encard := by
  let S : Finset (Fin (2 * R + 1)) := univ.filter fun i ↦
    (interval (2 * R + 1)).Linked (openBonds (see (0 - R) (2 * R + 1) ω)) (center R) i
  have h₁ : n ≤ #S := h
  let g (i : Fin (2 * R + 1)) : Vertex 1 := point (0 - R + (i : ℕ))
  have hg : Function.Injective g := fun i j hij ↦ by
    have := point_injective hij
    exact Fin.ext (by omega)
  calc (n : ℕ∞) ≤ (#S : ℕ∞) := Nat.cast_le.mpr h₁
    _ = (S.map ⟨g, hg⟩ : Set (Vertex 1)).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, card_map]
    _ ≤ _ := Set.encard_le_encard fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_map.mp (mem_coe.mp hx)
        have h₂ := connected_of_linked (mem_filter.mp hi).2
        have h₃ : (0 : ℤ) - R + ((center R : Fin (2 * R + 1)) : ℕ) = 0 := by simp [center]
        rwa [h₃] at h₂

/-- The defective points in terms of the size of the cluster. -/
theorem defective_subset (R i j : ℕ) : Defective R (2 ^ i) (2 ^ j) 0 ⊆ Big i \ Big j :=
  fun _ hω ↦ ⟨le_encard_of_rich hω.1, not_le.mpr hω.2⟩

end StatMech.Excess.ScaleSelection
