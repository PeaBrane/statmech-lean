module

public import StatMech.Ising.Chain.Volume
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Trading couplings for a field

Removing the couplings `D` and raising the field by twice their total does not lower the
magnetization. The change multiplies the Boltzmann weight by an increasing function of the spins, so
this follows from the inequality of Fortuin, Kasteleyn and Ginibre.
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.RandomCurrent (Bit spin spin_zero spin_one)
open StatMech.IsingChain.VolumeGriffiths StatMech.IsingChain.VolumeEnergy
namespace StatMech.IsingChain

variable {K D : ℕ → ℝ≥0} {N : ℕ}

namespace ResponseComparison

/-- The configuration with the set `X` of plus spins. -/
def spins (X : Finset (Fin N)) (i : Fin N) : Bit := if i ∈ X then 0 else 1

theorem spin_spins (X : Finset (Fin N)) (i : Fin N) :
    spin (spins X i) = if i ∈ X then 1 else -1 := by
  unfold spins
  split_ifs <;> simp

/-- Spin configurations correspond to sets of plus spins. -/
def spinsEquiv : Finset (Fin N) ≃ (Fin N → Bit) where
  toFun := spins
  invFun σ := {i | σ i = 0}
  left_inv X := by ext i; simp [spins]
  right_inv σ := by
    funext i
    have : ∀ u : Bit, (if u = 0 then 0 else 1) = u := by decide
    simpa [spins] using this (σ i)

theorem sum_spins (F : (Fin N → Bit) → ℝ) : ∑ X, F (spins X) = ∑ σ, F σ := spinsEquiv.sum_comp F

theorem spin_mono {X Y : Finset (Fin N)} (h : X ≤ Y) (i : Fin N) :
    spin (spins X i) ≤ spin (spins Y i) := by
  rw [spin_spins, spin_spins]
  by_cases h₁ : i ∈ X
  · simp [h₁, h h₁]
  · rw [ite_eq_right h₁]
    split_ifs <;> norm_num

/-- The energy is supermodular as a function of the set of plus spins. -/
theorem full_add_full_le (K : ℕ → ℝ≥0) (g : Fin N → ℝ) (X Y : Finset (Fin N)) :
    full K N g (spins X) + full K N g (spins Y) ≤
      full K N g (spins (X ⊓ Y)) + full K N g (spins (X ⊔ Y)) := by
  have h₁ : pairEnergy K N (spins X) + pairEnergy K N (spins Y) ≤
      pairEnergy K N (spins (X ⊓ Y)) + pairEnergy K N (spins (X ⊔ Y)) := by
    simp only [pairEnergy, ← sum_add_distrib, ← mul_add]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    by_cases h₁ : i ∈ X <;> by_cases h₂ : i ∈ Y <;> by_cases h₃ : l ∈ X <;> by_cases h₄ : l ∈ Y <;>
      norm_num [spin_spins, h₁, h₂, h₃, h₄]
  have h₂ : ∑ i, g i * spin (spins X i) + ∑ i, g i * spin (spins Y i) =
      ∑ i, g i * spin (spins (X ⊓ Y) i) + ∑ i, g i * spin (spins (X ⊔ Y) i) := by
    simp only [← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h₁ : i ∈ X <;> by_cases h₂ : i ∈ Y <;> simp [spin_spins, h₁, h₂]
  unfold full
  linarith

/-- The energy gained if each coupling `D (l - i)` is replaced by fields of the same strength at
both of its ends. -/
def gain (D : ℕ → ℝ≥0) (N : ℕ) (σ : Fin N → Bit) : ℝ :=
  ∑ i : Fin N, ∑ l ∈ Ioi i,
    (D (l - i) : ℝ) * (spin (σ i) + spin (σ l) - spin (σ i) * spin (σ l))

theorem gain_mono (D : ℕ → ℝ≥0) : Monotone fun X : Finset (Fin N) ↦ gain D N (spins X) := by
  intro X Y h
  refine sum_le_sum fun i _ ↦ sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  have h₁ := spin_mono h i
  have h₂ := spin_mono h l
  have h₃ := spin_le_one (spins Y i)
  have h₄ := spin_le_one (spins X l)
  nlinarith

theorem sum_right (hD : Summable D) (i : Fin N) :
    ∑ l ∈ Ioi i, (D (l - i) : ℝ) + ∑' k : ℕ, (D (N - i + k) : ℝ) = total D := by
  have h₁ : ∑ l ∈ Ioi i, (D (l - i) : ℝ) = ∑ d ∈ range (N - (i + 1)), (D (d + 1) : ℝ) := by
    rw [← filter_lt_eq_Ioi, sum_filter]
    simp only [Fin.lt_def]
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ if (i : ℕ) < l then (D (l - i) : ℝ) else 0),
      ← sum_filter,
      show {l ∈ range N | (i : ℕ) < l} = Ico (i + 1 : ℕ) N by ext; simp; omega,
      sum_Ico_eq_sum_range]
    exact sum_congr rfl fun d _ ↦ by rw [show (i : ℕ) + 1 + d - i = d + 1 by omega]
  have h₂ (k : ℕ) : N - (i : ℕ) + k = k + (N - (i + 1)) + 1 := by omega
  simp only [h₁, h₂]
  exact ((_root_.summable_nat_add_iff 1).2 (NNReal.summable_coe.2 hD)).sum_add_tsum_nat_add _

theorem sum_left (hD : Summable D) (i : Fin N) :
    ∑ l ∈ Iio i, (D (i - l) : ℝ) + ∑' k : ℕ, (D (i + 1 + k) : ℝ) = total D := by
  have h₁ : ∑ l ∈ Iio i, (D (i - l) : ℝ) = ∑ d ∈ range i, (D (d + 1) : ℝ) := by
    rw [← filter_gt_eq_Iio, sum_filter]
    simp only [Fin.lt_def]
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ if l < (i : ℕ) then (D (i - l) : ℝ) else 0),
      ← sum_filter,
      show {l ∈ range N | l < (i : ℕ)} = range i by ext; simp; omega, ← sum_range_reflect]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [show (i : ℕ) - (i - 1 - d) = d + 1 by have := mem_range.1 hd; omega]
  have h₂ (k : ℕ) : (i : ℕ) + 1 + k = k + i + 1 := by omega
  simp only [h₁, h₂]
  exact ((_root_.summable_nat_add_iff 1).2 (NNReal.summable_coe.2 hD)).sum_add_tsum_nat_add _

theorem plusField_sub (hK : Summable K) (hD : D ≤ K) (h : ℝ) (i : Fin N) :
    plusField (K - D) N (h + 2 * total D) i = plusField K N h i +
      (∑ l ∈ Ioi i, (D (l - i) : ℝ) + ∑ l ∈ Iio i, (D (i - l) : ℝ)) := by
  have hs : Summable D := NNReal.summable_of_le hD hK
  have h₁ (a : ℕ) : ∑' k, ((K - D) (a + k) : ℝ) =
      ∑' k, (K (a + k) : ℝ) - ∑' k, (D (a + k) : ℝ) := by
    rw [← (summable_shift hK a).tsum_sub (summable_shift hs a)]
    exact tsum_congr fun k ↦ by rw [Pi.sub_apply, NNReal.coe_sub (hD _)]
  have h₂ := sum_right hs i
  have h₃ := sum_left hs i
  simp only [plusField, h₁]
  linarith

theorem full_add_gain (hK : Summable K) (hD : D ≤ K) (h : ℝ) (σ : Fin N → Bit) :
    full K N (plusField K N h) σ + gain D N σ =
      full (K - D) N (plusField (K - D) N (h + 2 * total D)) σ := by
  have h₁ : ∑ i : Fin N, ∑ l ∈ Ioi i, (D (l - i) : ℝ) * spin (σ l) =
      ∑ l : Fin N, ∑ i ∈ Iio l, (D (l - i) : ℝ) * spin (σ l) :=
    sum_comm' fun i l ↦ by simp
  have h₂ := Volume.pairEnergy_sub hD N σ
  have h₃ : gain D N σ = ∑ i : Fin N, ∑ l ∈ Ioi i, (D (l - i) : ℝ) * spin (σ i) +
      ∑ l : Fin N, ∑ i ∈ Iio l, (D (l - i) : ℝ) * spin (σ l) - pairEnergy D N σ := by
    simp only [gain, pairEnergy, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, h₁]
  simp only [full, h₂, h₃, plusField_sub hK hD, add_mul, sum_mul, sum_add_distrib]
  ring

/-- In a finite interval the mean of a spin does not decrease if the couplings `D` are removed and
the field is raised by twice their total. -/
theorem mean_le_mean (hK : Summable K) (hD : D ≤ K) (h : ℝ) (i : Fin N) :
    mean K N (plusField K N h) (fun σ ↦ spin (σ i)) ≤
      mean (K - D) N (plusField (K - D) N (h + 2 * total D)) fun σ ↦ spin (σ i) := by
  set H := full K N (plusField K N h) with hH
  set H' := full (K - D) N (plusField (K - D) N (h + 2 * total D)) with hH'
  have hexp (σ : Fin N → Bit) : Real.exp (H σ) * Real.exp (gain D N σ) = Real.exp (H' σ) := by
    rw [← Real.exp_add, hH, full_add_gain hK hD]
  have h₁ := fkg (μ := fun X ↦ Real.exp (H (spins X))) (f := fun X ↦ 1 + spin (spins X i))
    (g := fun X ↦ Real.exp (gain D N (spins X))) (fun _ ↦ (Real.exp_pos _).le)
    (fun X ↦ show (0 : ℝ) ≤ 1 + spin (spins X i) by rw [spin_spins]; split_ifs <;> norm_num)
    (fun _ ↦ (Real.exp_pos _).le) (fun _ _ hXY ↦ add_le_add le_rfl (spin_mono hXY i))
    (fun _ _ hXY ↦ Real.exp_le_exp.2 (gain_mono D hXY)) fun X Y ↦ by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (full_add_full_le K _ X Y)
  simp only [hexp, mul_left_comm (Real.exp (H _)) (1 + _)] at h₁
  rw [sum_spins fun σ ↦ Real.exp (H σ) * (1 + spin (σ i)), sum_spins fun σ ↦ Real.exp (H' σ),
    sum_spins fun σ ↦ Real.exp (H σ),
    sum_spins fun σ ↦ (1 + spin (σ i)) * Real.exp (H' σ)] at h₁
  have h₂ : (avg H fun σ ↦ 1 + spin (σ i)) ≤ avg H' fun σ ↦ 1 + spin (σ i) := by
    rw [avg, avg, div_le_div_iff₀ (part_pos H) (part_pos H'), mul_comm _ (part H), part, part]
    simpa only [mul_comm (1 + spin _)] using h₁
  rw [avg_add H fun _ ↦ 1, avg_add H' fun _ ↦ 1, avg_const, avg_const] at h₂
  exact le_of_add_le_add_left h₂

end ResponseComparison

/-- Removing the couplings `D` and raising the field by twice their total does not lower the
magnetization. -/
theorem magnetization_le_add (hK : Summable K) (hD : D ≤ K) {h : ℝ} (hh : 0 ≤ h) :
    magnetization K h ≤ magnetization (K - D) (h + 2 * total D) := by
  have hs : Summable (K - D) := NNReal.summable_of_le (fun _ ↦ tsub_le_self) hK
  have h₀ : 0 ≤ total D := tsum_nonneg fun _ ↦ NNReal.coe_nonneg _
  exact le_of_tendsto_of_tendsto' (tendsto_magnetization hK hh)
    (tendsto_magnetization hs (by positivity)) fun n ↦ ResponseComparison.mean_le_mean hK hD h _

end StatMech.IsingChain
