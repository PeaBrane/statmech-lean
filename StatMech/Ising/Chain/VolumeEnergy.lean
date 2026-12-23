module

public import StatMech.Ising.Chain.Defs
public import StatMech.Ising.Chain.VolumeGriffiths

/-!
# The energy of an interval, one spin at a time

The energy of `N + 1` spins is the energy of `N` spins plus the terms of the first or the last spin.
If that spin is `+1` and all spins outside are `+1`, this is the energy of `N` spins with plus spins
outside, up to a constant.
-/

@[expose] public section
noncomputable section
open NNReal Finset
open StatMech.RandomCurrent (Bit spin spin_zero spin_one)
open StatMech.IsingChain.VolumeGriffiths
namespace StatMech.IsingChain.VolumeEnergy

variable {K D : ℕ → ℝ≥0} {N : ℕ}

/-- The logarithm of the Boltzmann weight. -/
def full (K : ℕ → ℝ≥0) (N : ℕ) (g : Fin N → ℝ) (σ : Fin N → Bit) : ℝ :=
  pairEnergy K N σ + ∑ i, g i * spin (σ i)

theorem mean_eq (K : ℕ → ℝ≥0) (N : ℕ) (g : Fin N → ℝ) (f : (Fin N → Bit) → ℝ) :
    mean K N g f = avg (full K N g) f := rfl

theorem partition_eq (K : ℕ → ℝ≥0) (N : ℕ) (g : Fin N → ℝ) :
    partition K N g = part (full K N g) := rfl

theorem partition_pos (K : ℕ → ℝ≥0) (N : ℕ) (g : Fin N → ℝ) : 0 < partition K N g :=
  part_pos _

theorem pairEnergy_mem (K : ℕ → ℝ≥0) (N : ℕ) : pairEnergy K N ∈ Positive (Fin N) :=
  mem_sum _ fun i _ ↦ mem_sum _ fun l _ ↦
    mem_const_mul (NNReal.coe_nonneg _) (mem_mul (mem_spin i) (mem_spin l))

theorem field_mem {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) :
    (fun σ : Fin N → Bit ↦ ∑ i, g i * spin (σ i)) ∈ Positive (Fin N) :=
  mem_sum _ fun i _ ↦ mem_const_mul (hg i) (mem_spin i)

theorem full_mem (K : ℕ → ℝ≥0) {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) :
    full K N g ∈ Positive (Fin N) := mem_add (pairEnergy_mem K N) (field_mem hg)

theorem pairEnergy_eq_ite (K : ℕ → ℝ≥0) (N : ℕ) (σ : Fin N → Bit) : pairEnergy K N σ =
    ∑ i : Fin N, ∑ l : Fin N, if i < l then (K (l - i) : ℝ) * (spin (σ i) * spin (σ l)) else 0 := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter, filter_lt_eq_Ioi]

theorem pairEnergy_first (K : ℕ → ℝ≥0) (N : ℕ) (σ : Fin (N + 1) → Bit) :
    pairEnergy K (N + 1) σ = pairEnergy K N (Fin.tail σ) +
      spin (σ 0) * ∑ l : Fin N, (K (l + 1) : ℝ) * spin (σ l.succ) := by
  rw [pairEnergy_eq_ite, pairEnergy_eq_ite, Fin.sum_univ_succ, add_comm, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]
    simp [Fin.tail]
  · rw [Fin.sum_univ_succ]
    simp [mul_left_comm]

theorem pairEnergy_last (K : ℕ → ℝ≥0) (N : ℕ) (σ : Fin (N + 1) → Bit) :
    pairEnergy K (N + 1) σ = pairEnergy K N (Fin.init σ) +
      spin (σ (Fin.last N)) * ∑ l : Fin N, (K (N - l) : ℝ) * spin (σ l.castSucc) := by
  rw [pairEnergy_eq_ite, pairEnergy_eq_ite, Fin.sum_univ_castSucc, mul_sum]
  simp only [Fin.sum_univ_castSucc, sum_add_distrib]
  simp [Fin.init, Fin.castSucc_lt_last, Fin.not_lt.mpr (Fin.le_last _), mul_assoc,
    mul_comm (spin (σ (Fin.last N)))]

theorem summable_shift (hK : Summable K) (a : ℕ) : Summable fun k : ℕ ↦ (K (a + k) : ℝ) :=
  (NNReal.summable_coe.mpr hK).comp_injective (add_right_injective a)

theorem plusField_nonneg (K : ℕ → ℝ≥0) {h : ℝ} (hh : 0 ≤ h) (i : Fin N) :
    0 ≤ plusField K N h i :=
  add_nonneg hh (add_nonneg (tsum_nonneg fun _ ↦ NNReal.coe_nonneg _)
    (tsum_nonneg fun _ ↦ NNReal.coe_nonneg _))

theorem plusField_first (hK : Summable K) (h : ℝ) (i : Fin N) :
    plusField K N h i = plusField K (N + 1) h i.succ + K (i + 1) := by
  have h₁ := (summable_shift hK (i + 1)).tsum_eq_zero_add
  unfold plusField
  rw [h₁]
  simp only [Fin.val_succ, Nat.add_sub_add_right, add_zero, add_assoc, add_comm 1]
  ring

theorem plusField_last (hK : Summable K) (h : ℝ) (i : Fin N) :
    plusField K N h i = plusField K (N + 1) h i.castSucc + K (N - i) := by
  have h₁ := (summable_shift hK (N - i)).tsum_eq_zero_add
  have h₂ (k : ℕ) : N + 1 - (i : ℕ) + k = N - i + (k + 1) := by omega
  unfold plusField
  rw [h₁]
  simp only [Fin.val_castSucc, add_zero, h₂]
  ring

theorem full_first (hK : Summable K) (h : ℝ) (τ : Fin N → Bit) :
    full K (N + 1) (plusField K (N + 1) h) (Fin.cons 0 τ) =
      full K N (plusField K N h) τ + plusField K (N + 1) h 0 := by
  have h₁ (i : Fin N) := plusField_first hK h i
  simp only [full, pairEnergy_first, Fin.tail_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    spin_zero, h₁, add_mul, sum_add_distrib]
  ring

theorem full_last (hK : Summable K) (h : ℝ) (τ : Fin N → Bit) :
    full K (N + 1) (plusField K (N + 1) h) (Fin.snoc (α := fun _ ↦ Bit) τ 0) =
      full K N (plusField K N h) τ + plusField K (N + 1) h (Fin.last N) := by
  have h₁ (i : Fin N) := plusField_last hK h i
  simp only [full, pairEnergy_last, Fin.init_snoc, Fin.sum_univ_castSucc, Fin.snoc_last,
    Fin.snoc_castSucc, spin_zero, h₁, add_mul, sum_add_distrib]
  ring

theorem sum_bit (f : Bit → ℝ) : ∑ u, f u = f 0 + f 1 := by
  rw [show (univ : Finset Bit) = {0, 1} by decide, sum_pair (by decide)]

theorem sum_first (G : (Fin (N + 1) → Bit) → ℝ) :
    ∑ σ, G σ = ∑ τ : Fin N → Bit, (G (Fin.cons 0 τ) + G (Fin.cons 1 τ)) := by
  rw [← (Fin.consEquiv fun _ : Fin (N + 1) ↦ Bit).sum_comp, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun τ _ ↦ sum_bit _

theorem sum_last (G : (Fin (N + 1) → Bit) → ℝ) :
    ∑ σ, G σ = ∑ τ : Fin N → Bit, (G (Fin.snoc (α := fun _ ↦ Bit) τ 0) +
      G (Fin.snoc (α := fun _ ↦ Bit) τ 1)) := by
  rw [← (Fin.snocEquiv fun _ : Fin (N + 1) ↦ Bit).sum_comp, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun τ _ ↦ sum_bit _

/-- If a spin outside the interval is added on the left, the means do not increase. -/
theorem mean_succ_le (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) (i : Fin N) :
    mean K (N + 1) (plusField K (N + 1) h) (fun σ ↦ spin (σ i.succ)) ≤
      mean K N (plusField K N h) fun σ ↦ spin (σ i) := by
  have hG : (fun σ : Fin (N + 1) → Bit ↦ 1 + spin (σ 0)) ∈ Positive (Fin (N + 1)) :=
    mem_add (mem_const zero_le_one) (mem_spin 0)
  have hsum (F : (Fin (N + 1) → Bit) → ℝ) : ∑ σ, Real.exp (full K (N + 1)
      (plusField K (N + 1) h) σ) * (F σ * (1 + spin (σ 0))) =
        Real.exp (plusField K (N + 1) h 0) * 2 * ∑ τ : Fin N → Bit,
          Real.exp (full K N (plusField K N h) τ) * F (Fin.cons 0 τ) := by
    rw [sum_first, mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [full_first hK, Real.exp_add, Fin.cons_zero, Fin.cons_zero, spin_zero, spin_one]
    ring
  have h₁ := hsum fun _ ↦ 1
  simp only [one_mul, mul_one] at h₁
  have h₂ : 0 < Real.exp (plusField K (N + 1) h 0) * 2 := by positivity
  have h₃ := part_pos (full K N (plusField K N h))
  refine (avg_le_of_mul (full_mem K (plusField_nonneg K hh)) (mem_spin i.succ) hG ?_).trans_eq ?_
  · rw [h₁]
    exact mul_pos h₂ h₃
  · rw [h₁, hsum fun σ ↦ spin (σ i.succ), mul_div_mul_left _ _ h₂.ne']
    simp only [Fin.cons_succ]
    rfl

/-- If a spin outside the interval is added on the right, the means do not increase. -/
theorem mean_castSucc_le (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) (i : Fin N) :
    mean K (N + 1) (plusField K (N + 1) h) (fun σ ↦ spin (σ i.castSucc)) ≤
      mean K N (plusField K N h) fun σ ↦ spin (σ i) := by
  have hG : (fun σ : Fin (N + 1) → Bit ↦ 1 + spin (σ (Fin.last N))) ∈ Positive (Fin (N + 1)) :=
    mem_add (mem_const zero_le_one) (mem_spin _)
  have hsum (F : (Fin (N + 1) → Bit) → ℝ) : ∑ σ, Real.exp (full K (N + 1)
      (plusField K (N + 1) h) σ) * (F σ * (1 + spin (σ (Fin.last N)))) =
        Real.exp (plusField K (N + 1) h (Fin.last N)) * 2 * ∑ τ : Fin N → Bit,
          Real.exp (full K N (plusField K N h) τ) * F (Fin.snoc (α := fun _ ↦ Bit) τ 0) := by
    rw [sum_last, mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [full_last hK, Real.exp_add, Fin.snoc_last, Fin.snoc_last, spin_zero, spin_one]
    ring
  have h₁ := hsum fun _ ↦ 1
  simp only [one_mul, mul_one] at h₁
  have h₂ : 0 < Real.exp (plusField K (N + 1) h (Fin.last N)) * 2 := by positivity
  have h₃ := part_pos (full K N (plusField K N h))
  refine (avg_le_of_mul (full_mem K (plusField_nonneg K hh)) (mem_spin i.castSucc) hG
    ?_).trans_eq ?_
  · rw [h₁]
    exact mul_pos h₂ h₃
  · rw [h₁, hsum fun σ ↦ spin (σ i.castSucc), mul_div_mul_left _ _ h₂.ne']
    simp only [Fin.snoc_castSucc]
    rfl

end StatMech.IsingChain.VolumeEnergy
