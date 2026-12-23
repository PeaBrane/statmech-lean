module

public import StatMech.RandomCurrent.Spin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Griffiths' inequalities for polynomials in the spins

A function of finitely many spins is called positive if it is a polynomial in the spins with
nonnegative coefficients. For a weight `exp H` with `H` positive, the means of positive functions
are nonnegative and positively correlated. The proof of the second fact doubles the spins. Fields
are allowed, since a single spin is a positive function.
-/

@[expose] public section
noncomputable section
open NNReal Finset
open StatMech.RandomCurrent (Bit spin spin_add spin_mul_self spin_zero)
namespace StatMech.IsingChain.VolumeGriffiths

variable {V : Type*}

/-- The polynomials in the spins with nonnegative coefficients. -/
def Positive (V : Type*) : Subalgebra ℝ≥0 ((V → Bit) → ℝ) :=
  Algebra.adjoin ℝ≥0 (Set.range fun (v : V) (σ : V → Bit) ↦ spin (σ v))

theorem mem_spin (v : V) : (fun σ : V → Bit ↦ spin (σ v)) ∈ Positive V :=
  Algebra.subset_adjoin ⟨v, rfl⟩

theorem mem_const {c : ℝ} (hc : 0 ≤ c) : (fun _ : V → Bit ↦ c) ∈ Positive V :=
  (Positive V).algebraMap_mem ⟨c, hc⟩

theorem mem_add {F G : (V → Bit) → ℝ} (hF : F ∈ Positive V) (hG : G ∈ Positive V) :
    (fun σ ↦ F σ + G σ) ∈ Positive V := (Positive V).add_mem hF hG

theorem mem_mul {F G : (V → Bit) → ℝ} (hF : F ∈ Positive V) (hG : G ∈ Positive V) :
    (fun σ ↦ F σ * G σ) ∈ Positive V := (Positive V).mul_mem hF hG

theorem mem_const_mul {c : ℝ} (hc : 0 ≤ c) {F : (V → Bit) → ℝ} (hF : F ∈ Positive V) :
    (fun σ ↦ c * F σ) ∈ Positive V := mem_mul (mem_const hc) hF

theorem mem_sum {ι : Type*} (s : Finset ι) {F : ι → (V → Bit) → ℝ}
    (hF : ∀ i ∈ s, F i ∈ Positive V) : (fun σ ↦ ∑ i ∈ s, F i σ) ∈ Positive V := by
  have h := (Positive V).sum_mem hF
  rwa [show ∑ i ∈ s, F i = fun σ ↦ ∑ i ∈ s, F i σ from funext fun σ ↦ Finset.sum_apply _ _ _] at h

/-- A product of spins. -/
def IsCharacter (m : (V → Bit) → ℝ) : Prop :=
  (∀ σ τ, m (σ + τ) = m σ * m τ) ∧ ∀ σ, m σ = 1 ∨ m σ = -1

theorem positive_induction {p : ((V → Bit) → ℝ) → Prop} (zero : p fun _ ↦ 0)
    (add : ∀ F G, p F → p G → p fun σ ↦ F σ + G σ)
    (char : ∀ (c : ℝ) m, 0 ≤ c → IsCharacter m → m ∈ Positive V → p fun σ ↦ c * m σ)
    {F : (V → Bit) → ℝ} (hF : F ∈ Positive V) : p F := by
  have h : F ∈ Subalgebra.toSubmodule (Positive V) := hF
  rw [Positive, Algebra.adjoin_eq_span] at h
  refine Submodule.closure_induction (p := fun F _ ↦ p F) zero (fun F G _ _ ↦ add F G) ?_ h
  intro c m hm
  refine char c m c.2 ?_ ?_
  · induction hm using Submonoid.closure_induction with
    | mem m h =>
      obtain ⟨v, rfl⟩ := h
      exact ⟨fun σ τ ↦ spin_add _ _, fun σ ↦ mul_self_eq_one_iff.mp (spin_mul_self _)⟩
    | one => exact ⟨fun _ _ ↦ (one_mul 1).symm, fun _ ↦ .inl rfl⟩
    | mul a b _ _ ha hb =>
      refine ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
      · simp only [Pi.mul_apply, ha.1, hb.1]
        ring
      · rcases ha.2 σ with h | h <;> rcases hb.2 σ with h' | h' <;> simp [h, h']
  · have h : m ∈ Submodule.span ℝ≥0
        (Submonoid.closure (Set.range fun (v : V) (σ : V → Bit) ↦ spin (σ v)) :
          Set ((V → Bit) → ℝ)) := Submodule.subset_span hm
    rwa [← Algebra.adjoin_eq_span] at h

theorem mem_exp {F : (V → Bit) → ℝ} (hF : F ∈ Positive V) :
    (fun σ ↦ Real.exp (F σ)) ∈ Positive V := by
  refine positive_induction (p := fun F ↦ (fun σ ↦ Real.exp (F σ)) ∈ Positive V) ?_ ?_ ?_ hF
  · simpa using mem_const (V := V) zero_le_one
  · intro F G hF hG
    simpa only [Real.exp_add] using mem_mul hF hG
  · intro c m hc hm hm'
    have h : (fun σ ↦ Real.exp (c * m σ)) = fun σ ↦ Real.cosh c + Real.sinh c * m σ := by
      funext σ
      rcases hm.2 σ with h | h <;> rw [h]
      · rw [mul_one, mul_one, Real.cosh_add_sinh]
      · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]
    rw [h]
    exact mem_add (mem_const (Real.cosh_pos c).le)
      (mem_const_mul (Real.sinh_nonneg_iff.mpr hc) hm')

/-- The sum of a positive function and its translate, and their difference, are positive. -/
theorem mem_translate {F : (V → Bit) → ℝ} (hF : F ∈ Positive V) (τ : V → Bit) :
    (fun σ ↦ F σ + F (σ + τ)) ∈ Positive V ∧ (fun σ ↦ F σ - F (σ + τ)) ∈ Positive V := by
  refine positive_induction (p := fun F ↦ (fun σ ↦ F σ + F (σ + τ)) ∈ Positive V ∧
    (fun σ ↦ F σ - F (σ + τ)) ∈ Positive V) ?_ ?_ ?_ hF
  · simpa using mem_const (V := V) le_rfl
  · intro F G hF hG
    constructor
    · convert mem_add hF.1 hG.1 using 2
      ring
    · convert mem_add hF.2 hG.2 using 2
      ring
  · intro c m hc hm hm'
    simp only [hm.1]
    constructor
    · convert mem_const_mul (mul_nonneg hc (b := 1 + m τ) ?_) hm' using 2
      · ring
      · rcases hm.2 τ with h | h <;> norm_num [h]
    · convert mem_const_mul (mul_nonneg hc (b := 1 - m τ) ?_) hm' using 2
      · ring
      · rcases hm.2 τ with h | h <;> norm_num [h]

variable [Fintype V] [DecidableEq V]

theorem sum_nonneg_of_mem {F : (V → Bit) → ℝ} (hF : F ∈ Positive V) : 0 ≤ ∑ σ, F σ := by
  refine positive_induction (p := fun F ↦ 0 ≤ ∑ σ, F σ) (by simp) ?_ ?_ hF
  · intro F G hF hG
    rw [sum_add_distrib]
    exact add_nonneg hF hG
  · intro c m hc hm _
    rw [← mul_sum]
    refine mul_nonneg hc ?_
    by_cases h : ∃ τ, m τ = -1
    · obtain ⟨τ, hτ⟩ := h
      have h₁ : ∑ σ, m (σ + τ) = ∑ σ, m σ := Equiv.sum_comp (Equiv.addRight τ) m
      simp only [hm.1, hτ, mul_neg_one, sum_neg_distrib] at h₁
      linarith
    · refine Finset.sum_nonneg fun σ _ ↦ ?_
      rcases hm.2 σ with h' | h'
      · rw [h']
        exact zero_le_one
      · exact absurd ⟨σ, h'⟩ h

/-- The partition sum for the energy `H`. -/
def part (H : (V → Bit) → ℝ) : ℝ := ∑ σ, Real.exp (H σ)

/-- The mean of `F` with the weight `exp H`. -/
def avg (H F : (V → Bit) → ℝ) : ℝ := (∑ σ, Real.exp (H σ) * F σ) / part H

theorem part_pos (H : (V → Bit) → ℝ) : 0 < part H :=
  sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty

/-- Griffiths' second inequality for the sums. -/
theorem sum_mul_sum_le {H F G : (V → Bit) → ℝ} (hH : H ∈ Positive V) (hF : F ∈ Positive V)
    (hG : G ∈ Positive V) :
    (∑ σ, Real.exp (H σ) * F σ) * ∑ σ, Real.exp (H σ) * G σ ≤
      part H * ∑ σ, Real.exp (H σ) * (F σ * G σ) := by
  have h : 0 ≤ ∑ τ, ∑ σ, Real.exp (H σ + H (σ + τ)) * (F σ * (G σ - G (σ + τ))) :=
    Finset.sum_nonneg fun τ _ ↦ sum_nonneg_of_mem <|
      mem_mul (mem_exp (mem_translate hH τ).1) (mem_mul hF (mem_translate hG τ).2)
  rw [sum_comm] at h
  have h₁ (σ : V → Bit) : ∑ τ, Real.exp (H σ + H (σ + τ)) * (F σ * (G σ - G (σ + τ))) =
      ∑ τ, Real.exp (H σ + H τ) * (F σ * (G σ - G τ)) :=
    Equiv.sum_comp (Equiv.addLeft σ) fun τ ↦ Real.exp (H σ + H τ) * (F σ * (G σ - G τ))
  simp only [h₁] at h
  have h₂ : ∑ σ, ∑ τ, Real.exp (H σ + H τ) * (F σ * (G σ - G τ)) =
      part H * ∑ σ, Real.exp (H σ) * (F σ * G σ) -
        (∑ σ, Real.exp (H σ) * F σ) * ∑ σ, Real.exp (H σ) * G σ := by
    rw [part, mul_comm (∑ σ, Real.exp (H σ)), sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [Real.exp_add]
    ring
  linarith

theorem avg_nonneg {H F : (V → Bit) → ℝ} (hH : H ∈ Positive V) (hF : F ∈ Positive V) :
    0 ≤ avg H F :=
  div_nonneg (sum_nonneg_of_mem (mem_mul (mem_exp hH) hF)) (part_pos H).le

/-- Positive functions are positively correlated. -/
theorem avg_mul_le {H F G : (V → Bit) → ℝ} (hH : H ∈ Positive V) (hF : F ∈ Positive V)
    (hG : G ∈ Positive V) : avg H F * avg H G ≤ avg H fun σ ↦ F σ * G σ := by
  have h₀ := part_pos H
  rw [avg, avg, avg, div_mul_div_comm, div_le_div_iff₀ (mul_pos h₀ h₀) h₀]
  nlinarith [mul_le_mul_of_nonneg_right (sum_mul_sum_le hH hF hG) h₀.le]

/-- Weighting with a positive function does not lower the mean of a positive function. -/
theorem avg_le_of_mul {H F G : (V → Bit) → ℝ} (hH : H ∈ Positive V) (hF : F ∈ Positive V)
    (hG : G ∈ Positive V) (h : 0 < ∑ σ, Real.exp (H σ) * G σ) :
    avg H F ≤ (∑ σ, Real.exp (H σ) * (F σ * G σ)) / ∑ σ, Real.exp (H σ) * G σ := by
  rw [avg, div_le_div_iff₀ (part_pos H) h, mul_comm (∑ σ, Real.exp (H σ) * (F σ * G σ))]
  exact sum_mul_sum_le hH hF hG

/-- The mean of a positive function does not decrease when a positive function is added to the
energy. -/
theorem avg_mono {H D F : (V → Bit) → ℝ} (hH : H ∈ Positive V) (hD : D ∈ Positive V)
    (hF : F ∈ Positive V) : avg H F ≤ avg (fun σ ↦ H σ + D σ) F := by
  have h : 0 < ∑ σ, Real.exp (H σ) * Real.exp (D σ) :=
    sum_pos (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) univ_nonempty
  refine (avg_le_of_mul hH hF (mem_exp hD) h).trans_eq ?_
  simp only [avg, part, Real.exp_add]
  congr 1
  exact sum_congr rfl fun σ _ ↦ by ring

/-- The logarithm of the partition sum is supermodular along positive energies. -/
theorem part_mul_part_le {H A B : (V → Bit) → ℝ} (hH : H ∈ Positive V) (hA : A ∈ Positive V)
    (hB : B ∈ Positive V) : part (fun σ ↦ H σ + A σ) * part (fun σ ↦ H σ + B σ) ≤
      part H * part fun σ ↦ H σ + (A σ + B σ) := by
  have h := sum_mul_sum_le hH (mem_exp hA) (mem_exp hB)
  simpa only [← Real.exp_add, part] using h

theorem avg_add (H F G : (V → Bit) → ℝ) :
    (avg H fun σ ↦ F σ + G σ) = avg H F + avg H G := by
  simp only [avg, mul_add, sum_add_distrib, add_div]

theorem avg_const_mul (H : (V → Bit) → ℝ) (c : ℝ) (F : (V → Bit) → ℝ) :
    (avg H fun σ ↦ c * F σ) = c * avg H F := by
  simp only [avg, mul_left_comm _ c, ← mul_sum, mul_div_assoc]

theorem avg_sum {ι : Type*} (H : (V → Bit) → ℝ) (s : Finset ι) (F : ι → (V → Bit) → ℝ) :
    (avg H fun σ ↦ ∑ i ∈ s, F i σ) = ∑ i ∈ s, avg H (F i) := by
  simp only [avg, mul_sum, ← sum_div]
  rw [sum_comm]

theorem avg_const (H : (V → Bit) → ℝ) (c : ℝ) : (avg H fun _ ↦ c) = c := by
  rw [avg, ← sum_mul, ← part, mul_div_cancel_left₀ _ (part_pos H).ne']

theorem avg_le_avg (H : (V → Bit) → ℝ) {F G : (V → Bit) → ℝ} (h : ∀ σ, F σ ≤ G σ) :
    avg H F ≤ avg H G :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (h σ) (Real.exp_pos _).le) (part_pos H).le

theorem spin_le_one (u : Bit) : spin u ≤ 1 := by
  unfold spin
  split_ifs <;> norm_num

theorem avg_spin_le_one (H : (V → Bit) → ℝ) (v : V) : (avg H fun σ ↦ spin (σ v)) ≤ 1 :=
  (avg_le_avg H fun σ ↦ spin_le_one (σ v)).trans_eq (avg_const H 1)

/-- The logarithm of the partition sum is convex in the energy. -/
theorem avg_le_log (H D : (V → Bit) → ℝ) :
    avg H D ≤ Real.log (part fun σ ↦ H σ + D σ) - Real.log (part H) := by
  have h₀ := part_pos H
  have h : Real.exp (avg H D) * part H ≤ part fun σ ↦ H σ + D σ := by
    have h₁ (σ : V → Bit) : Real.exp (avg H D) * (Real.exp (H σ) * (1 - avg H D) +
        Real.exp (H σ) * D σ) ≤ Real.exp (H σ + D σ) := by
      have h₂ := Real.add_one_le_exp (D σ - avg H D)
      have h₃ : Real.exp (H σ + D σ) =
          Real.exp (avg H D) * (Real.exp (H σ) * Real.exp (D σ - avg H D)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [h₃, ← mul_add]
      gcongr
      linarith
    refine le_of_eq_of_le ?_ (sum_le_sum fun σ _ ↦ h₁ σ)
    rw [← mul_sum, sum_add_distrib, ← sum_mul]
    congr 1
    have h₄ : ∑ σ, Real.exp (H σ) * D σ = avg H D * part H := by
      rw [avg, div_mul_cancel₀ _ h₀.ne']
    rw [h₄, ← part]
    ring
  rw [← Real.log_div (part_pos _).ne' h₀.ne', Real.le_log_iff_exp_le (div_pos (part_pos _) h₀),
    le_div_iff₀ h₀]
  exact h

theorem log_part_mono {H D : (V → Bit) → ℝ} (h : ∀ σ, H σ ≤ D σ) :
    Real.log (part H) ≤ Real.log (part D) :=
  Real.log_le_log (part_pos H) (sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr (h σ))

end StatMech.IsingChain.VolumeGriffiths
