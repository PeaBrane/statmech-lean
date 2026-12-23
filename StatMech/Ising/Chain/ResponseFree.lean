module

public import StatMech.Ising.Chain.VolumeEnergy
public import StatMech.Ising.Chain.ResponseApprox
public import StatMech.Ising.LeeYang.Magnetization
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The mean spin of a free interval

By the Lee–Yang theorem the mean spin per site of a free interval is a sum over the zeros of the
partition sum. If the hyperbolic tangent of the field is multiplied by `u`, then the term of each
zero changes by a factor that depends only on `u` and on a number in `[0, 1]`. So approximations by
these factors carry over to the mean spin, uniformly in the couplings and in the interval.
-/

@[expose] public section
noncomputable section
open NNReal Finset
open StatMech.RandomCurrent (Bit spin)
open StatMech.IsingChain.VolumeGriffiths StatMech.IsingChain.VolumeEnergy
open StatMech.IsingChain.ResponseApprox (factor)
namespace StatMech.IsingChain.ResponseFree

variable {K : ℕ → ℝ≥0} {N : ℕ}

/-- The mean spin per site on `{0, …, N - 1}` with free boundary conditions in the field `h`. -/
def freeMean (K : ℕ → ℝ≥0) (N : ℕ) (h : ℝ) : ℝ :=
  mean K N (fun _ ↦ h) (fun σ ↦ ∑ i, spin (σ i)) / N

theorem freeMean_le_one (K : ℕ → ℝ≥0) (N : ℕ) (h : ℝ) : freeMean K N h ≤ 1 := by
  refine div_le_one_of_le₀ ?_ N.cast_nonneg
  rw [mean_eq, avg_sum]
  exact (sum_le_sum fun i _ ↦ avg_spin_le_one _ i).trans (by simp)

/-- The change of `log Z / N` between two fields is at least the change of the field times the mean
spin per site in the first field. -/
theorem sub_mul_freeMean_le (K : ℕ → ℝ≥0) (N : ℕ) (x y : ℝ) : (y - x) * freeMean K N x ≤
    Real.log (partition K N fun _ ↦ y) / N - Real.log (partition K N fun _ ↦ x) / N := by
  have h := avg_le_log (full K N fun _ ↦ x) fun σ ↦ (y - x) * ∑ i, spin (σ i)
  have h₁ : (fun σ ↦ full K N (fun _ ↦ x) σ + (y - x) * ∑ i, spin (σ i)) =
      full K N fun _ ↦ y := by
    funext σ
    simp only [full, ← mul_sum]
    ring
  rw [avg_const_mul, h₁] at h
  rw [freeMean, ← mul_div_assoc, ← _root_.sub_div]
  exact div_le_div_of_nonneg_right h N.cast_nonneg

/-- The term of a zero at the position `s` if the hyperbolic tangent of the field is `T`. -/
def term (s T : ℝ) : ℝ := T / (s + T ^ 2 * (1 - s))

theorem exists_freeMean_eq (K : ℕ → ℝ≥0) (N : ℕ) : ∃ s : Fin N → ℝ, (∀ v, s v ∈ Set.Ioc 0 1) ∧
    ∀ h, freeMean K N h = (∑ v, term (s v) (Real.tanh h)) / N := by
  obtain ⟨s, hs, h⟩ := LeeYang.exists_totalSpin_eq (line N) (coupling_nonneg K N)
  refine ⟨s, hs, fun x ↦ ?_⟩
  have h₁ (σ : Fin N → Bit) :
      RandomCurrent.spinWeight (line N) (coupling K N) σ * Real.exp (x * ∑ i, spin (σ i)) =
        weight K N (fun _ ↦ x) σ := by
    rw [RandomCurrent.spinWeight, ← Real.exp_add, weight, pairEnergy_eq_ite, mul_sum,
      Fintype.sum_prod_type]
    simp only [line, coupling, ite_mul, zero_mul]
  have h₂ := h x
  simp only [LeeYang.totalSpin, h₁] at h₂
  exact congrArg (· / (N : ℝ)) h₂

theorem denom_pos {s T : ℝ} (hs : s ∈ Set.Ioc 0 1) : 0 < s + T ^ 2 * (1 - s) :=
  add_pos_of_pos_of_nonneg hs.1 (mul_nonneg (sq_nonneg T) (sub_nonneg.2 hs.2))

theorem term_nonneg {s T : ℝ} (hs : s ∈ Set.Ioc 0 1) (hT : 0 ≤ T) : 0 ≤ term s T :=
  div_nonneg hT (denom_pos hs).le

/-- The number on which the change of a term under rescaling depends. -/
def position (s T : ℝ) : ℝ := T ^ 2 * (1 - s) / (s + T ^ 2 * (1 - s))

theorem position_mem {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (T : ℝ) : position s T ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (mul_nonneg (sq_nonneg T) (sub_nonneg.2 hs.2)) (denom_pos hs).le,
    div_le_one_of_le₀ (by linarith [hs.1]) (denom_pos hs).le⟩

theorem term_mul {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (u T : ℝ) :
    term s (u * T) = term s T * factor u (position s T) := by
  have h₁ := (denom_pos (T := T) hs).ne'
  have h₂ := (denom_pos (T := u * T) hs).ne'
  have h₃ : 1 + (u ^ 2 - 1) * position s T =
      (s + (u * T) ^ 2 * (1 - s)) / (s + T ^ 2 * (1 - s)) := by
    rw [position, eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  rw [factor, h₃, term, term, div_div_eq_mul_div, div_mul_div_comm, div_eq_div_iff h₂
    (mul_ne_zero h₁ h₂)]
  ring

/-- An approximation by the factors carries over to the mean spin of every free interval. -/
theorem abs_freeMean_sub_le (K : ℕ → ℝ≥0) (N : ℕ) {t ε T : ℝ} {s : Finset ℝ} {u c : ℝ → ℝ}
    (h : ∀ w ∈ Set.Icc (0 : ℝ) 1, |factor t w - ∑ x ∈ s, c x * factor (u x) w| ≤ ε)
    (ht : 0 < t) (ht' : t < 1) (hT : 0 < T) (hT' : T < 1) (hu : ∀ x ∈ s, 1 ≤ u x)
    (huT : ∀ x ∈ s, u x * T < 1) :
    |freeMean K N (Real.artanh (t * T)) - ∑ x ∈ s, c x * freeMean K N (Real.artanh (u x * T))| ≤
      ε := by
  obtain ⟨z, hz, hf⟩ := exists_freeMean_eq K N
  have h₁ : Real.tanh (Real.artanh (t * T)) = t * T :=
    Real.tanh_artanh ⟨by linarith [mul_pos ht hT], by nlinarith⟩
  have h₂ (x : ℝ) (hx : x ∈ s) : Real.tanh (Real.artanh (u x * T)) = u x * T :=
    Real.tanh_artanh ⟨by nlinarith [hu x hx], huT x hx⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 0 ⟨le_rfl, zero_le_one⟩)
  have h₃ : freeMean K N (Real.artanh (t * T)) -
      ∑ x ∈ s, c x * freeMean K N (Real.artanh (u x * T)) =
        (∑ v, term (z v) T * (factor t (position (z v) T) -
          ∑ x ∈ s, c x * factor (u x) (position (z v) T))) / N := by
    have h₄ : ∑ x ∈ s, c x * freeMean K N (Real.artanh (u x * T)) =
        ∑ x ∈ s, c x * ((∑ v, term (z v) (u x * T)) / N) :=
      sum_congr rfl fun x hx ↦ by rw [hf, h₂ x hx]
    rw [h₄, hf, h₁]
    simp only [term_mul (hz _), mul_sub, sum_sub_distrib, _root_.sub_div, mul_sum, sum_div]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun v _ ↦ sum_congr rfl fun x _ ↦ by ring
  have h₄ := freeMean_le_one K N (Real.artanh T)
  rw [hf, Real.tanh_artanh ⟨by linarith, hT'⟩] at h₄
  rw [h₃, abs_div, Nat.abs_cast]
  calc |∑ v, term (z v) T * (factor t (position (z v) T) -
        ∑ x ∈ s, c x * factor (u x) (position (z v) T))| / N
      ≤ (∑ v, term (z v) T * ε) / N := by
        refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun v _ ↦ ?_)) N.cast_nonneg
        rw [abs_mul, abs_of_nonneg (term_nonneg (hz v) hT.le)]
        exact mul_le_mul_of_nonneg_left (h _ (position_mem (hz v) T)) (term_nonneg (hz v) hT.le)
    _ = (∑ v, term (z v) T) / N * ε := by rw [← sum_mul, div_mul_eq_mul_div]
    _ ≤ ε := mul_le_of_le_one_left hε h₄

theorem tanh_mem (x : ℝ) : Real.tanh x ∈ Set.Ioo (-1) 1 :=
  ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rwa [← Real.artanh_lt_artanh_iff (by norm_num) (tanh_mem x), Real.artanh_zero, Real.artanh_tanh]

theorem tanh_le_tanh {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rwa [← Real.artanh_le_artanh_iff (tanh_mem x) (tanh_mem y), Real.artanh_tanh, Real.artanh_tanh]

theorem continuous_tanh : Continuous Real.tanh := by
  simp only [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

theorem continuousAt_artanh_zero : ContinuousAt Real.artanh 0 := by
  unfold Real.artanh
  refine ContinuousAt.log (ContinuousAt.sqrt (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)) ?_
  · norm_num
  · norm_num

/-- The mean spin divided by the hyperbolic tangent of the field is nonincreasing. -/
theorem freeMean_mul_tanh_le (K : ℕ → ℝ≥0) (N : ℕ) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    freeMean K N y * Real.tanh x ≤ Real.tanh y * freeMean K N x := by
  obtain ⟨z, hz, hf⟩ := exists_freeMean_eq K N
  have h₁ := tanh_pos hx
  have h₂ := tanh_le_tanh h
  rw [hf, hf, div_mul_eq_mul_div, ← mul_div_assoc, sum_mul, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun v _ ↦ ?_) N.cast_nonneg
  rw [term, term, div_mul_eq_mul_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_left (mul_pos (h₁.trans_le h₂) h₁).le (denom_pos (hz v)) ?_
  have h₃ := pow_le_pow_left₀ h₁.le h₂ 2
  linarith [mul_le_mul_of_nonneg_right h₃ (sub_nonneg.2 (hz v).2)]

/-- A bound for the change of the field if its hyperbolic tangent is multiplied by `t ≤ 1 / 2`. -/
theorem artanh_mul_tanh_le {t a : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (ha : 0 ≤ a) :
    Real.artanh (t * Real.tanh a) ≤ 4 * t * a := by
  obtain ⟨h₁, h₂⟩ := tanh_mem a
  have h₀ : 0 ≤ Real.tanh a := by simpa using tanh_le_tanh ha
  have h₃ : Real.tanh a ≤ 2 * a := by
    have h := Real.artanh_tanh a
    rw [Real.artanh_eq_half_log ⟨h₁.le, h₂.le⟩] at h
    have h₄ := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith) :
      0 < (1 + Real.tanh a) / (1 - Real.tanh a))
    have h₅ : Real.tanh a ≤ 1 - ((1 + Real.tanh a) / (1 - Real.tanh a))⁻¹ := by
      rw [inv_div, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  set x := t * Real.tanh a with hx
  have hx₀ : 0 ≤ x := mul_nonneg ht h₀
  have hx₁ : x ≤ 1 / 2 := by nlinarith
  have h₄ : x ≤ t * (2 * a) := mul_le_mul_of_nonneg_left h₃ ht
  rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
  have h₅ := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) :
    0 < (1 + x) / (1 - x))
  have h₆ : (1 + x) / (1 - x) ≤ 1 + 4 * x := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end StatMech.IsingChain.ResponseFree
