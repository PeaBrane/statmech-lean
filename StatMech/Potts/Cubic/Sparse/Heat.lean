module

public import StatMech.Potts.Cubic.Walk

/-!
# A heat bound for return probabilities without loss

The return probabilities of simple random walk form a logarithmically convex sequence. Averaging
them over a Poisson number of steps gives a product of Bessel series, and convexity compares the
average with its value at the mean. The result is `ret d l ≤ 2 * √(d / (8 * l)) ^ d`, which is
summable in `l` from dimension three on.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic.Sparse

open Walk

/-! ### Logarithmic convexity -/

theorem ret_sq_le (d l : ℕ) : ret d (l + 1) ^ 2 ≤ ret d l * ret d (l + 2) := by
  let N := 2 * (l + 2) + 1
  have : NeZero N := ⟨by omega⟩
  let x : Torus d N := 0
  have h0 : ret d l = ∑ z, kernel l x z ^ 2 := by
    rw [← kernel_self (N := N) (by omega) x, two_mul, kernel_add]
    exact sum_congr rfl fun z _ ↦ by rw [kernel_symm l z x, sq]
  have h2 : ret d (l + 2) = ∑ z, kernel (l + 2) z x ^ 2 := by
    rw [← kernel_self (N := N) (by omega) x, two_mul, kernel_add]
    exact sum_congr rfl fun z _ ↦ by rw [kernel_symm (l + 2) x z, sq]
  have h1 : ret d (l + 1) = ∑ z, kernel l x z * kernel (l + 2) z x := by
    rw [← kernel_self (N := N) (by omega) x, show 2 * (l + 1) = l + (l + 2) by ring, kernel_add]
  rw [h0, h1, h2]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem ret_zero (d : ℕ) : ret d 0 = 1 := by
  have h := kernel_self (d := d) (N := 1) (l := 0) (by norm_num) 0
  rw [← h]
  simp [kernel]

theorem ret_pos (hd : 0 < d) (l : ℕ) : 0 < ret d l := by
  let N := 2 * l + 1
  have : NeZero N := ⟨by omega⟩
  let x : Torus d N := 0
  have h0 : ret d l = ∑ z, kernel l x z ^ 2 := by
    rw [← kernel_self (N := N) (by omega) x, two_mul, kernel_add]
    exact sum_congr rfl fun z _ ↦ by rw [kernel_symm l z x, sq]
  refine (ret_nonneg d l).lt_of_ne fun h ↦ ?_
  rw [h0, eq_comm, sum_eq_zero_iff_of_nonneg fun z _ ↦ sq_nonneg _] at h
  have h1 := kernel_sum hd l x
  rw [sum_eq_zero fun z hz ↦ pow_eq_zero_iff two_ne_zero |>.mp (h z hz)] at h1
  exact zero_ne_one h1

/-- The sequence of return probabilities lies above its tangents on the logarithmic scale. -/
theorem ret_tangent (hd : 0 < d) (l m : ℕ) :
    ret d l * (ret d (l + 1) / ret d l) ^ m ≤ ret d m * (ret d (l + 1) / ret d l) ^ l := by
  set ρ : ℕ → ℝ := fun i ↦ ret d (i + 1) / ret d i with hρ
  have hpos (i : ℕ) : 0 < ρ i := div_pos (ret_pos hd _) (ret_pos hd _)
  have hstep (i : ℕ) : ret d (i + 1) = ret d i * ρ i := by
    rw [hρ]
    field_simp [(ret_pos hd i).ne']
  have hmono : Monotone ρ := monotone_nat_of_le_succ fun i ↦ by
    rw [hρ]
    simp only
    rw [div_le_div_iff₀ (ret_pos hd _) (ret_pos hd _)]
    have := ret_sq_le d i
    nlinarith
  change ret d l * ρ l ^ m ≤ ret d m * ρ l ^ l
  rcases le_total l m with h | h
  · induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      calc ret d l * ρ l ^ (m + 1) = ret d l * ρ l ^ m * ρ l := by ring
        _ ≤ ret d m * ρ l ^ l * ρ m :=
          mul_le_mul ih (hmono hm) (hpos l).le
            (mul_nonneg (ret_nonneg d m) (pow_nonneg (hpos l).le _))
        _ = ret d (m + 1) * ρ l ^ l := by rw [hstep m]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk (j : ℕ) (hj : j ≤ k) : ret d (m + j) ≤ ret d m * ρ (m + k) ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
        calc ret d (m + (j + 1)) = ret d (m + j) * ρ (m + j) := hstep (m + j)
          _ ≤ ret d m * ρ (m + k) ^ j * ρ (m + k) :=
            mul_le_mul (ih (by omega)) (hmono (by omega)) (hpos _).le
              (mul_nonneg (ret_nonneg d m) (pow_nonneg (hpos _).le _))
          _ = _ := by ring
    calc ret d (m + k) * ρ (m + k) ^ m ≤ ret d m * ρ (m + k) ^ k * ρ (m + k) ^ m :=
          mul_le_mul_of_nonneg_right (hk k le_rfl) (pow_nonneg (hpos _).le _)
      _ = _ := by rw [mul_assoc, ← pow_add, add_comm k m]

/-! ### The Poisson average -/

/-- The closed words of every length below `2 * L`, weighted at once. -/
theorem sum_closedWords_le (d L : ℕ) (x : ℝ) :
    ∑ m ∈ range L, (closedWords d (2 * m) : ℝ) * (x / 2) ^ (2 * m) / (2 * m).factorial ≤
      bessel L x ^ d := by
  have hterm (m : ℕ) : (closedWords d (2 * m) : ℝ) * (x / 2) ^ (2 * m) / (2 * m).factorial ≤
      ∑ p ∈ piAntidiag (univ : Finset (Fin d)) m,
        ∏ k, ((x / 2) ^ (2 * p k) * (((p k).factorial : ℝ) ^ 2)⁻¹) := by
    have h0 : (0 : ℝ) ≤ (x / 2) ^ (2 * m) := (even_two_mul m).pow_nonneg _
    have h1 : (closedWords d (2 * m) : ℝ) ≤
        ∑ p ∈ piAntidiag (univ : Finset (Fin d)) m, (Nat.multinomial univ (double p) : ℝ) := by
      exact_mod_cast closedWords_le_sum d m
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right h1 h0).trans (le_of_eq ?_)
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [multinomial_double, prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum,
      (mem_piAntidiag.mp hp).1]
    ring
  have h2 : bessel L x ^ d = ∑ p ∈ Fintype.piFinset fun _ : Fin d ↦ range L,
      ∏ k, ((x / 2) ^ (2 * p k) * (((p k).factorial : ℝ) ^ 2)⁻¹) := by
    rw [sum_prod_piFinset (range L) fun _ i ↦ (x / 2) ^ (2 * i) * ((i.factorial : ℝ) ^ 2)⁻¹]
    simp [bessel]
  refine (sum_le_sum fun m _ ↦ hterm m).trans ?_
  rw [h2, ← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦ ?_
    · obtain ⟨m, hm, hp⟩ := mem_biUnion.mp hp
      have hs := (mem_piAntidiag.mp hp).1
      refine Fintype.mem_piFinset.mpr fun k ↦ mem_range.mpr ?_
      have h : p k ≤ univ.sum p := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k)
      have := mem_range.mp hm
      omega
    · exact prod_nonneg fun k _ ↦
        mul_nonneg ((even_two_mul (p k)).pow_nonneg _) (by positivity)
  · intro m _ m' _ hm
    refine disjoint_left.mpr fun p hp hp' ↦ hm ?_
    exact (mem_piAntidiag.mp hp).1.symm.trans (mem_piAntidiag.mp hp').1

theorem poisson_le (hd : 0 < d) (L : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ m ∈ range L, ret d m * (t ^ (2 * m) / (2 * m).factorial) ≤
      Real.exp t * √(d / (4 * t)) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := (sum_closedWords_le d L (t / d)).trans
    (pow_le_pow_left₀ (bessel_nonneg _ _) (bessel_le L (div_pos ht hd')) d)
  refine le_trans (le_of_eq (sum_congr rfl fun m _ ↦ ?_)) (h.trans (le_of_eq ?_))
  · have e : t / d / 2 = t / (2 * d) := by field_simp
    rw [ret, e, div_pow]
    ring
  · rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    · field_simp
    · congr 1
      field_simp

/-- **Heat bound.** The return probability after `2 * l` steps is at most twice the Gaussian
value. -/
theorem ret_le_gauss (hd : 0 < d) {l : ℕ} (hl : 0 < l) :
    ret d l ≤ 2 * √(d / (8 * l)) ^ d := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  set ρ := ret d (l + 1) / ret d l with hρ
  have hρ0 : 0 < ρ := div_pos (ret_pos hd _) (ret_pos hd _)
  set σ := √ρ with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hρ0
  have hσ2 : σ ^ 2 = ρ := Real.sq_sqrt hρ0.le
  set t : ℝ := 2 * l with ht
  have ht0 : 0 < t := by positivity
  set Z : ℝ := √(d / (8 * l)) ^ d with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hpart (L : ℕ) : ret d l * ∑ m ∈ range L, (t * σ) ^ (2 * m) / (2 * m).factorial ≤
      ρ ^ l * (Real.exp t * Z) := by
    have h := poisson_le hd L ht0
    rw [show 4 * t = 8 * (l : ℝ) by rw [ht]; ring] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg hρ0.le l))
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun m _ ↦ ?_
    have h1 := ret_tangent hd l m
    have h2 : 0 ≤ t ^ (2 * m) / (2 * m).factorial := by positivity
    calc ret d l * ((t * σ) ^ (2 * m) / (2 * m).factorial)
        = ret d l * ρ ^ m * (t ^ (2 * m) / (2 * m).factorial) := by
          rw [mul_pow, pow_mul σ, hσ2]; ring
      _ ≤ ret d m * ρ ^ l * (t ^ (2 * m) / (2 * m).factorial) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
  have hlim : ret d l * Real.cosh (t * σ) ≤ ρ ^ l * (Real.exp t * Z) :=
    le_of_tendsto ((Real.hasSum_cosh (t * σ)).tendsto_sum_nat.const_mul (ret d l))
      (Eventually.of_forall hpart)
  have hcosh : Real.exp (t * σ) / 2 ≤ Real.cosh (t * σ) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(t * σ))]
  have hσl : ρ ^ l * Real.exp t ≤ Real.exp (t * σ) := by
    have h1 : σ ≤ Real.exp (σ - 1) := by linarith [Real.add_one_le_exp (σ - 1)]
    calc ρ ^ l * Real.exp t = σ ^ (2 * l) * Real.exp t := by rw [pow_mul, hσ2]
      _ ≤ Real.exp (σ - 1) ^ (2 * l) * Real.exp t := by gcongr
      _ = Real.exp (t * σ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ht]
        congr 1
        push_cast
        ring
  have hE := Real.exp_pos (t * σ)
  have h1 : ret d l * (Real.exp (t * σ) / 2) ≤ Real.exp (t * σ) * Z :=
    (mul_le_mul_of_nonneg_left hcosh (ret_nonneg d l)).trans (hlim.trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hσl hZ0)))
  have h2 : Real.exp (t * σ) * (ret d l) ≤ Real.exp (t * σ) * (2 * Z) := by linarith
  exact le_of_mul_le_mul_left h2 hE

end StatMech.Cubic.Sparse
