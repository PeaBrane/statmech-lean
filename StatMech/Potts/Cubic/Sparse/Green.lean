module

public import StatMech.Potts.Cubic.Sparse.Heat
public import StatMech.Potts.Cubic.Critical.Steps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Finite-time Green functions on the periodic cube

The kernels of up to `K` steps are summed on a periodic cube of side more than `2 * K`. The parity
rule halves the number of terms, the heat bound controls late times and a tilt of the walk along
the displacement controls early times. All bounds are uniform in `K`.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic.Sparse

open Walk

variable {d N : ℕ} [NeZero N]

/-- The number of visits to `y` in the first `K` steps from `x`, in the mean. -/
def visits (K : ℕ) (x y : Torus d N) : ℝ := ∑ j ∈ range (K + 1), kernel j x y

omit [NeZero N] in
theorem sum_le_of_cover {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {A B C : Finset ℕ} (h : A ⊆ B ∪ C) :
    ∑ j ∈ A, f j ≤ ∑ j ∈ B, f j + ∑ j ∈ C, f j := by
  rw [← sum_union_inter]
  exact (sum_le_sum_of_subset_of_nonneg h fun j _ _ ↦ hf j).trans
    (le_add_of_nonneg_right (sum_nonneg fun j _ ↦ hf j))

/-! ### Summing over times of one parity -/

/-- Only times of one parity contribute, so each return probability is used once. -/
theorem sum_kernel_le (hN : 2 ∣ N) {a K : ℕ} (hK : 2 * K < N) (x y : Torus d N) :
    ∑ j ∈ Ico (2 * a) (K + 1), kernel j x y ≤ ∑ l ∈ Ico a (K + 1), ret d l := by
  let T := (Ico (2 * a) (K + 1)).filter fun j : ℕ ↦
    Critical.parity hN x = Critical.parity hN y + j
  have h1 : ∑ j ∈ Ico (2 * a) (K + 1), kernel j x y = ∑ j ∈ T, kernel j x y :=
    (sum_filter_of_ne fun j _ h ↦ by_contra fun hp ↦
      h (Critical.avg_iterate_parity hN y j x hp)).symm
  have hinj : Set.InjOn (fun j : ℕ ↦ j / 2) T := by
    intro i hi j hj h
    have hi := (mem_filter.mp hi).2
    have hj := (mem_filter.mp hj).2
    have h2 : (i : ZMod 2) = j := add_left_cancel (hi.symm.trans hj)
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    simp only at h
    omega
  rw [h1]
  calc ∑ j ∈ T, kernel j x y ≤ ∑ j ∈ T, ret d (j / 2) := sum_le_sum fun j hj ↦
        kernel_le (by have := mem_Ico.mp (mem_filter.mp hj).1; omega) x y
    _ = ∑ l ∈ T.image fun j ↦ j / 2, ret d l := (sum_image hinj).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l _ _ ↦ ret_nonneg d l
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hl
      have := mem_Ico.mp (mem_filter.mp hj).1
      rw [mem_Ico]
      omega

/-! ### The first step -/

theorem move_injective : Function.Injective (move : Fin d × Bool → Site d) := by
  rintro ⟨i, b⟩ ⟨k, c⟩ h
  have hi := congrFun h i
  by_cases hk : i = k
  · subst hk
    refine Prod.ext rfl ?_
    cases b <;> cases c <;> simp [move, dir] at hi ⊢
  · cases b <;> cases c <;> simp [move, dir, hk] at hi

theorem kernel_one_le (hN : 3 ≤ N) (x y : Torus d N) : kernel 1 x y ≤ 1 / (2 * d) := by
  rw [kernel_eq, pow_one, one_div]
  refine mul_le_of_le_one_right (by positivity) ?_
  have : #{w : Fin 1 → Fin d × Bool | x + ∑ i, step N (w i) = y} ≤ 1 := by
    refine card_le_one.mpr fun v hv w hw ↦ ?_
    have hv := (mem_filter.mp hv).2
    have hw := (mem_filter.mp hw).2
    have h := add_left_cancel (hv.trans hw.symm)
    simp only [univ_unique, sum_singleton] at h
    have h2 := (sum_step_eq_zero (N := N) (j := 2) (by omega) ![v 0, back (w 0)]).mp (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, step_back]
      rw [← sub_eq_add_neg, sub_eq_zero]
      exact h)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, move_back] at h2
    rw [← sub_eq_add_neg, sub_eq_zero] at h2
    funext i
    rw [Subsingleton.elim i 0]
    exact move_injective h2
  exact_mod_cast this

/-- Visits to the starting site. -/
theorem visits_self_le (hN : 2 ∣ N) (K : ℕ) (hK : 2 * K < N) (x : Torus d N) :
    visits K x x ≤ 1 + ∑ l ∈ Ico 1 (K + 1), ret d l := by
  have h := sum_kernel_le hN (a := 0) hK x x
  rw [mul_zero, ← range_eq_Ico, sum_range_succ' (ret d), ret_zero] at h
  refine h.trans (le_of_eq ?_)
  rw [add_comm, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]

/-- Visits to any other site: one step, then the parity bound. -/
theorem visits_ne_le (hN : 2 ∣ N) (hN3 : 3 ≤ N) (K : ℕ) (hK : 2 * K < N) {x y : Torus d N}
    (hxy : x ≠ y) : visits K x y ≤ 1 / (2 * d) + ∑ l ∈ Ico 1 (K + 1), ret d l := by
  have hsub : range (K + 1) ⊆ {0, 1} ∪ Ico (2 * 1) (K + 1) := by
    intro j
    simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]
    omega
  have h0 : kernel 0 x y = 0 := by simp [kernel, hxy]
  refine (sum_le_of_cover (fun j ↦ kernel_nonneg j x y) hsub).trans ?_
  refine add_le_add ?_ (sum_kernel_le hN hK x y)
  rw [sum_pair (by norm_num), h0, zero_add]
  exact kernel_one_le hN3 x y

/-! ### Few steps to a distant site -/

/-- Displacement in the orthant of a sign pattern. -/
private def lean (θ : Fin d → ℤ) (x : Site d) : ℤ := ∑ i, θ i * x i

private theorem lean_sum {j : ℕ} (θ : Fin d → ℤ) (f : Fin j → Site d) :
    lean θ (∑ i, f i) = ∑ i, lean θ (f i) := by
  simp only [lean, Finset.sum_apply, mul_sum]
  exact sum_comm

private theorem lean_move (θ : Fin d → ℤ) (i : Fin d) :
    lean θ (move (i, true)) = θ i ∧ lean θ (move (i, false)) = -θ i := by
  constructor <;> simp [lean, move, dir, Pi.single_apply]

private theorem sum_tilt (θ : Fin d → ℤ) (hθ : ∀ i, θ i = 1 ∨ θ i = -1) (a : ℝ) :
    ∑ s : Fin d × Bool, Real.exp (a * lean θ (move s)) = 2 * d * Real.cosh a := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin d) : ∑ b : Bool, Real.exp (a * lean θ (move (i, b))) = 2 * Real.cosh a := by
    rw [Fintype.sum_bool, (lean_move θ i).1, (lean_move θ i).2, Real.cosh_eq]
    rcases hθ i with h | h <;> rw [h] <;> push_cast <;> ring_nf
  rw [sum_congr rfl fun i _ ↦ h i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Gaussian decay in the distance**, by an exponential tilt towards the endpoint. -/
theorem kernel_le_exp (hd : 0 < d) {j : ℕ} (hj0 : 0 < j) (hj : 2 * j < N) (x y : Torus d N) :
    kernel j x y ≤ Real.exp (-(torusDist x y : ℝ) ^ 2 / (2 * j)) := by
  set r : ℝ := (torusDist x y : ℝ) with hr
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  set a : ℝ := r / j with ha
  let v : Site d := fun i ↦ (x i - y i).valMinAbs
  let θ : Fin d → ℤ := fun i ↦ if 0 ≤ v i then -1 else 1
  have hθ (i : Fin d) : θ i = 1 ∨ θ i = -1 := by simp only [θ]; split_ifs <;> simp
  have hend (w : Fin j → Fin d × Bool) (hw : x + ∑ i, step N (w i) = y) :
      (lean θ (∑ i, move (w i)) : ℝ) = r := by
    have hz (k : Fin d) : (∑ i, move (w i)) k = -v k := by
      have h1 := (natAbs_le_norm1 _ k).trans (norm1_sum_le w)
      have h2 : x k - y k = ((-(∑ i, move (w i)) k : ℤ) : ZMod N) := by
        rw [Int.cast_neg, ← sum_step, ← hw]; simp
      have h3 : v k = -(∑ i, move (w i)) k := by
        refine (ZMod.valMinAbs_spec _ _).mpr ⟨h2, ?_⟩
        rw [Set.mem_Ioc]
        omega
      omega
    rw [hr, torusDist]
    have h4 : lean θ (∑ i, move (w i)) = ∑ i, ((v i).natAbs : ℤ) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [hz]
      simp only [θ]
      split_ifs <;> omega
    rw [h4, Int.cast_sum, Nat.cast_sum]
    exact sum_congr rfl fun k _ ↦ Int.cast_natCast _
  have hcount : (#{w : Fin j → Fin d × Bool | x + ∑ i, step N (w i) = y} : ℝ) ≤
      Real.exp (-(a * r)) * (2 * d * Real.cosh a) ^ j := by
    rw [← sum_tilt θ hθ a, Fintype.sum_pow, mul_sum, card_filter]
    push_cast
    refine sum_le_sum fun w _ ↦ ?_
    rw [← Real.exp_sum, ← mul_sum, ← Real.exp_add]
    split_ifs with hw
    · refine le_of_eq ?_
      have h := hend w hw
      rw [lean_sum] at h
      push_cast at h
      rw [h]
      simp
    · exact (Real.exp_pos _).le
  have hM : (0 : ℝ) < (2 * d) ^ j := by positivity
  rw [kernel_eq, inv_mul_le_iff₀ hM]
  refine hcount.trans ?_
  rw [mul_pow, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hM.le
  calc Real.exp (-(a * r)) * Real.cosh a ^ j
      ≤ Real.exp (-(a * r)) * Real.exp (a ^ 2 / 2) ^ j := by
        gcongr
        exact Real.cosh_le_exp_half_sq a
    _ = Real.exp (-r ^ 2 / (2 * j)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ha]
      congr 1
      field_simp
      ring

/-- Visits to a site at distance at least `r`, split at time `2 * L`. -/
theorem visits_far_le (hd : 0 < d) (hN : 2 ∣ N) {K L r : ℕ} (hK : 2 * K < N) (hL : 0 < L)
    (hr : 0 < r) {x y : Torus d N} (hxy : r ≤ torusDist x y) :
    visits K x y ≤ 2 * L * Real.exp (-(r : ℝ) ^ 2 / (4 * L)) +
      ∑ l ∈ Ico L (K + 1), ret d l := by
  have hsub : range (K + 1) ⊆ (range (2 * L)).filter (· ≤ K) ∪ Ico (2 * L) (K + 1) := by
    intro j
    simp only [mem_range, mem_union, mem_filter, mem_Ico]
    omega
  refine (sum_le_of_cover (fun j ↦ kernel_nonneg j x y) hsub).trans ?_
  refine add_le_add ?_ (sum_kernel_le hN hK x y)
  have hterm (j : ℕ) (hj : j ∈ (range (2 * L)).filter (· ≤ K)) :
      kernel j x y ≤ Real.exp (-(r : ℝ) ^ 2 / (4 * L)) := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    have h1 := mem_range.mp h1
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [kernel_eq_zero (by omega)]
      exact (Real.exp_pos _).le
    refine (kernel_le_exp hd h0 (by omega) x y).trans (Real.exp_le_exp.mpr ?_)
    have hj' : (0 : ℝ) < j := by exact_mod_cast h0
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have h3 : (j : ℝ) ≤ 2 * L := by exact_mod_cast h1.le
    have h4 : (r : ℝ) ≤ torusDist x y := by exact_mod_cast hxy
    rw [neg_div, neg_div, neg_le_neg_iff]
    calc (r : ℝ) ^ 2 / (4 * L) ≤ (r : ℝ) ^ 2 / (2 * j) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ _ := by gcongr
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have := card_filter_le (range (2 * L)) (· ≤ K)
  rw [card_range] at this
  exact_mod_cast this

/-- Visits to a site at distance at least `2 * a`, by return probabilities alone. -/
theorem visits_far_le_ret (hN : 2 ∣ N) {K a : ℕ} (hK : 2 * K < N) {x y : Torus d N}
    (hxy : 2 * a ≤ torusDist x y) : visits K x y ≤ ∑ l ∈ Ico a (K + 1), ret d l := by
  refine le_trans (le_of_eq ?_) (sum_kernel_le hN hK x y)
  refine (sum_subset (fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2) fun j hj hj' ↦ ?_).symm
  have := mem_range.mp hj
  rw [mem_Ico] at hj'
  exact kernel_eq_zero (by omega)

end StatMech.Cubic.Sparse
