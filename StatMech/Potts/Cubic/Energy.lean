module

public import StatMech.Potts.Cubic.Energy.Count
public import StatMech.Potts.Cubic.Energy.Spectral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import StatMech.Potts.Cubic.Walk
public import StatMech.Potts.Cubic.Tree

/-!
# Walk energy of a family of leaves

For a test function between zero and the walk average of the indicator of the leaf sites, the
truncated Green energy is at most `1.51` times its square norm plus a small multiple of the number
of leaf sites. Walks of at most 26 steps stay on one leaf, and the walk operator has spectrum in
`[-1, 1]`, so the first 25 terms reduce to the zeroth and the twenty-fourth. The later terms are
small because return probabilities decay faster than the number of nearby leaf sites grows.
-/
@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace StatMech.Cubic

variable {d N : ℕ} [NeZero N]

namespace Energy

/-- The matrix of one walk step. -/
def step (d N : ℕ) [NeZero N] : Matrix (Torus d N) (Torus d N) ℝ := Matrix.of fun x y ↦ kernel 1 x y

theorem step_isHermitian : (step d N).IsHermitian := by
  ext x y
  simp [step, kernel_symm 1 x y]

theorem avg_eq (hd : 0 < d) (f : Torus d N → ℝ) : avg f = step d N *ᵥ f := by
  ext x
  exact avg_iterate hd 1 f x

theorem iterate_eq (hd : 0 < d) (j : ℕ) (f : Torus d N → ℝ) : avg^[j] f = step d N ^ j *ᵥ f := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, avg_eq hd, mulVec_mulVec, pow_succ']

theorem dot_avg (hd : 0 < d) (f g : Torus d N → ℝ) : dot f (avg g) = dot (avg f) g := by
  rw [avg_eq hd, avg_eq hd]
  change f ⬝ᵥ _ = _ ⬝ᵥ g
  rw [dotProduct_mulVec, ← mulVec_transpose]
  congr 2
  exact step_isHermitian (d := d) (N := N)

theorem iterate_mono (hd : 0 < d) (j : ℕ) {f g : Torus d N → ℝ} (h : ∀ x, f x ≤ g x)
    (x : Torus d N) : avg^[j] f x ≤ avg^[j] g x := by
  rw [avg_iterate hd, avg_iterate hd]
  exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (h y) (kernel_nonneg j x y)

theorem iterate_nonneg (hd : 0 < d) (j : ℕ) {f : Torus d N → ℝ} (h : ∀ x, 0 ≤ f x)
    (x : Torus d N) : 0 ≤ avg^[j] f x := by
  rw [avg_iterate hd]
  exact sum_nonneg fun y _ ↦ mul_nonneg (kernel_nonneg j x y) (h y)

/-- Indicator of a finite set of sites. -/
def ind (A : Finset (Torus d N)) (y : Torus d N) : ℝ := if y ∈ A then 1 else 0

/-- A function below the average of `u` has energies below those of `u` two steps later. -/
theorem dot_iterate_le (hd : 0 < d) {f u : Torus d N → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x, f x ≤ avg u x) {i j : ℕ} (hi : j + 2 = i) :
    dot f (avg^[j] f) ≤ dot u (avg^[i] u) := by
  subst hi
  have h : dot u (avg^[j + 2] u) = dot (avg u) (avg^[j] (avg u)) := by
    rw [Function.iterate_succ_apply', dot_avg hd, Function.iterate_succ_apply]
  rw [h]
  exact sum_le_sum fun x _ ↦ mul_le_mul (hs x) (iterate_mono hd j hs x)
    (iterate_nonneg hd j hf x) ((hf x).trans (hs x))

theorem ret_nonneg (d l : ℕ) : 0 ≤ ret d l := by unfold ret; positivity

/-- Only pairs of sites within reach of the walk contribute to the energy of a finite set. -/
theorem dot_indicator_le (hd : 0 < d) (A : Finset (Torus d N)) {i : ℕ} (hi : 2 * i < N) {m : ℝ}
    (hm : ∀ x ∈ A, (#{y ∈ A | torusDist x y ≤ i} : ℝ) ≤ m) :
    dot (ind A) (avg^[i] (ind A)) ≤ #A * (m * ret d (i / 2)) := by
  have hrow (x : Torus d N) (hx : x ∈ A) :
      avg^[i] (ind A) x ≤ m * ret d (i / 2) := by
    rw [avg_iterate hd]
    simp only [ind, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    calc ∑ y ∈ A, kernel i x y = ∑ y ∈ A with torusDist x y ≤ i, kernel i x y := by
          rw [sum_filter]
          refine sum_congr rfl fun y _ ↦ ?_
          split_ifs with h
          · rfl
          · exact kernel_eq_zero (not_le.mp h)
      _ ≤ ∑ y ∈ A with torusDist x y ≤ i, ret d (i / 2) := sum_le_sum fun y _ ↦ kernel_le hi x y
      _ = #{y ∈ A | torusDist x y ≤ i} * ret d (i / 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ m * ret d (i / 2) := mul_le_mul_of_nonneg_right (hm x hx) (ret_nonneg d _)
  simp only [dot, ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  exact (sum_le_sum hrow).trans_eq (by rw [sum_const, nsmul_eq_mul])

theorem leafLength_cast (d : ℕ) : (leafLength d : ℝ) = 5 * (2 * d) ^ 2 := by
  simp [leafLength]

theorem leafLength_pos {d : ℕ} (hd : 0 < d) : 0 < leafLength d := by
  unfold leafLength
  positivity

theorem two_mul_cast_ge {d : ℕ} (hd : 100 ≤ d) : (200 : ℝ) ≤ 2 * d := by
  have : (100 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- A quotient by a power of `2 * d` is largest at `d = 100`. -/
theorem div_pow_le {d : ℕ} (hd : 100 ≤ d) (a m : ℕ) :
    (a : ℝ) / (2 * d : ℝ) ^ m ≤ a / 200 ^ m := by
  have := two_mul_cast_ge hd
  gcongr

theorem length_mul_ret_twelve {d : ℕ} (hd : 100 ≤ d) :
    leafLength d * ret d 12 ≤ 0.12563 ^ 12 := by
  have h2 := two_mul_cast_ge hd
  have hdf : Nat.doubleFactorial (2 * 12 - 1) = 316234143225 := by decide
  calc leafLength d * ret d 12
      ≤ 5 * (2 * d : ℝ) ^ 2 * (316234143225 / (2 * d : ℝ) ^ 12) := by
        rw [leafLength_cast]
        gcongr
        exact_mod_cast hdf ▸ ret_le_pairing d 12
    _ = (1581170716125 : ℕ) / (2 * d : ℝ) ^ 10 := by
        have : (2 * d : ℝ) ≠ 0 := by linarith
        push_cast
        field_simp
        norm_num
    _ ≤ (1581170716125 : ℕ) / 200 ^ 10 := div_pow_le hd _ _
    _ ≤ 0.12563 ^ 12 := by norm_num

theorem length_mul_ret_thirteen {d : ℕ} (hd : 100 ≤ d) :
    leafLength d * ret d 13 ≤ 39529267903125 / 200 ^ 11 ∧
      (leafLength d : ℝ) ^ 2 * ret d 13 ≤ 197646339515625 / 200 ^ 9 := by
  have h2 := two_mul_cast_ge hd
  have h0 : (2 * d : ℝ) ≠ 0 := by linarith
  have hdf : Nat.doubleFactorial (2 * 13 - 1) = 7905853580625 := by decide
  have hr : ret d 13 ≤ 7905853580625 / (2 * d : ℝ) ^ 13 := by
    exact_mod_cast hdf ▸ ret_le_pairing d 13
  constructor
  · calc leafLength d * ret d 13 ≤ 5 * (2 * d : ℝ) ^ 2 * (7905853580625 / (2 * d : ℝ) ^ 13) := by
          rw [leafLength_cast]
          gcongr
      _ = (39529267903125 : ℕ) / (2 * d : ℝ) ^ 11 := by
          push_cast
          field_simp
          norm_num
      _ ≤ (39529267903125 : ℕ) / 200 ^ 11 := div_pow_le hd _ _
      _ = _ := by norm_num
  · calc (leafLength d : ℝ) ^ 2 * ret d 13
        ≤ (5 * (2 * d : ℝ) ^ 2) ^ 2 * (7905853580625 / (2 * d : ℝ) ^ 13) := by
          rw [leafLength_cast]
          gcongr
      _ = (197646339515625 : ℕ) / (2 * d : ℝ) ^ 9 := by
          push_cast
          field_simp
          norm_num
      _ ≤ (197646339515625 : ℕ) / 200 ^ 9 := div_pow_le hd _ _
      _ = _ := by norm_num

/-- Beyond the leaf length, the return probability beats the growth of the number of sites. -/
theorem sq_mul_ret_le {d i : ℕ} (hd : 100 ≤ d) (hi : leafLength d ≤ i) :
    2 * (i : ℝ) ^ 2 / leafLength d * ret d (i / 2) ≤ 1e-8 * ((i : ℝ) ^ 2)⁻¹ := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : 20 * (d : ℝ) ^ 2 ≤ i := by
    have : (leafLength d : ℝ) ≤ i := by exact_mod_cast hi
    rw [leafLength_cast] at this
    linarith
  have hn1 : (1 : ℝ) ≤ leafLength d := by
    rw [leafLength_cast]
    nlinarith
  have hi1 : (200000 : ℝ) ≤ i := by nlinarith
  have hi2 : 200000 ≤ i := by exact_mod_cast hi1
  set l := i / 2 with hl
  have hl1 : (i : ℝ) ≤ 4 * l := by
    have : i ≤ 4 * l := by omega
    exact_mod_cast this
  have hl2 : (2 * l : ℝ) ≤ i := by
    have : 2 * l ≤ i := by omega
    exact_mod_cast this
  have hl0 : 0 < l := by omega
  have hl0' : (0 : ℝ) < l := by exact_mod_cast hl0
  have hbase : (d : ℝ) / (8 * l) ≤ d / (2 * i) := by
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hsmall : (d : ℝ) / (2 * i) ≤ 1 / (40 * d) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hone : 1 / (40 * d : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hroot : √(2 * l) ≤ i := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hpow : ((d : ℝ) / (8 * l)) ^ ((d : ℝ) / 2) ≤ (1 / (80 * i)) ^ 5 := by
    calc ((d : ℝ) / (8 * l)) ^ ((d : ℝ) / 2) ≤ ((d : ℝ) / (8 * l)) ^ ((10 : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_ge (by positivity)
            (hbase.trans (hsmall.trans hone)) ?_
          push_cast
          linarith
      _ = ((d : ℝ) / (8 * l)) ^ 5 * ((d : ℝ) / (8 * l)) ^ 5 := by
          rw [Real.rpow_natCast]
          ring
      _ ≤ (d / (2 * i)) ^ 5 * (1 / (40 * d)) ^ 5 := by
          have h0 : (0 : ℝ) ≤ d / (8 * l) := by positivity
          exact mul_le_mul (pow_le_pow_left₀ h0 hbase 5)
            (pow_le_pow_left₀ h0 (hbase.trans hsmall) 5) (by positivity) (by positivity)
      _ = (1 / (80 * i)) ^ 5 := by
          rw [← mul_pow]
          congr 1
          field_simp
          norm_num
  calc 2 * (i : ℝ) ^ 2 / leafLength d * ret d l
      ≤ 2 * (i : ℝ) ^ 2 * (3 * i * (1 / (80 * i)) ^ 5) := by
        refine mul_le_mul (div_le_self (by positivity) hn1) ?_ (ret_nonneg d l) (by positivity)
        refine (ret_le_heat (by omega) hl0).trans ?_
        have := Real.exp_one_lt_three.le
        gcongr
    _ = 6 / 80 ^ 5 * ((i : ℝ) ^ 2)⁻¹ := by
        field_simp
        norm_num
    _ ≤ 1e-8 * ((i : ℝ) ^ 2)⁻¹ := by
        gcongr
        norm_num

/-- One late term: the bound `n * ret d 13` holds below the leaf length `n`. -/
theorem late_term_le (hd : 100 ≤ d) {k : ℕ} (Γ : Leaves d N (leafLength d) k) {i : ℕ}
    (h26 : 26 ≤ i) (hi : 2 * i < N) :
    dot (ind Γ.sites) (avg^[i] (ind Γ.sites)) ≤
      #Γ.sites * ((if i < leafLength d then leafLength d * ret d 13 else 0) +
        1e-8 * ((i : ℝ) ^ 2)⁻¹) := by
  have hd0 : 0 < d := by omega
  split_ifs with h
  · refine (dot_indicator_le hd0 _ hi fun x hx ↦
      (by exact_mod_cast card_near_le_length Γ h hx :
        _ ≤ (leafLength d : ℝ))).trans ?_
    have hr : ret d (i / 2) ≤ ret d 13 := ret_antitone d (by omega)
    have h0 : 0 ≤ 1e-8 * ((i : ℝ) ^ 2)⁻¹ := by positivity
    gcongr
    exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right h0)
  · have h := not_lt.mp h
    refine (dot_indicator_le hd0 _ hi fun x hx ↦
      card_near_le_sq Γ (leafLength_pos hd0) h hx).trans ?_
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (sq_mul_ret_le hd h) (Nat.cast_nonneg _)

/-- A walk of at most 26 steps stays on one leaf. -/
theorem early_term_le (hd : 100 ≤ d) (h60 : 60 ≤ N) {k : ℕ} (Γ : Leaves d N (leafLength d) k)
    {i l : ℕ} (hi : i ≤ 26) (hl : i / 2 = l) :
    dot (ind Γ.sites) (avg^[i] (ind Γ.sites)) ≤ #Γ.sites * (leafLength d * ret d l) := by
  subst hl
  refine dot_indicator_le (by omega) _ (by omega) fun x hx ↦ ?_
  have : i < leafLength d := by
    rw [leafLength]
    nlinarith
  exact_mod_cast card_near_le_length Γ this hx

variable {k : ℕ} (Γ : Leaves d N (leafLength d) k) {f : Torus d N → ℝ}

theorem head_le (hd : 100 ≤ d) (h60 : 60 ≤ N) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x, f x ≤ avg (ind Γ.sites) x) :
    ∑ j ∈ range 25, dot f (avg^[j] f) ≤
      1.51 * dot f f + 2.55 * 10 ^ 9 * (#Γ.sites * (leafLength d * ret d 13)) := by
  have hd0 : 0 < d := by omega
  have h := moments_le step_isHermitian (fun x y ↦ kernel_nonneg 1 x y) (kernel_sum hd0 1) f
  have h24 : dot f (avg^[24] f) ≤ #Γ.sites * (leafLength d * ret d 13) :=
    (dot_iterate_le hd0 hf hs (i := 26) rfl).trans (early_term_le hd h60 Γ le_rfl rfl)
  simp only [← iterate_eq hd0] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h24 (by norm_num)))

omit [NeZero N] in
theorem sum_short_le (a b n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∑ j ∈ Ico a b, (if j + 2 < n then n * r else 0) ≤ (n : ℝ) ^ 2 * r := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hr)
  have : #{j ∈ Ico a b | j + 2 < n} ≤ #(range n) :=
    card_le_card fun j hj ↦ mem_range.mpr (by have := (mem_filter.mp hj).2; omega)
  rw [card_range] at this
  exact_mod_cast this

omit [NeZero N] in
theorem sum_inv_sq_le (b : ℕ) : ∑ j ∈ Ico 25 b, (((j + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
  rw [sum_Ico_add' (fun j : ℕ ↦ ((j : ℝ) ^ 2)⁻¹) 25 b 2]
  refine (sum_le_sum_of_subset_of_nonneg (t := Ioo 26 (b + 2))
    (fun j hj ↦ ?_) fun j _ _ ↦ by positivity).trans
    ((sum_Ioo_inv_sq_le 26 (b + 2)).trans (by norm_num))
  simp only [mem_Ico, mem_Ioo] at hj ⊢
  omega

theorem tail_le (hd : 100 ≤ d) {K : ℕ} (hK : 2 * K + 8 < N) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x, f x ≤ avg (ind Γ.sites) x) :
    ∑ j ∈ Ico 25 (K + 1), dot f (avg^[j] f) ≤
      #Γ.sites * ((leafLength d : ℝ) ^ 2 * ret d 13 + 1e-8) := by
  have hterm (j : ℕ) (hj : j ∈ Ico 25 (K + 1)) : dot f (avg^[j] f) ≤
      #Γ.sites * ((if j + 2 < leafLength d then leafLength d * ret d 13 else 0) +
        1e-8 * (((j + 2 : ℕ) : ℝ) ^ 2)⁻¹) := by
    obtain ⟨h25, hjK⟩ := mem_Ico.mp hj
    exact (dot_iterate_le (by omega) hf hs (i := j + 2) rfl).trans
      (late_term_le hd Γ (by omega) (by omega))
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add (sum_short_le _ _ _ (ret_nonneg d 13)) ?_)
    (Nat.cast_nonneg _)
  linarith [sum_inv_sq_le (K + 1)]

theorem dot_self_le (hd : 100 ≤ d) (h60 : 60 ≤ N) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x, f x ≤ avg (ind Γ.sites) x) : dot f f ≤ 0.12563 * #Γ.sites := by
  have hd0 : 0 < d := by omega
  have hA : (0 : ℝ) < #Γ.sites := by
    rw [Γ.card_sites (leafLength_pos hd0)]
    have := leafLength_pos hd0
    positivity
  have huu : ind Γ.sites ⬝ᵥ ind Γ.sites = #Γ.sites := by simp [ind, dotProduct]
  have hm := moment_pow_le step_isHermitian (fun x y ↦ kernel_nonneg 1 x y) (kernel_sum hd0 1)
    (ind Γ.sites) (by rw [huu]; exact hA) 12
  rw [← iterate_eq hd0, ← iterate_eq hd0, huu] at hm
  have h24 : dot (ind Γ.sites) (avg^[2 * 12] (ind Γ.sites)) / #Γ.sites ≤ 0.12563 ^ 12 := by
    rw [div_le_iff₀ hA, mul_comm _ (#Γ.sites : ℝ)]
    exact (early_term_le hd h60 Γ (l := 12) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (length_mul_ret_twelve hd) hA.le)
  have h2 := le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (hm.trans h24)
  rw [div_le_iff₀ hA] at h2
  exact (dot_iterate_le hd0 hf hs (j := 0) rfl).trans h2

end Energy

open Energy

/-- The energy of a function between zero and the average of the leaf indicator. -/
theorem green_le (hd : 100 ≤ d) (h60 : 60 ≤ N) {k : ℕ} (Γ : Leaves d N (leafLength d) k) {K : ℕ}
    (hK : 2 * K + 8 < N) (f : Torus d N → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x, f x ≤ avg (fun y ↦ if y ∈ Γ.sites then 1 else 0) x) :
    green K f ≤ 1.51 * dot f f + 0.0050 * #Γ.sites ∧ dot f f ≤ 0.12563 * #Γ.sites := by
  refine ⟨?_, dot_self_le Γ hd h60 hf hs⟩
  have hsplit : green K f ≤
      ∑ j ∈ range 25, dot f (avg^[j] f) + ∑ j ∈ Ico 25 (K + 1), dot f (avg^[j] f) := by
    rw [← sum_union (by
      rw [disjoint_left]
      intro j hj hj'
      simp only [mem_range, mem_Ico] at hj hj'
      omega)]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
      sum_nonneg fun x _ ↦ mul_nonneg (hf x) (iterate_nonneg (by omega) j hf x)
    simp only [mem_union, mem_range, mem_Ico] at hj ⊢
    omega
  obtain ⟨ha, hb⟩ := length_mul_ret_thirteen hd
  have hconst : 2.55 * 10 ^ 9 * (leafLength d * ret d 13) +
      ((leafLength d : ℝ) ^ 2 * ret d 13 + 1e-8) ≤ 0.0050 := by
    norm_num at ha hb ⊢
    linarith
  calc green K f ≤ 1.51 * dot f f + 2.55 * 10 ^ 9 * (#Γ.sites * (leafLength d * ret d 13)) +
        #Γ.sites * ((leafLength d : ℝ) ^ 2 * ret d 13 + 1e-8) :=
        hsplit.trans (add_le_add (head_le Γ hd h60 hf hs) (tail_le Γ hd hK hf hs))
    _ = 1.51 * dot f f + (2.55 * 10 ^ 9 * (leafLength d * ret d 13) +
        ((leafLength d : ℝ) ^ 2 * ret d 13 + 1e-8)) * #Γ.sites := by ring
    _ ≤ 1.51 * dot f f + 0.0050 * #Γ.sites :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg _))

end StatMech.Cubic
