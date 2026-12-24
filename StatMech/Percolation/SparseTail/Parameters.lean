module

public import StatMech.Percolation.JumpCriterion.Growth
public import StatMech.Percolation.JumpCriterion.Recursion
public import StatMech.Percolation.SparseTail.Cube
public import StatMech.Percolation.SparseTail.Scales
public import StatMech.Percolation.SparseTail.SplitPairs

/-!
# The parameters of the first block

The couplings are `exp (-g i)` at sparse distances `D i`. For a large index `r` the cube has the
short steps `D i` with `r - digits r < i ≤ r`, once each, and the steps `D i` with `i₀ ≤ i ≤ r`,
`2 w` times each. This file contains the bounds for the parameters of the block.

* `SparseTail`: the assumptions on the couplings.
* `SparseTail.shape`: the steps satisfy the assumptions for a sparse cube.
* `SparseTail.eventually_rich`: a point is rich with probability at least `θ / 2`.
* `SparseTail.exists_split_le`: the mean number of split pairs is at most `C N / r^4`.
* `SparseTail.eventually_rate`: the couplings beyond the block, times the number of points of the
  cube.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NNReal Filter Topology Finset Classical
open Peapods.LongRange
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

/-- The hypothesis of the theorem. The distances `D i` grow at least like `D (i + 1) ≥ i⁴ D i`. The
coupling at `D i` is `exp (-g i)`, where `g` is nondecreasing, lies between `c √i` and `A i`, and
grows by at most `A` in one step. For some `N` between `i D i` and `D (i + 1) / 4` the sum `Φ(N)` is
at most `i^A exp (-g i) N`. The last five conditions are asked for all large `i` only. Nothing is
asked of the couplings at other distances, except through `Φ`. -/
structure SparseTail (J : ℕ → ℝ≥0) (D : ℕ → ℕ) (g : ℕ → ℝ) (c A : ℝ) : Prop where
  strictMono : StrictMono D
  monotone : Monotone g
  growth : ∀ᶠ i : ℕ in atTop, i ^ 4 * D i ≤ D (i + 1)
  coupling : ∀ᶠ i : ℕ in atTop, (J (D i) : ℝ) = Real.exp (-g i)
  bounds : ∀ᶠ i : ℕ in atTop, c * √i ≤ g i ∧ g i ≤ A * i
  step : ∀ᶠ i : ℕ in atTop, g (i + 1) ≤ g i + A
  crossing_le : ∀ᶠ i : ℕ in atTop, ∃ N : ℕ, i * D i ≤ N ∧ 4 * N ≤ D (i + 1) ∧
    crossing J N ≤ (i : ℝ) ^ A * Real.exp (-g i) * N

namespace SparseTail
open Digits SparseCube TailScales

variable {J : ℕ → ℝ≥0} {D : ℕ → ℕ} {g : ℕ → ℝ} {c A B b G : ℝ} {β : ℝ≥0} {i₀ w r N L : ℕ}

theorem lower (h : SparseTail J D g c A) : ∀ᶠ i : ℕ in atTop, c * √i ≤ g i :=
  h.bounds.mono fun _ h ↦ h.1

theorem nonneg (h : SparseTail J D g c A) (hc : 0 < c) : 0 ≤ A := by
  obtain ⟨i, h₁, h₂⟩ := (h.bounds.and (eventually_gt_atTop 0)).exists
  have h₃ : (0 : ℝ) < i := Nat.cast_pos.mpr h₂
  have h₄ : 0 < c * √i := by positivity
  exact (pos_of_mul_pos_left (h₄.trans_le (h₁.1.trans h₁.2)) h₃.le).le

theorem eventually_mul_le (h : SparseTail J D g c A) (a : ℕ) :
    ∀ᶠ i : ℕ in atTop, a * D i ≤ D (i + 1) := by
  filter_upwards [h.growth, eventually_ge_atTop a, eventually_gt_atTop 0] with i h₁ h₂ h₃
  exact (Nat.mul_le_mul_right _ (h₂.trans (Nat.le_self_pow (by norm_num) i))).trans h₁

/-! ### The steps -/

/-- The short steps. -/
def shortStep (D : ℕ → ℕ) (r j : ℕ) : ℕ := D (r - digits r + 1 + j)

/-- The other steps, `2 w` times each. -/
def longStep (D : ℕ → ℕ) (i₀ r w : ℕ) : Fin ((r + 1 - i₀) * (2 * w)) → ℕ :=
  repeated (fun j ↦ D (i₀ + j)) (r + 1 - i₀) w

theorem shape (hD : StrictMono D) (hw : 0 < w) (hi : ∀ j ≥ i₀, (4 * w + 1) * D j ≤ D (j + 1))
    (hr : i₀ ≤ r - digits r) (hr' : digits r ≤ r) (hL : 4 * L ≤ D (r - digits r + 1))
    (hN : 4 * D (r + 1) ≤ N) :
    Shape N (L / 4) (digits r) ((r + 1 - i₀) * (2 * w)) (shortStep D r) (longStep D i₀ r w) := by
  have hstep (j : ℕ) (hj : i₀ ≤ j) : 5 * D j ≤ D (j + 1) :=
    (Nat.mul_le_mul_right _ (by omega)).trans (hi j hj)
  have hshort (j : ℕ) (_ : j < digits r) : 3 * shortStep D r j ≤ shortStep D r (j + 1) := by
    have := hstep (r - digits r + 1 + j) (by omega)
    unfold shortStep
    rw [← add_assoc]
    omega
  refine ⟨digits_pos r, Nat.mul_pos (by omega) (by omega), hshort, ?_, fun i ↦ ?_, fun u z ↦ ?_⟩
  · have h₁ : 0 < D (r - digits r + 1) := (Nat.zero_le _).trans_lt (hD (Nat.lt_succ_self _))
    unfold shortStep
    rw [add_zero]
    omega
  · set a := (finProdFinEquiv.symm i).1
    have ha : (a : ℕ) < r + 1 - i₀ := a.2
    change 4 * D (i₀ + a) ≤ _ ∨ ∃ j < digits r, D (i₀ + a) = _
    rcases Nat.lt_or_ge (r - digits r) (i₀ + a) with h | h
    · refine .inr ⟨i₀ + a - (r - digits r + 1), by omega, congrArg D ?_⟩
      omega
    · have h₁ := hD.monotone h
      have h₂ := hstep _ hr
      unfold shortStep
      rw [add_zero]
      omega
  · have h₁ := two_mul_value_le (p := r + 1 - i₀) (w := 2 * w) (E := fun j ↦ D (i₀ + j))
      (a := fun i ↦ #{a : Fin (2 * w) | u (finProdFinEquiv (i, a)) = true})
      (fun j _ ↦ by
        have := hi (i₀ + j) (by omega)
        rwa [show 2 * (2 * w) + 1 = 4 * w + 1 by ring])
      fun i ↦ (card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [← lift_repeated] at h₁
    have h₂ := two_mul_value_le (p := digits r) (w := 1) (E := shortStep D r)
      (a := fun j ↦ if z j then 1 else 0) hshort fun j ↦ by split_ifs <;> simp
    rw [← lift_eq_value] at h₂
    have h₃ : i₀ + (r + 1 - i₀) = r + 1 := by omega
    have h₄ : shortStep D r (digits r) = D (r + 1) := congrArg D (by omega)
    simp only [h₃] at h₁
    rw [h₄] at h₂
    unfold longStep Fibres.offset
    omega

/-! ### Rich points -/

theorem sqrt_div_two_le {l : ℕ} (h : r ≤ 4 * l) : √(r : ℝ) / 2 ≤ √l := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  have : (r : ℝ) ≤ 4 * l := by exact_mod_cast h
  linarith

/-- **Rich points.** -/
theorem eventually_rich (h : SparseTail J D g c A) (hJ : Summable J) (hc : 0 < c)
    (hθ : 0 < theta (β • J)) : ∀ᶠ r : ℕ in atTop, 0 < lowerSize g A r ∧ ∀ L : ℕ,
      (r - digits r) * D (r - digits r) ≤ L →
      crossing J L ≤ ((r - digits r : ℕ) : ℝ) ^ A * Real.exp (-g (r - digits r)) * L →
        theta (β • J) / 2 ≤ (lineLaw (β • J)).real (Rich (L / 4) (lowerSize g A r) 0) := by
  have hA := h.nonneg hc
  filter_upwards [tendsto_sub_digits.eventually h.lower, eventually_two_mul_digits_le,
    eventually_log_le_sqrt (show 0 < c / (2 * (A + 1)) by positivity), eventually_ge_atTop 8,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (64 * β / theta (β • J))]
    with r h₁ h₂ h₃ h₄ h₅
  set l := r - digits r with hl
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hx : 0 ≤ g l - (A + 1) * Real.log r := by
    have h₆ : (A + 1) * Real.log r ≤ c * (√r / 2) := by
      refine (mul_le_mul_of_nonneg_left h₃ (by linarith)).trans_eq ?_
      field_simp
    have h₇ := mul_le_mul_of_nonneg_left (sqrt_div_two_le (r := r) (l := l) (by omega)) hc.le
    linarith
  set n := lowerSize g A r with hn
  have hn₂ : (n : ℝ) ≤ 2 * Real.exp (g l - (A + 1) * Real.log r) := by
    have h₆ := (Nat.ceil_lt_add_one (Real.exp_pos (g l - (A + 1) * Real.log r)).le).le
    have h₇ := Real.one_le_exp hx
    exact h₆.trans (by linarith)
  refine ⟨Nat.ceil_pos.mpr (Real.exp_pos _), fun L hL hΦ ↦ ?_⟩
  have hL₈ : 8 ≤ L := by
    have h₆ : l ≤ D l := h.strictMono.le_apply
    have h₇ := Nat.mul_le_mul_left l h₆
    have h₈ : 4 ≤ l := by omega
    have h₉ := Nat.mul_le_mul h₈ h₈
    omega
  have hR : 0 < L / 4 := by omega
  have hR' : (L : ℝ) ≤ 8 * ((L / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ 8 * (L / 4))
  have hK : Summable (β • J) := hJ.const_smul β
  refine le_trans ?_ (theta_sub_le_rich hK hR n)
  set θ := theta (β • J)
  have hkey : Real.exp (g l - (A + 1) * Real.log r) * ((l : ℝ) ^ A * Real.exp (-g l)) ≤ 1 / r := by
    have h₆ : (l : ℝ) ^ A ≤ Real.exp (Real.log r * A) := by
      rw [← Real.rpow_def_of_pos hr₀]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le _ _)) hA
    calc Real.exp (g l - (A + 1) * Real.log r) * ((l : ℝ) ^ A * Real.exp (-g l))
        ≤ Real.exp (g l - (A + 1) * Real.log r) *
            (Real.exp (Real.log r * A) * Real.exp (-g l)) := by gcongr
      _ = Real.exp (-Real.log r) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ = 1 / r := by rw [Real.exp_neg, Real.exp_log hr₀, one_div]
  have h₆ : crossing (β • J) (L / 4) ≤ β * ((l : ℝ) ^ A * Real.exp (-g l) * L) := by
    refine (Jump.crossing_mono hK (Nat.div_le_self L 4)).trans ?_
    rw [crossing_smul]
    exact mul_le_mul_of_nonneg_left hΦ β.2
  have h₇ : 2 * n * crossing (β • J) (L / 4) / ((L / 4 : ℕ) : ℝ) ≤ θ / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hR)]
    have h₈ : 32 * β * (1 / r) ≤ θ / 2 := by
      rw [div_le_iff₀ hθ] at h₅
      rw [mul_one_div, div_le_iff₀ hr₀]
      linarith
    calc 2 * n * crossing (β • J) (L / 4)
        ≤ 2 * (2 * Real.exp (g l - (A + 1) * Real.log r)) *
            (β * ((l : ℝ) ^ A * Real.exp (-g l) * L)) :=
          mul_le_mul (by linarith) h₆ (Jump.crossing_nonneg _ _) (by positivity)
      _ = 4 * β * L * (Real.exp (g l - (A + 1) * Real.log r) *
            ((l : ℝ) ^ A * Real.exp (-g l))) := by ring
      _ ≤ 4 * β * L * (1 / r) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ 4 * β * (8 * ((L / 4 : ℕ) : ℝ)) * (1 / r) := by gcongr
      _ = 32 * β * (1 / r) * ((L / 4 : ℕ) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₈ (Nat.cast_nonneg _)
  linarith

/-! ### Split pairs -/

/-- **Split pairs.** -/
theorem exists_split_le (h : SparseTail J D g c A) (hJ : Summable J) (hc : 0 < c) (hβ : 0 < β)
    (hB : A + 12 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∃ i₁ : ℕ, ∀ᶠ r : ℕ in atTop, ∀ r' N, Next g A B r r' →
      r' * D r' ≤ N → crossing J N ≤ (r' : ℝ) ^ A * Real.exp (-g r') * N →
        ∀ i, i₁ ≤ i → i ≤ r → ∀ R n, ∑ x ∈ core N, (lineLaw (β • J)).real
          (Split N R n (upperSize g r) (D i) x) ≤ N * (C / (r : ℝ) ^ 4) := by
  have hA := h.nonneg hc
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.mp (h.coupling.and (h.lower.and (eventually_gt_atTop 0)))
  set b₀ : ℝ := β / (2 + β) with hb₀
  have hb₀' : 0 < b₀ := by positivity
  refine ⟨11 / √b₀ + 256 * β, by positivity, i₁, ?_⟩
  filter_upwards [eventually_ge_atTop i₁, eventually_ge_atTop 16,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / b₀)] with r hri hr hrb r' N hn hN hΦ i hi
      hir R n
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr₀ : (0 : ℝ) < r := by linarith
  have hr'₀ : (0 : ℝ) < r' := hr₀.trans (Nat.cast_lt.mpr hn.lt)
  have hD : 0 < D i := lt_of_lt_of_le (hi₁ i hi).2.2 h.strictMono.le_apply
  have hDr : D i ≤ D r := h.strictMono.monotone hir
  have hDr' : D r < D r' := h.strictMono hn.lt
  have hN₁₆ : 16 * D r ≤ N := by
    refine le_trans (Nat.mul_le_mul ?_ hDr'.le) hN
    have := hn.lt
    omega
  have hK : Summable (β • J) := hJ.const_smul β
  set M := upperSize g r with hM
  set e := Real.exp (g r + 8 * Real.log r) with he
  have hgr : 0 ≤ g r := le_trans (by positivity) (hi₁ r hri).2.1
  have he₁ : 1 ≤ e := Real.one_le_exp (by linarith [Real.log_nonneg hr₁])
  have he' : e = Real.exp (g r) * (r : ℝ) ^ 8 := by
    rw [he, Real.exp_add, mul_comm 8, Real.exp_mul, Real.exp_log hr₀]
    norm_cast
  have hMe : e ≤ M := Nat.le_ceil e
  have hMe' : (M : ℝ) ≤ 2 * e := (Nat.ceil_lt_add_one (by linarith : 0 ≤ e)).le.trans (by linarith)
  have hKd : ((β • J) (D i) : ℝ) = β * Real.exp (-g i) := by
    rw [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, (hi₁ i hi).1]
  have hgi : 0 ≤ g i := le_trans (by positivity) (hi₁ i hi).2.1
  have hp : b₀ * Real.exp (-g r) ≤ (openProb ((β • J) (D i)) : ℝ) := by
    refine le_trans ?_ (OneDistance.le_openProb (κ := (β • J) (D i)) (by
      have := ((β • J) (D i)).2
      linarith))
    rw [hKd, hb₀, div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (h.monotone hir))) hβ'.le
    · have : Real.exp (-g i) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have := mul_le_mul_of_nonneg_left this hβ'.le
      linarith
  have hpM : b₀ * (r : ℝ) ^ 8 ≤ (openProb ((β • J) (D i)) : ℝ) * M := by
    calc b₀ * (r : ℝ) ^ 8 = b₀ * Real.exp (-g r) * e := by
          rw [he', Real.exp_neg]
          field_simp
      _ ≤ _ := mul_le_mul hp hMe (by positivity) (le_trans (by positivity) hp)
  have hpM₁ : 1 ≤ (openProb ((β • J) (D i)) : ℝ) * M := by
    refine le_trans ?_ hpM
    have h₁ : (r : ℝ) ≤ (r : ℝ) ^ 8 := le_self_pow₀ hr₁ (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left (hrb.trans h₁) hb₀'.le
    rwa [mul_one_div_cancel hb₀'.ne'] at h₂
  have hsqrt : √b₀ * (r : ℝ) ^ 4 ≤ √((openProb ((β • J) (D i)) : ℝ) * M) := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hpM)
    rw [mul_pow, Real.sq_sqrt hb₀'.le]
    ring
  have hW : 0 < N / 8 := by omega
  have hW' : (N : ℝ) ≤ 16 * ((N / 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 16 * (N / 8))
  have hM₀ : 0 < M := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith) hMe)
  refine (SplitPairs.sum_split_le hK hW hD hM₀ hpM₁ (fun x hx ↦ ?_) R n).trans ?_
  · obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hx
    omega
  have hcore : (#(core N) : ℝ) ≤ 2 * N := by
    have h₁ : #(core N) ≤ N + 1 := (card_filter_le _ _).trans_eq (card_range _)
    exact_mod_cast (by omega : #(core N) ≤ 2 * N)
  have h₁ : 11 * N / √((openProb ((β • J) (D i)) : ℝ) * M) ≤ N * (11 / √b₀ / (r : ℝ) ^ 4) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt).trans_eq ?_
    field_simp
  have hkey : e * ((r' : ℝ) ^ A * Real.exp (-g r')) ≤ 1 / (r : ℝ) ^ 4 := by
    have h₂ : Real.log r ≤ Real.log r' := Real.log_le_log hr₀ (Nat.cast_le.mpr hn.lt.le)
    have h₃ := mul_le_mul_of_nonneg_right hB (Real.log_natCast_nonneg r')
    calc e * ((r' : ℝ) ^ A * Real.exp (-g r'))
        = Real.exp (g r + 8 * Real.log r + (Real.log r' * A + -g r')) := by
          rw [Real.rpow_def_of_pos hr'₀, ← Real.exp_add, he, ← Real.exp_add]
      _ ≤ Real.exp (-(4 * Real.log r)) := Real.exp_le_exp.mpr (by linarith [hn.lower])
      _ = 1 / (r : ℝ) ^ 4 := by
          rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hr₀, one_div]
          norm_cast
  have h₂ : 4 * M * crossing (β • J) (N / 8) / ((N / 8 : ℕ) : ℝ) ≤ 128 * β * (1 / (r : ℝ) ^ 4) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hW)]
    have h₃ : crossing (β • J) (N / 8) ≤ β * ((r' : ℝ) ^ A * Real.exp (-g r') * N) := by
      refine (Jump.crossing_mono hK (Nat.div_le_self N 8)).trans ?_
      rw [crossing_smul]
      exact mul_le_mul_of_nonneg_left hΦ β.2
    calc 4 * M * crossing (β • J) (N / 8)
        ≤ 4 * (2 * e) * (β * ((r' : ℝ) ^ A * Real.exp (-g r') * N)) :=
          mul_le_mul (by linarith) h₃ (Jump.crossing_nonneg _ _) (by positivity)
      _ = 8 * β * N * (e * ((r' : ℝ) ^ A * Real.exp (-g r'))) := by ring
      _ ≤ 8 * β * (16 * ((N / 8 : ℕ) : ℝ)) * (1 / (r : ℝ) ^ 4) := by gcongr
      _ = _ := by ring
  have h₃ : #(core N) * (4 * M * crossing (β • J) (N / 8) / ((N / 8 : ℕ) : ℝ)) ≤
      2 * N * (128 * β * (1 / (r : ℝ) ^ 4)) :=
    mul_le_mul hcore h₂ (div_nonneg (mul_nonneg (by positivity) (Jump.crossing_nonneg _ _))
      (Nat.cast_nonneg _)) (by positivity)
  refine (add_le_add h₁ h₃).trans_eq ?_
  ring

/-! ### The couplings beyond the block -/

theorem eventually_next_le (h : SparseTail J D g c A) (hc : 0 < c) (hB : 0 ≤ B) :
    ∀ᶠ r : ℕ in atTop, ∀ r', Next g A B r r' → g r' ≤ (A + 1) * r := by
  have hA := h.nonneg hc
  filter_upwards [eventually_forall_ge_atTop.mpr h.lower, eventually_forall_ge_atTop.mpr
    (eventually_log_le_sqrt (show 0 < c / (4 * (B + 1) * (A + 1)) by positivity)), h.bounds,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * A + 1)] with r h₁ h₂ h₃ h₄ r' hn
  have h₅ := h₁ r' hn.lt.le
  have hy : 0 ≤ g r' := le_trans (by positivity) h₅
  set z := g r' / (4 * (A + 1)) with hz
  have hz₀ : 0 ≤ z := by positivity
  have hyz : g r' = 4 * (A + 1) * z := by
    rw [hz]
    field_simp
  have h₆ : B * Real.log r' ≤ z := by
    calc B * Real.log r' ≤ B * (c / (4 * (B + 1) * (A + 1)) * √r') :=
          mul_le_mul_of_nonneg_left (h₂ r' hn.lt.le) hB
      _ = B / (B + 1) * (c * √r' / (4 * (A + 1))) := by field_simp
      _ ≤ 1 * (g r' / (4 * (A + 1))) := by
          refine mul_le_mul ?_ (div_le_div_of_nonneg_right h₅ (by positivity)) (by positivity)
            one_pos.le
          rw [div_le_one (by linarith)]
          linarith
      _ = z := one_mul _
  have h₇ : 3 * z ≤ r + 1 := by
    have h₈ : (A + 1) * (3 * z) ≤ (A + 1) * (r + 1) := by
      linarith [hn.upper, h₃.2, mul_nonneg hA hz₀, Nat.cast_nonneg (α := ℝ) r]
    exact le_of_mul_le_mul_left h₈ (by linarith)
  linarith [hn.upper, h₃.2]

/-- **The couplings beyond the block.** The number of points of the cube is large enough. -/
theorem eventually_rate (h : SparseTail J D g c A) (hc : 0 < c) (hB : 0 ≤ B) (hβ : 0 < β)
    (hb : 0 < b) (G : ℝ) (i₀ : ℕ) : ∀ᶠ r : ℕ in atTop, ∀ r', Next g A B r r' →
      ∀ β' : ℝ≥0, (β : ℝ) / 2 ≤ β' → ∀ t : ℕ, ∀ x : ℝ,
        Real.exp ((A + 2) * (r + 1 - i₀ : ℕ)) ≤ x →
          G * Real.exp (-(A * t)) ≤ ((β' • J) (D (r' + 1 + t)) : ℝ) * (b / 4 * x) := by
  have hA := h.nonneg hc
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.mp (h.coupling.and h.step)
  filter_upwards [h.eventually_next_le hc hB, eventually_ge_atTop i₀, eventually_ge_atTop i₁,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((A + 2) * i₀ + 8 * G / (β * b))]
    with r h₁ h₂ h₃ h₄ r' hn β' hβ₂ t x hx
  have h₅ := le_add_of_step (fun i hi ↦ (hi₁ i hi).2) (h₃.trans hn.lt.le) (1 + t)
  rw [← add_assoc] at h₅
  push_cast at h₅
  have h₆ := (hi₁ (r' + 1 + t) (by have := hn.lt; omega)).1
  have h₇ : ((r + 1 - i₀ : ℕ) : ℝ) = r + 1 - i₀ := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h₇] at hx
  set u : ℝ := r - (A + 2) * i₀ with hu
  have h₈ : G ≤ β / 2 * (b / 4) * Real.exp u := by
    have h₉ : 8 * G / (β * b) ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [div_le_iff₀ (by positivity)] at h₉
    linarith
  calc G * Real.exp (-(A * t)) ≤ β / 2 * (b / 4) * Real.exp u * Real.exp (-(A * t)) :=
        mul_le_mul_of_nonneg_right h₈ (Real.exp_pos _).le
    _ = β / 2 * Real.exp (-((A + 1) * r + (1 + t) * A)) *
          (b / 4 * Real.exp ((A + 1) * r + (1 + t) * A + u - A * t)) := by
        rw [mul_assoc, ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ β' * Real.exp (-g (r' + 1 + t)) * (b / 4 * x) := by
        refine mul_le_mul (mul_le_mul hβ₂ (Real.exp_le_exp.mpr (neg_le_neg ?_))
          (Real.exp_pos _).le β'.2) (mul_le_mul_of_nonneg_left (le_trans ?_ hx) (by positivity))
          (by positivity) (mul_nonneg β'.2 (Real.exp_pos _).le)
        · linarith [h₁ r' hn]
        · refine Real.exp_le_exp.mpr ?_
          rw [hu]
          linarith
    _ = _ := by rw [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, h₆]

/-- The number of points of the cube, divided by the bound for the number at the same place. -/
theorem exp_le_card_div (hw : Real.exp (2 * (A + 2)) ≤ 2 * w + 1) (p m : ℕ) :
    Real.exp ((A + 2) * p) ≤ 2 ^ (p * (2 * w)) * 2 ^ m / (2 ^ m * (w.centralBinom : ℝ) ^ p) := by
  have hb : (0 : ℝ) < w.centralBinom := Nat.cast_pos.mpr w.centralBinom_pos
  have h₁ : Real.exp (A + 2) ≤ 4 ^ w / w.centralBinom := by
    rw [le_div_iff₀ hb, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hw))
      hb.le) (centralBinom_mul_sqrt_le w)
    rw [← Real.exp_nat_mul]
    norm_cast
  have h₂ : (2 : ℝ) ^ (p * (2 * w)) * 2 ^ m / (2 ^ m * (w.centralBinom : ℝ) ^ p) =
      (4 ^ w / w.centralBinom) ^ p := by
    rw [div_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
      show 2 * (w * p) = p * (2 * w) by ring]
    field_simp
  rw [h₂, mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h₁ p

end SparseTail

end StatMech.Excess
