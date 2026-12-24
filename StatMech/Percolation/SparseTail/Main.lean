module

public import StatMech.Percolation.HeavierKernels.LayerMain
public import StatMech.Percolation.PowersOfTwo.Main
public import StatMech.Percolation.SparseTail.FirstBlock
public import StatMech.Percolation.SparseTail.Renormalization

/-!
# No percolation at the critical point for a heavy tail on few distances

Independent percolation on `ℤ`: the pair `{x, y}` is open with probability
`1 - exp (-β J |x - y|)`, and `J` is summable. Write `Φ(N) = ∑ d ≥ 1, min d N * J d`. The coupling
at the distance `D i` is `exp (-g i)`, where `D (i + 1) ≥ i⁴ D i` and `c √i ≤ g i ≤ A i` for large
`i`, and `g` is nondecreasing with steps of at most `A`. So the couplings at these few distances
have a much heavier tail than the inverse square. Suppose also that `Φ(N) ≤ i^A exp (-g i) N` for
some `N` between `i D i` and `D (i + 1) / 4`, for all large `i`. Then percolation at `β` implies
percolation at some `β' < β`. So there is no infinite cluster at the critical point, and the density
of the infinite cluster is continuous there. The critical point is positive, with percolation above
it.

The couplings `2^{-i}` at the distances `2^(2^i)`, with no other pairs, satisfy the conditions.

* `exists_lt_theta_pos_of_sparseTail`: percolation at a smaller parameter.
* `theta_critical_eq_zero_of_sparseTail`, `continuousAt_theta_critical_of_sparseTail`: the critical
  point.
* `critical_pos_of_sparseTail`: the transition exists.
* `theta_critical_doublePowers`: the example.

This is Theorem 1.3 of Y. R. Pei, *Continuity for one-dimensional percolation with irregular
couplings heavier than the inverse square*, <https://doi.org/10.5281/zenodo.25610510>.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NNReal Filter Topology Finset Classical
open Peapods.LongRange
open StatMech.Excess.ScaleChoice (crossing)
open StatMech.Network (openBonds)
namespace StatMech.Excess

variable {J : ℕ → ℝ≥0} {D : ℕ → ℕ} {g : ℕ → ℝ} {c A : ℝ}

/-! ## The theorem -/

/-- The first level of the renormalization. -/
theorem SparseTail.exists_level (a A : ℝ) :
    ∃ s : ℕ, 4 ≤ s ∧ 16 / a ≤ (s : ℝ) - 1 ∧ 27 * Real.exp (2 * A) ≤ (s : ℝ) ^ 4 := by
  obtain ⟨s, h₁, h₂, h₃⟩ := ((eventually_ge_atTop 4).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 / a + 1)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (27 * Real.exp (2 * A))))).exists
  have h₄ : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  exact ⟨s, h₁, by linarith, h₃.trans (le_self_pow₀ h₄ (by norm_num))⟩

/-- **Percolation below.** If there is an infinite cluster at `β J`, then also at `β' J` for some
`β' < β`. -/
theorem exists_lt_theta_pos_of_sparseTail (hJ : Summable J) (hc : 0 < c)
    (h : SparseTail J D g c A) {β : ℝ≥0} (hθ : 0 < theta (β • J)) :
    ∃ β' < β, 0 < theta (β' • J) := by
  have hA := h.nonneg hc
  have hβ : 0 < β := Criterion.pos_of_theta_pos hθ
  have hθ₂ : 0 < theta (β • J) ^ 2 := by positivity
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := SparseTail.exists_level (theta (β • J) ^ 2 / 72) A
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 4 * (s : ℝ) ^ 4 * ((s : ℝ) + 1) ^ 12 := ⟨_, rfl⟩
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hS₀ : 0 < S := by rw [hS]; positivity
  obtain ⟨k, m, B, R, n, j₀, f, hB⟩ := h.exists_firstBlock hJ hc hθ (ε := 1 / (s : ℝ) ^ 12)
    (q := 1 / (32 * S)) (by positivity) (by positivity) (2 * S * Real.exp A) s
  set θ := theta (β • J)
  -- the first block at a smaller parameter
  have hm := B.measurableSet_good B.placed_zero (θ ^ 2 / 72 / 16)
  have hP : 1 - 1 / (s : ℝ) ^ 12 <
      (lineLaw (β • J)).real (B.Good B.size {0} (θ ^ 2 / 72 / 16)) := by
    have h₁ := hB.good
    rw [probReal_compl_eq_one_sub hm] at h₁
    linarith
  have hc₁ := ((Criterion.continuous_real_local J (B.local_good B.placed_zero
    (θ ^ 2 / 72 / 16))).tendsto β).eventually_const_lt hP
  have hc₂ := ((Criterion.continuous_real_see J (0 - (R : ℕ)) (2 * R + 1) fun ξ ↦
    n ≤ size (interval (2 * R + 1)) (openBonds ξ) (center R)).tendsto β).eventually_const_lt
      (u := θ / 3) (lt_of_lt_of_le (by linarith) hB.rich)
  have hc₃ : ∀ᶠ β' in 𝓝 β, β / 2 < β' := eventually_gt_nhds (half_lt_self hβ)
  have : (𝓝[<] β).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hβ⟩
  have hc₄ : ∀ᶠ β' in 𝓝[<] β, β' < β := self_mem_nhdsWithin
  have hc₅ := (hc₁.and (hc₂.and hc₃)).filter_mono (nhdsWithin_le_nhds (s := Set.Iio β))
  obtain ⟨β', ⟨hP', hrich', hβ'⟩, hlt⟩ := (hc₅.and hc₄).exists
  have hP' : 1 - 1 / (s : ℝ) ^ 12 <
    (lineLaw (β' • J)).real (B.Good B.size {0} (θ ^ 2 / 72 / 16)) := hP'
  have hrich' : θ / 3 < (lineLaw (β' • J)).real (Rich R n 0) := hrich'
  have hβ' : (β : ℝ) / 2 ≤ β' := by exact_mod_cast hβ'.le
  have hstart : B.Start (β' • J) D (θ ^ 2 / 72) (1 / (32 * S)) A (2 * S * Real.exp A) s j₀ f :=
    { a_pos := by positivity
      A_nonneg := hA
      G_pos := by positivity
      s_ge := hs₁
      s_ge_a := hs₂
      s_ge_A := hs₃
      s_le := hB.s_le
      growth := hB.growth
      size_le := hB.size_le
      f_pos := hB.f_pos
      fiber := hB.fiber
      good := by
        rw [probReal_compl_eq_one_sub hm]
        linarith
      thin := hB.thin _ hrich'.le
      rate := hB.rate β' hβ'
      small := by
        rw [← hS]
        refine le_of_eq ?_
        field_simp
        norm_num }
  exact ⟨β', hlt, Marks.theta_pos hstart⟩

/-! ## The transition -/

/-- The block with one marked point. -/
def SparseTail.single : Marks Unit where
  size := 1
  pos _ := 0
  rich _ := Set.univ
  pos_lt _ := one_pos
  local_rich _ := fun _ _ _ ↦ rfl

/-- There is percolation at large parameters. -/
theorem SparseTail.exists_theta_pos (h : SparseTail J D g c A) (hc : 0 < c) :
    ∃ β : ℝ≥0, 0 < theta (β • J) := by
  have hA := h.nonneg hc
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := SparseTail.exists_level 1 A
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 4 * (s : ℝ) ^ 4 * ((s : ℝ) + 1) ^ 12 := ⟨_, rfl⟩
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hS₀ : 0 < S := by rw [hS]; positivity
  obtain ⟨j₀, hj₀, hj₁⟩ := ((eventually_forall_ge_atTop.mpr
    (h.growth.and (h.coupling.and h.step))).and (eventually_ge_atTop s)).exists
  obtain ⟨β, hβ⟩ : ∃ β : ℝ≥0, (β : ℝ) = 4 * (S * Real.exp A) * Real.exp (g j₀) :=
    ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨β, ?_⟩
  have hstart : single.Start (β • J) D 1 0 A (S * Real.exp A) s j₀ 1 :=
    { a_pos := one_pos
      A_nonneg := hA
      G_pos := by positivity
      s_ge := hs₁
      s_ge_a := hs₂
      s_ge_A := hs₃
      s_le := hj₁
      growth := fun j hj ↦ (hj₀ j hj).1
      size_le := by
        have h₁ : j₀ ≤ D j₀ := h.strictMono.le_apply
        change 1 ≤ D j₀
        omega
      f_pos := one_pos
      fiber := fun y ↦ (card_filter_le _ _).trans_eq (by simp)
      good := by
        have h₁ : single.Good single.size {0} (1 / 16) = Set.univ := by
          refine Set.eq_univ_of_forall fun ω ↦ ⟨0, ?_⟩
          have h₂ : single.lost single.size {0} ω 0 = ∅ := filter_eq_empty_iff.mpr fun e he he' ↦ by
            have h₃ : e.1 = 0 := mem_singleton.mp (mem_product.mp he).1
            refine he'.2 ?_
            rw [h₃]
            exact Renorm.Joined.refl one_pos
          rw [Marks.Small, h₂, card_empty, Nat.cast_zero]
          positivity
        rw [h₁, Set.compl_univ, measureReal_empty]
        positivity
      thin := fun d _ ↦ by
        have h₁ : single.Thin d 1 = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ by
          have hω : (#{i | ω ∈ single.rich i ∧ TwoClusters.seenFrom d ω ∈ single.rich i} : ℝ) <
            1 * Fintype.card Unit := hω
          rw [filter_true_of_mem fun i _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩] at hω
          simp at hω
        rw [h₁, measureReal_empty]
      rate := fun t ↦ by
        have h₁ := TailScales.le_add_of_step (fun i hi ↦ (hj₀ i hi).2.2) le_rfl t
        have h₂ : Real.exp (-(A * t)) ≤ Real.exp (g j₀) * Real.exp (-g (j₀ + t)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ S * Real.exp A)
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hβ,
          (hj₀ (j₀ + t) (Nat.le_add_right _ _)).2.1, Fintype.card_unit, Nat.cast_one, div_one,
          mul_one]
        linarith
      small := by
        rw [← hS]
        refine le_of_eq ?_
        field_simp
        norm_num }
  exact Marks.theta_pos hstart

/-- The transition exists: the critical point is positive and percolation occurs above it. -/
theorem critical_pos_of_sparseTail (hJ : Summable J) (hc : 0 < c) (h : SparseTail J D g c A) :
    0 < (kernel J hJ).critical ∧ ∃ β : ℝ, 0 ≤ β ∧ 0 < (kernel J hJ).theta β := by
  obtain ⟨β, hθ⟩ := h.exists_theta_pos hc
  rw [theta_smul hJ] at hθ
  refine ⟨(kernel J hJ).critical_pos ⟨β, β.2, hθ⟩ ?_, β, β.2, hθ⟩
  by_contra hno
  have h₀ : (kernel J hJ).theta β = 0 := (kernel J hJ).theta_eq_zero (by
    have := mul_nonneg (le_max_right (β : ℝ) 0) (sub_nonneg.mpr (not_lt.mp hno))
    linarith)
  exact hθ.ne' h₀

/-! ## The critical point -/

/-- **No infinite cluster at the critical point.** -/
theorem theta_critical_eq_zero_of_sparseTail (hJ : Summable J) (hc : 0 < c)
    (h : SparseTail J D g c A) : (kernel J hJ).theta (kernel J hJ).critical = 0 := by
  by_contra hne
  have hpos := (critical_pos_of_sparseTail hJ hc h).1
  have hθ : 0 < theta ((kernel J hJ).critical.toNNReal • J) := by
    rw [theta_smul hJ, Real.coe_toNNReal _ hpos.le]
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨β', hβ', hθ'⟩ := exists_lt_theta_pos_of_sparseTail hJ hc h hθ
  rw [theta_smul hJ] at hθ'
  have h₁ := (kernel J hJ).critical_le β'.2 hθ'
  exact absurd (Real.lt_toNNReal_iff_coe_lt.mp hβ') (not_lt.mpr h₁)

/-- The density is continuous at the critical point. -/
theorem continuousAt_theta_critical_of_sparseTail (hJ : Summable J) (hc : 0 < c)
    (h : SparseTail J D g c A) :
    ContinuousAt (kernel J hJ).theta (kernel J hJ).critical :=
  continuousAt_theta_critical hJ (critical_pos_of_sparseTail hJ hc h).1
    (theta_critical_eq_zero_of_sparseTail hJ hc h)

/-! ## The example -/

/-- The couplings `2^{-i}` at the distances `2^(2^i)`, `i ≥ 0`, and `0` at all other distances. -/
def doublePowers (d : ℕ) : ℝ≥0 :=
  if 2 ^ 2 ^ Nat.log 2 (Nat.log 2 d) = d then (1 / 2) ^ Nat.log 2 (Nat.log 2 d) else 0

theorem doublePowers_two_pow (i : ℕ) : doublePowers (2 ^ 2 ^ i) = (1 / 2) ^ i := by
  rw [doublePowers, Nat.log_pow one_lt_two, Nat.log_pow one_lt_two, ite_eq_left rfl]

theorem doublePowers_eq_zero {d : ℕ} (hd : ∀ i, d ≠ 2 ^ 2 ^ i) : doublePowers d = 0 :=
  ite_eq_right fun h ↦ hd _ h.symm

theorem strictMono_doublePowers : StrictMono fun i : ℕ ↦ 2 ^ 2 ^ i := fun _ _ h ↦
  Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two h)

theorem summable_doublePowers : Summable doublePowers := by
  refine (strictMono_doublePowers.injective.summable_iff fun d hd ↦ ?_).mp ?_
  · exact doublePowers_eq_zero fun i h ↦ hd ⟨i, h.symm⟩
  · refine NNReal.summable_coe.mp (summable_geometric_two.congr fun i ↦ ?_)
    rw [Function.comp_apply, doublePowers_two_pow]
    push_cast
    rfl

/-- `Φ(N)` for the example. -/
theorem crossing_doublePowers (N : ℕ) : crossing doublePowers N =
    ∑' i : ℕ, ((min (2 ^ 2 ^ i) N : ℕ) : ℝ) * (1 / 2) ^ i := by
  let e (i : ℕ) : ℕ := 2 ^ 2 ^ i - 1
  have he₁ (i : ℕ) : e i + 1 = 2 ^ 2 ^ i := Nat.sub_add_cancel Nat.one_le_two_pow
  have he : Function.Injective e := fun i j h ↦ strictMono_doublePowers.injective (by
    rw [← he₁ i, ← he₁ j, h])
  have h := he.tsum_eq (f := fun d : ℕ ↦ ((min (d + 1) N : ℕ) : ℝ) * (doublePowers (d + 1) : ℝ))
    (Function.support_subset_iff'.mpr fun d hd ↦ by
      rw [doublePowers_eq_zero fun i h ↦ hd ⟨i, by have := he₁ i; omega⟩]
      simp)
  rw [crossing, ← h]
  refine tsum_congr fun i ↦ ?_
  rw [he₁, doublePowers_two_pow]
  push_cast
  rfl

theorem crossing_doublePowers_le (i N : ℕ) :
    crossing doublePowers N ≤ (i + 1) * 2 ^ 2 ^ i + N * (1 / 2) ^ i := by
  let f (j : ℕ) : ℝ := ((min (2 ^ 2 ^ j) N : ℕ) : ℝ) * (1 / 2) ^ j
  have hle (j : ℕ) : f j ≤ N * (1 / 2) ^ j :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)
  have hs : Summable f := (summable_geometric_two.mul_left (N : ℝ)).of_nonneg_of_le
    (fun j ↦ by positivity) hle
  rw [crossing_doublePowers]
  change ∑' j, f j ≤ _
  rw [← hs.sum_add_tsum_nat_add (i + 1)]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum (g := fun _ ↦ (2 : ℝ) ^ 2 ^ i) fun j hj ↦ ?_).trans_eq ?_
    · have h₁ : min (2 ^ 2 ^ j) N ≤ 2 ^ 2 ^ i := (min_le_left _ _).trans
        (strictMono_doublePowers.monotone (Nat.le_of_lt_succ (mem_range.mp hj)))
      have h₂ : ((min (2 ^ 2 ^ j) N : ℕ) : ℝ) ≤ 2 ^ 2 ^ i := by exact_mod_cast h₁
      calc f j ≤ 2 ^ 2 ^ i * 1 := mul_le_mul h₂ (pow_le_one₀ (by norm_num) (by norm_num))
            (by positivity) (by positivity)
        _ = _ := mul_one _
    · rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
  · refine (((_root_.summable_nat_add_iff (i + 1)).mpr hs).tsum_le_tsum (fun j ↦ hle _)
      ((_root_.summable_nat_add_iff (i + 1)).mpr (summable_geometric_two.mul_left _))).trans_eq ?_
    have h₁ (j : ℕ) : (N : ℝ) * (1 / 2) ^ (j + (i + 1)) = N * (1 / 2) ^ (i + 1) * (1 / 2) ^ j := by
      ring
    rw [tsum_congr h₁, _root_.tsum_mul_left, tsum_geometric_two]
    ring

/-- The example satisfies the hypothesis with `g i = i log 2`. -/
theorem sparseTail_doublePowers : ∃ c A : ℝ, 0 < c ∧
    SparseTail doublePowers (fun i ↦ 2 ^ 2 ^ i) (fun i ↦ i * Real.log 2) c A := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hexp (i : ℕ) : Real.exp (-(i * Real.log 2)) = (1 / 2) ^ i := by
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast, one_div,
      inv_pow]
  have hpow : ∀ᶠ i : ℕ in atTop, 4 * i + 2 ≤ 2 ^ i := by
    refine eventually_atTop.mpr ⟨5, fun i hi ↦ ?_⟩
    induction i, hi using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
      rw [pow_succ]
      omega
  have hdouble (i : ℕ) : 2 ^ 2 ^ (i + 1) = 2 ^ 2 ^ i * 2 ^ 2 ^ i := by
    rw [← pow_add, ← two_mul, ← pow_succ']
  refine ⟨Real.log 2, 1, hlog, strictMono_doublePowers, fun i j hij ↦ ?_, ?_, .of_forall fun i ↦ ?_,
    .of_forall fun i ↦ ⟨?_, ?_⟩, .of_forall fun i ↦ ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hlog.le
  · filter_upwards [hpow] with i hi
    rw [hdouble]
    refine Nat.mul_le_mul_right _ ?_
    calc i ^ 4 ≤ (2 ^ i) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
      _ = 2 ^ (i * 4) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
  · rw [doublePowers_two_pow, hexp]
    push_cast
    rfl
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hlog.le
    rw [Real.sqrt_le_left (Nat.cast_nonneg i)]
    exact_mod_cast Nat.le_self_pow two_ne_zero i
  · rw [one_mul]
    exact mul_le_of_le_one_right (Nat.cast_nonneg i) hlog'
  · push_cast
    linarith
  · filter_upwards [hpow, eventually_ge_atTop 2] with i hi hi₂
    have h₁ : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
    refine ⟨2 ^ i * ((i + 1) * 2 ^ 2 ^ i), ?_, ?_, ?_⟩
    · refine le_trans (Nat.mul_le_mul_right _ (Nat.le_succ i)) ?_
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · rw [hdouble, ← mul_assoc, ← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      calc 4 * 2 ^ i * (i + 1) ≤ 4 * 2 ^ i * 2 ^ i := Nat.mul_le_mul_left _ h₁
        _ = 2 ^ (2 + i + i) := by
          rw [pow_add, pow_add]
          norm_num
        _ ≤ 2 ^ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
    · refine (crossing_doublePowers_le i _).trans ?_
      have h₂ : (2 : ℝ) ≤ i := by exact_mod_cast hi₂
      have h₃ : (2 : ℝ) ^ i * (1 / 2) ^ i = 1 := by rw [← mul_pow]; norm_num
      have h₄ : (0 : ℝ) ≤ (i + 1) * 2 ^ 2 ^ i := by positivity
      rw [Real.rpow_one, hexp]
      push_cast
      calc ((i : ℝ) + 1) * 2 ^ 2 ^ i + 2 ^ i * ((i + 1) * 2 ^ 2 ^ i) * (1 / 2) ^ i
          = (1 + 2 ^ i * (1 / 2) ^ i) * (((i : ℝ) + 1) * 2 ^ 2 ^ i) := by ring
        _ = 2 * (((i : ℝ) + 1) * 2 ^ 2 ^ i) := by rw [h₃]; ring
        _ ≤ i * (((i : ℝ) + 1) * 2 ^ 2 ^ i) := mul_le_mul_of_nonneg_right h₂ h₄
        _ = i * (2 ^ i * (1 / 2) ^ i) * (((i : ℝ) + 1) * 2 ^ 2 ^ i) := by rw [h₃, mul_one]
        _ = _ := by ring

theorem doublePowers_odd (m : ℕ) : doublePowers (2 * m + 3) = 0 :=
  doublePowers_eq_zero fun i hi ↦ by
    have h₁ : 2 ∣ 2 ^ 2 ^ i := dvd_pow_self 2 (by positivity)
    omega

/-- The earlier theorem on couplings at the powers of two does not apply. -/
theorem not_dyadicCondition_doublePowers {α c : ℝ} (hα : 0 < α) :
    ¬DyadicCondition doublePowers α c := fun h ↦ by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h.1
  have h₁ := hm (2 * m + 3) (by omega)
  have h₂ : doublePowers (2 ^ (2 * m + 3)) = 0 := doublePowers_eq_zero fun i hi ↦ by
    have h₃ := Nat.pow_right_injective le_rfl hi
    cases i with
    | zero => simp at h₃
    | succ i =>
      rw [pow_succ] at h₃
      omega
  rw [h₂, NNReal.coe_zero, mul_zero] at h₁
  have h₄ : (0 : ℝ) < (2 * m + 3 : ℕ) := Nat.cast_pos.mpr (by omega)
  exact absurd h₁ (not_le.mpr (by positivity))

/-- The theorems for couplings heavier than the inverse square do not apply. -/
theorem not_tendsto_doublePowers :
    ¬Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * doublePowers d) atTop atTop := fun h ↦ by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (h.eventually_ge_atTop 1)
  have h₁ := hm (2 * m + 3) (by omega)
  rw [doublePowers_odd] at h₁
  norm_num at h₁

/-- The example has a phase transition, without an infinite cluster at the critical point. -/
theorem theta_critical_doublePowers :
    0 < (kernel doublePowers summable_doublePowers).critical ∧
      (∃ β : ℝ, 0 ≤ β ∧ 0 < (kernel doublePowers summable_doublePowers).theta β) ∧
      (kernel doublePowers summable_doublePowers).theta
        (kernel doublePowers summable_doublePowers).critical = 0 := by
  obtain ⟨c, A, hc, h⟩ := sparseTail_doublePowers
  have h₁ := critical_pos_of_sparseTail summable_doublePowers hc h
  exact ⟨h₁.1, h₁.2, theta_critical_eq_zero_of_sparseTail summable_doublePowers hc h⟩

end StatMech.Excess
