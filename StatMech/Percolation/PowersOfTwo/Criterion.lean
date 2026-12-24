module

public import StatMech.Percolation.LongRange.Subcritical
public import StatMech.Percolation.PowersOfTwo.ErrorBounds
public import StatMech.Percolation.PowersOfTwo.LevelSums
public import StatMech.Percolation.PowersOfTwo.Renormalization

/-!
# A criterion for percolation below a parameter

Percolation on the line with couplings `J` at the parameter `β`. The scales `L < D₀ < D ≤ N / 4` are
good if few points are defective and few pairs are split. Then with probability close to one a
cluster of `{1, …, N}` contains almost all rich multiples of `Q` in a certain interval of length
`D`. This event depends on finitely many pairs, so its probability is also close to one for some
`β' < β`. The renormalization started from this block gives an infinite cluster at `β' J`.

* `GoodScales`: the conditions on the scales.
* `exists_lt_theta_pos_of_goodScales`: the criterion.

This is Proposition 4.1 of Y. R. Pei, *Continuity at the threshold for one-dimensional percolation
with couplings at the powers of two*, <https://doi.org/10.5281/zenodo.25588683>.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange
open StatMech.Network (openBonds)
namespace StatMech.Excess

/-- The conditions on the scales in Proposition 4.1, with `N = 2^s`, `L = 2^l`, `D₀ = 2^d₀`,
`D = 2^e`, `Q = 2^q`, for the couplings `J` at the parameter `β`. -/
structure GoodScales (J : ℕ → ℝ≥0) (β : ℝ≥0) (q b : ℕ) (C₀ : ℝ) (k s l d₀ e n M : ℕ) : Prop where
  half_lt : k < 2 * s
  le : s ≤ k
  long_le : e + 2 ≤ s
  short_lt : l < d₀ ∧ k ^ b * 2 ^ l ≤ 2 * 2 ^ d₀ ∧ 2 ^ d₀ ≤ k ^ b * 2 ^ l
  long_lt : d₀ < e ∧ k ^ b * 2 ^ d₀ ≤ 2 * 2 ^ e ∧ 2 ^ e ≤ k ^ b * 2 ^ d₀
  window_ge : k * 2 ^ q ≤ 2 ^ l
  sizes : 0 < n ∧ n ≤ M
  rich : theta (β • J) - 1 / k ≤ (lineLaw (β • J)).real (Rich (2 ^ l / 4) n 0)
  defective : (lineLaw (β • J)).real (Defective (2 ^ l / 4) n M 0) ≤ C₀ * Real.log k / k
  split_long : ∀ i, d₀ ≤ i → i < e →
    splitDensity (β • J) (2 ^ s) (2 ^ l / 4) n M (2 ^ i) ≤ C₀ / Real.log k ^ 2
  split_short : ∀ i, q ≤ i → i < d₀ →
    splitDensity (β • J) (2 ^ s) (2 ^ l / 4) n M (2 ^ i) ≤ 1 / (k : ℝ) ^ 4
  coupling : ∀ j ≥ s, Real.log j ^ 5 ≤ C₀ * (2 ^ j * J (2 ^ j) * (2 ^ e / 2 ^ s))

namespace Criterion
open TwoClusters (seenFrom)
open Renorm (Local local_rich)

variable {J : ℕ → ℝ≥0} {β : ℝ≥0} {q b k s l d₀ e n M m R : ℕ} {C₀ : ℝ}

/-! ### Events of finitely many pairs -/

/-- The probability of an event of the pairs in an interval is continuous in `β`. -/
theorem continuous_real_see (J : ℕ → ℝ≥0) (a : ℤ) (N : ℕ) (P : (IntervalEdge N → Bool) → Prop) :
    Continuous fun β : ℝ≥0 ↦ (lineLaw (β • J)).real {ω | P (see a N ω)} := by
  have h (β : ℝ≥0) := lineLaw_see (β • J) a N P
  simp only [h, bitMean, weight, rate, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  refine continuous_finsetSum _ fun ξ _ ↦ (continuous_finsetProd _ fun e _ ↦ ?_).mul
    continuous_const
  split_ifs <;> fun_prop

theorem continuous_real_local (J : ℕ → ℝ≥0) {N : ℕ} {P : Config 1 → Prop} (hP : Local N P) :
    Continuous fun β : ℝ≥0 ↦ (lineLaw (β • J)).real {ω | P ω} := by
  have h : {ω | P ω} = {ω | P (Renorm.fill N (see 1 N ω))} := by
    ext ω
    exact iff_of_eq (hP.eq_fill ω)
  rw [h]
  exact continuous_real_see J 1 N fun ξ ↦ P (Renorm.fill N ξ)

/-- If the windows of the points in question lie in `{1, …, N}`, then the points missed by a cluster
depend on the pairs inside `{1, …, N}`. -/
theorem local_missed {N Q a D : ℕ} (h₁ : R ≤ a) (h₂ : a + D + R ≤ N) (y : ℝ) :
    Local N fun ω ↦ ∃ t : Fin N, (#(missed N Q R n a D ω t) : ℝ) ≤ y := fun ω ω' h ↦ by
  refine propext (exists_congr fun t ↦ ?_)
  have : missed N Q R n a D ω t = missed N Q R n a D ω' t := filter_congr fun i _ ↦ by
    refine and_congr_right fun h₃ ↦ and_congr_right fun h₄ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
    · exact iff_of_eq (local_rich (x := i) (by omega) (by omega) ω ω' h)
    · rw [h]
  rw [this]

/-- The probability that a point is defective does not depend on the point. -/
theorem real_defective (K : ℕ → ℝ≥0) (R n M x : ℕ) :
    (lineLaw K).real (Defective R n M x) = (lineLaw K).real (Defective R n M 0) := by
  have hm : MeasurableSet (Defective R n M 0) := by
    have : Defective R n M 0 = Rich R n 0 ∩ {ω | (M : ℕ∞) ≤ (cluster ω (point 0)).encard}ᶜ := by
      ext ω
      simp [Defective]
    rw [this]
    exact (Renorm.measurableSet_rich R n 0).inter
      (OneDistance.measurableSet_le_encard M (point 0)).compl
  rw [← Renorm.real_seenFrom K x hm]
  congr 1
  ext ω
  have h₀ : point 0 + point x = point (x : ℤ) := by
    funext i
    simp [point]
  simp only [Defective, Set.mem_ofPred_eq, Renorm.seenFrom_mem_rich, zero_add,
    OneDistance.encard_seenFrom, h₀]

/-- There is no percolation at `β = 0`. -/
theorem pos_of_theta_pos (hθ : 0 < theta (β • J)) : 0 < β := by
  refine pos_iff_ne_zero.mpr fun h ↦ ?_
  have h₀ : β • J = (0 : ℝ≥0) • (0 : ℕ → ℝ≥0) := by rw [h, zero_smul, smul_zero]
  have hz : Summable (0 : ℕ → ℝ≥0) := summable_zero
  rw [h₀, theta_smul hz, Peapods.LongRange.Kernel.theta_eq_zero _ (by simp)] at hθ
  exact lt_irrefl _ hθ

/-! ### The number of digits -/

theorem digits_le (h : 2 ^ (l + m) ≤ k ^ b * 2 ^ l) :
    (m : ℝ) ≤ 2 * b * Real.log k := by
  rw [pow_add, mul_comm] at h
  have h₁ : 2 ^ m ≤ k ^ b := Nat.le_of_mul_le_mul_right h (by positivity)
  have h₂ : (2 : ℝ) ^ m ≤ (k : ℝ) ^ b := by exact_mod_cast h₁
  have h₃ := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow, Real.log_pow] at h₃
  have h₄ : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this ⊢
    linarith
  have h₅ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem le_digits (hk : 1 ≤ k) (h : k ^ b * 2 ^ l ≤ 2 * 2 ^ (l + m)) :
    k ^ b ≤ 2 * 2 ^ m ∧ b * Real.log k - 1 ≤ m := by
  have h₁ : k ^ b ≤ 2 * 2 ^ m := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : 0 < 2 ^ l)
    ring
  refine ⟨h₁, ?_⟩
  have h₂ : (k : ℝ) ^ b ≤ 2 ^ (m + 1) := by
    rw [pow_succ, mul_comm]
    exact_mod_cast h₁
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have h₃ := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow, Real.log_pow] at h₃
  have h₄ : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have h₅ : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
  have h₆ := mul_le_mul_of_nonneg_left h₄ h₅
  push_cast at h₃ h₆
  linarith

/-- The grid for given scales. -/
theorem exists_grid (h : GoodScales J β q b C₀ k s l d₀ e n M) (hk : 3 ≤ k) (hb : 2 ≤ b) :
    ∃ g : Grid, g.Q = 2 ^ q ∧ g.R = 2 ^ l / 4 ∧ g.n = n ∧ g.M = M ∧ g.L = 2 ^ l ∧ g.D₀ = 2 ^ d₀ ∧
      g.D = 2 ^ e ∧ g.N = 2 ^ s ∧ q + g.r = l ∧ l + g.m = d₀ ∧ d₀ + g.p = e := by
  have hql : q < l := by
    refine (Nat.pow_lt_pow_iff_right one_lt_two).mp (lt_of_lt_of_le ?_ h.window_ge)
    have : 0 < 2 ^ q := by positivity
    nlinarith
  obtain ⟨hld, hD₀, -⟩ := h.short_lt
  have hde := h.long_lt.1
  have hes := h.long_le
  have hm : l + 2 ≤ d₀ := by
    by_contra hno
    have hd : d₀ = l + 1 := by omega
    have h₁ : 9 ≤ k ^ b := calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
      _ ≤ k ^ b := Nat.pow_le_pow_right (by omega) hb
    have h₂ := Nat.mul_le_mul_right (2 ^ l) h₁
    rw [hd, pow_succ] at hD₀
    have : 0 < 2 ^ l := by positivity
    omega
  have e₁ : 2 ^ q * 2 ^ (l - q) = 2 ^ l := by rw [← pow_add, Nat.add_sub_cancel' hql.le]
  have e₂ : 2 ^ l * 2 ^ (d₀ - l) = 2 ^ d₀ := by rw [← pow_add, Nat.add_sub_cancel' hld.le]
  have e₃ : 2 ^ d₀ * 2 ^ (e - d₀) = 2 ^ e := by rw [← pow_add, Nat.add_sub_cancel' hde.le]
  have e₄ : 2 ^ e * 2 ^ (s - e) = 2 ^ s := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  let g : Grid :=
    { Q := 2 ^ q, r := l - q, m := d₀ - l, p := e - d₀, G := 2 ^ (s - e), R := 2 ^ l / 4, n := n
      M := M, hQ := by positivity, hr := by omega, hm := by omega, hp := by omega
      hG := (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ s - e)).trans' (by norm_num)
      hR := by rw [e₁]; exact Nat.mul_div_le _ _ }
  have hL : g.L = 2 ^ l := e₁
  have hD₀ : g.D₀ = 2 ^ d₀ := by
    change g.L * 2 ^ (d₀ - l) = _
    rw [hL, e₂]
  have hD : g.D = 2 ^ e := by
    change g.D₀ * 2 ^ (e - d₀) = _
    rw [hD₀, e₃]
  have hN : g.N = 2 ^ s := by
    change g.D * 2 ^ (s - e) = _
    rw [hD, e₄]
  exact ⟨g, rfl, rfl, rfl, rfl, hL, hD₀, hD, hN, Nat.add_sub_cancel' hql.le,
    Nat.add_sub_cancel' hld.le, Nat.add_sub_cancel' hde.le⟩

/-- The bounds for the numbers of digits. -/
theorem digit_bounds (h : GoodScales J β q b C₀ k s l d₀ e n M) (hk : 2 ≤ k) (hb : 2 ≤ b)
    {r m p : ℕ} (hr : q + r = l) (hm : l + m = d₀) (hp : d₀ + p = e) :
    (r : ℝ) ≤ k ∧ (m : ℝ) ≤ 2 * b * Real.log k ∧ (p : ℝ) ≤ 2 * b * Real.log k ∧
      b * Real.log k - 1 ≤ m ∧ (k : ℝ) ≤ 2 ^ m := by
  obtain ⟨-, hs₁, hs₂⟩ := h.short_lt
  obtain ⟨-, -, hl₂⟩ := h.long_lt
  rw [← hm] at hs₁ hs₂
  rw [← hp] at hl₂
  obtain ⟨hpow, hmb⟩ := le_digits (by omega) hs₁
  have hrk : r ≤ k := by
    have h₁ := h.le
    have h₂ := h.long_le
    omega
  have hkm : k ≤ 2 ^ m := by
    have h₁ : k * 2 ≤ k ^ b := calc
      k * 2 ≤ k * k := Nat.mul_le_mul_left k hk
      _ = k ^ 2 := (sq k).symm
      _ ≤ k ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  exact ⟨Nat.cast_le.mpr hrk, digits_le hs₂, digits_le hl₂, hmb,
    by exact_mod_cast hkm⟩

/-- The probability that a column fails is of order `1 / k`. -/
theorem exp_digits_le {c C m k b : ℝ} (hc : 0 < c) (hC : 0 < C) (hk : 1 ≤ k) (hcb : 1 ≤ c * b)
    (h : b * Real.log k - 1 ≤ m) : C * Real.exp (-(c * m)) ≤ C * Real.exp c / k := by
  have hk₀ : 0 < k := by linarith
  have h₁ : -(c * m) ≤ c + -Real.log k := by
    have h₂ := mul_le_mul_of_nonneg_left h hc.le
    have h₃ := mul_le_mul_of_nonneg_right hcb (Real.log_nonneg hk)
    linarith
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) hC.le).trans_eq ?_
  rw [Real.exp_add, Real.exp_neg, Real.exp_log hk₀]
  ring

/-! ### The first block -/

/-- A long block with an anchor, from the bound for the columns. -/
theorem exists_interval_of_columns (g : Grid) {K : ℕ → ℝ≥0} {δ C A s₁ s₂ : ℝ} (hϑ : 0 < g.rich K)
    (hδ : 0 < δ) (hδ₁ : 4096 * δ ≤ g.rich K ^ 2) (hC : 0 < C) (hC' : C / g.m ≤ δ)
    (hA : ∑ w ∈ range g.W, ∑ u, (lineLaw K).real
      (Anchors.Good g.N g.R g.n g.M (g.col u w) (C * 2 ^ g.m / g.m))ᶜ ≤ g.W * 2 ^ g.r * A)
    (hs₁ : ∀ i < g.r, splitDensity K g.N g.R g.n g.M (g.Q * 2 ^ i) ≤ s₁)
    (hs₂ : ∀ i < g.p, splitDensity K g.N g.R g.n g.M (g.D₀ * 2 ^ i) ≤ s₂) :
    ∃ c, 1 ≤ c ∧ c + 2 ≤ g.G ∧ 1 - 2 * (4 * √g.p / δ * (4 * √g.r / δ * (A + g.r *
        (Real.exp (-(g.rich K ^ 2 / 8 * 2 ^ g.m)) + 16 * g.Q * s₁ / g.rich K ^ 2)) + g.p *
          (2 * Real.exp (-(g.rich K ^ 2 / 8 * 2 ^ g.m)) + 32 * g.Q * s₂ / g.rich K ^ 2))) ≤
      (lineLaw K).real {ω | ∃ t : Fin g.N,
        (#(missed g.N g.Q g.R g.n (g.D * c) g.D ω t) : ℝ) ≤
          5 * δ * (2 ^ g.r * 2 ^ g.m * 2 ^ g.p)} := by
  have hϑ₁ : g.rich K ^ 2 ≤ 1 := pow_le_one₀ hϑ.le measureReal_le_one
  have hT : (0 : ℝ) < 2 ^ g.m := by positivity
  have hb : C * 2 ^ g.m / g.m ≤ δ * 2 ^ g.m := by
    rw [mul_div_right_comm]
    gcongr
  have hb₂ : 2 * (C * 2 ^ g.m / g.m) ≤ g.rich K ^ 2 / 16 * 2 ^ g.m := by
    have := mul_le_mul_of_nonneg_right hδ₁ hT.le
    have : 0 < δ * 2 ^ g.m := by positivity
    linarith
  exact g.exists_interval (g.sum_interval_le hϑ hδ (by linarith) (by linarith) hs₂
    (g.sum_block_le hϑ hδ (by linarith) (by positivity) hb hb₂ hs₁ hA))

/-- The event of the first block, in terms of the given scales. -/
theorem exists_block_of_grid {g : Grid} {K : ℕ → ℝ≥0} {y δ : ℝ} (hQ : g.Q = 2 ^ q)
    (hR : g.R = 2 ^ l / 4) (hn : g.n = n) (hD : g.D = 2 ^ e) (hN : g.N = 2 ^ s) (hr : q + g.r = l)
    (hm : l + g.m = d₀) (hp : d₀ + g.p = e) (h : ∃ c, 1 ≤ c ∧ c + 2 ≤ g.G ∧ y ≤
      (lineLaw K).real {ω | ∃ t : Fin g.N, (#(missed g.N g.Q g.R g.n (g.D * c) g.D ω t) : ℝ) ≤
        5 * δ * (2 ^ g.r * 2 ^ g.m * 2 ^ g.p)}) :
    ∃ a, 2 ^ l / 4 ≤ a ∧ a + 2 ^ e + 2 ^ l / 4 ≤ 2 ^ s ∧ y ≤ (lineLaw K).real {ω | ∃ t,
      (#(missed (2 ^ s) (2 ^ q) (2 ^ l / 4) n a (2 ^ e) ω t) : ℝ) ≤
        5 * δ * (2 ^ e / 2 ^ q)} := by
  obtain ⟨c, hc₁, hc₂, h⟩ := h
  have hT : 5 * δ * (2 ^ g.r * 2 ^ g.m * 2 ^ g.p) = 5 * δ * ((2 : ℝ) ^ e / 2 ^ q) := by
    have : (2 : ℝ) ^ e = 2 ^ q * (2 ^ g.r * 2 ^ g.m * 2 ^ g.p) := by
      rw [← hp, ← hm, ← hr]
      ring
    rw [this, mul_div_cancel_left₀ _ (by positivity)]
  rw [hT, hN, hQ, hR, hn, hD] at h
  have hle : 2 ^ l / 4 ≤ 2 ^ e := (Nat.div_le_self _ _).trans
    (Nat.pow_le_pow_right two_pos (by omega))
  refine ⟨2 ^ e * c, hle.trans (Nat.le_mul_of_pos_right _ hc₁), ?_, h⟩
  have h₅ := Nat.mul_le_mul_left g.D hc₂
  change _ ≤ g.N at h₅
  rw [hN, hD, mul_add] at h₅
  omega

/-- **The first block.** For good scales with large `k`, some interval of length `2^e`, not too
close to the ends of `{1, …, 2^s}`, has almost all its rich multiples of `2^q` in one cluster, with
probability greater than `1 - (log k)^(-1/3)`. -/
theorem exists_first_block {θ₀ : ℝ} (hθ₀ : 0 < θ₀) : ∃ b₀ : ℕ,
    ∀ (J : ℕ → ℝ≥0) (β : ℝ≥0) (q b : ℕ) (C₀ : ℝ), b₀ ≤ b → θ₀ ≤ theta (β • J) → 0 ≤ C₀ →
      2 ≤ b ∧ ∀ᶠ k : ℕ in atTop, ∀ s l d₀ e n M, GoodScales J β q b C₀ k s l d₀ e n M →
        θ₀ / 2 ≤ (lineLaw (β • J)).real (Rich (2 ^ l / 4) n 0) ∧
          ∃ a, 2 ^ l / 4 ≤ a ∧ a + 2 ^ e + 2 ^ l / 4 ≤ 2 ^ s ∧
            1 - Real.log k ^ (-(1 / 3) : ℝ) < (lineLaw (β • J)).real {ω | ∃ t,
              (#(missed (2 ^ s) (2 ^ q) (2 ^ l / 4) n a (2 ^ e) ω t) : ℝ) ≤
                5 * (θ₀ ^ 2 / 2 ^ 14) * (2 ^ e / 2 ^ q)} := by
  obtain ⟨c, C, hc, hC, hcol⟩ := Grid.sum_col_le (half_pos hθ₀)
  refine ⟨max 2 ⌈1 / c⌉₊, fun J β q b C₀ hb hθ hC₀ ↦ ?_⟩
  have hb₂ : 2 ≤ b := (le_max_left _ _).trans hb
  have hcb : 1 ≤ c * b := by
    have h₁ : 1 / c ≤ b := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hb))
    rwa [div_le_iff₀' hc] at h₁
  refine ⟨hb₂, ?_⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = θ₀ ^ 2 / 2 ^ 14 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hlog : Tendsto (fun k : ℕ ↦ Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ErrorBounds.eventually_lt (κ := θ₀ ^ 2 / 32) (Q := 2 ^ q) (δ := δ) (Λ := 2 * b)
      (C₀ := C₀) (c' := C * Real.exp c) (τ := 4 / θ₀ ^ 2) (by positivity) (by positivity) hδ
      (by positivity) hC₀ (by positivity) (by positivity),
    eventually_ge_atTop 3, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / θ₀),
    hlog.eventually_ge_atTop (C / δ + 1)] with k hsmall hk₃ hkθ hkC s l d₀ e n M h
  obtain ⟨g, hQ, hR, hn, hM, hL, hD₀, hD, hN, hr, hm, hp⟩ := exists_grid h hk₃ hb₂
  obtain ⟨hrk, hmΛ, hpΛ, hmb, hkm⟩ := digit_bounds h (by omega) hb₂ hr hm hp
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hrich : θ₀ / 2 ≤ g.rich (β • J) := by
    have h₁ : 1 / (k : ℝ) ≤ θ₀ / 2 := by
      rw [div_le_iff₀ hθ₀] at hkθ
      rw [div_le_div_iff₀ hk₀ two_pos]
      linarith
    rw [Grid.rich, hR, hn]
    linarith [h.rich]
  refine ⟨by rwa [Grid.rich, hR, hn] at hrich, ?_⟩
  rw [← hδdef]
  have hϑ₀ : 0 < g.rich (β • J) := (half_pos hθ₀).trans_le hrich
  have hsq : θ₀ ^ 2 / 4 ≤ g.rich (β • J) ^ 2 := by
    have := pow_le_pow_left₀ (half_pos hθ₀).le hrich 2
    linarith
  have hδ₁ : 4096 * δ ≤ g.rich (β • J) ^ 2 := by
    rw [hδdef]
    linarith
  have hm₀ : (0 : ℝ) < g.m := Nat.cast_pos.mpr (by have := g.hm; omega)
  have hmC : C / g.m ≤ δ := by
    have : 0 ≤ C / δ := by positivity
    have h₁ : Real.log k ≤ b * Real.log k :=
      le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ b))
    have h₂ : C / δ ≤ g.m := by linarith
    rw [div_le_iff₀ hδ] at h₂
    rw [div_le_iff₀ hm₀]
    linarith
  have hE : Real.exp (-(g.rich (β • J) ^ 2 / 8 * 2 ^ g.m)) ≤ Real.exp (-(θ₀ ^ 2 / 32 * k)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have : θ₀ ^ 2 / 32 ≤ g.rich (β • J) ^ 2 / 8 := by linarith
    gcongr
  have hF := exp_digits_le hc hC (by exact_mod_cast (by omega : 1 ≤ k)) hcb hmb
  have hv : 1 / g.rich (β • J) ^ 2 ≤ 4 / θ₀ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsm := hsmall g.r g.m g.p _ _ _ (Nat.cast_nonneg _) hrk hm₀.le hmΛ (Nat.cast_nonneg _) hpΛ
    (Real.exp_pos _).le hE (by positivity) hF (pow_pos hϑ₀ 2) hv
  have hdef (x : ℕ) : (lineLaw (β • J)).real (Defective g.R g.n g.M x) ≤
      C₀ * Real.log k / k := by
    rw [real_defective, hR, hn, hM]
    exact h.defective
  have h₁ := hcol g hrich hdef (s₁ := 1 / (k : ℝ) ^ 4) fun i hi ↦ by
    rw [hN, hR, hn, hM, hL, ← pow_add]
    exact h.split_short _ (by omega) (by omega)
  have h₂ := exists_interval_of_columns g hϑ₀ hδ hδ₁ hC hmC h₁ (s₁ := 1 / (k : ℝ) ^ 4)
    (s₂ := C₀ / Real.log k ^ 2)
    (fun i hi ↦ by
      rw [hN, hR, hn, hM, hQ, ← pow_add]
      exact h.split_short _ (by omega) (by omega))
    (fun i hi ↦ by
      rw [hN, hR, hn, hM, hD₀, ← pow_add]
      exact h.split_long _ (by omega) (by omega))
  obtain ⟨a, ha₁, ha₂, h₃⟩ := exists_block_of_grid hQ hR hn hD hN hr hm hp h₂
  refine ⟨a, ha₁, ha₂, lt_of_lt_of_le (sub_lt_sub_left hsm 1) (le_trans (le_of_eq ?_) h₃)⟩
  rw [hQ]
  push_cast
  rfl

end Criterion

open Criterion

/-- **A criterion for percolation below `β`.** For `θ₀ > 0` there is a `b₀` such that the following
holds for all `b ≥ b₀`. If the density at `β J` is at least `θ₀` and there are good scales for
arbitrarily large `k`, then percolation occurs at `β' J` for some `β' < β`. -/
theorem exists_lt_theta_pos_of_goodScales {θ₀ : ℝ} (hθ₀ : 0 < θ₀) : ∃ b₀ : ℕ,
    ∀ (J : ℕ → ℝ≥0) (β : ℝ≥0) (q b : ℕ) (C₀ : ℝ), b₀ ≤ b → θ₀ ≤ theta (β • J) →
      (∃ᶠ k : ℕ in atTop, ∃ s l d₀ e n M, GoodScales J β q b C₀ k s l d₀ e n M) →
      ∃ β' < β, 0 < theta (β' • J) := by
  obtain ⟨b₀, hb₀⟩ := exists_first_block hθ₀
  refine ⟨b₀, fun J β q b C₀ hb hθ hfreq ↦ ?_⟩
  have hβ : 0 < β := pos_of_theta_pos (hθ₀.trans_le hθ)
  have hC₀ : 0 < C₀ := by
    obtain ⟨k, s, l, d₀, e, n, M, h⟩ := hfreq.exists
    have h₁ := h.coupling (max s 2) (le_max_left _ _)
    have h₂ : 0 < Real.log (max s 2 : ℕ) :=
      Real.log_pos (by exact_mod_cast (le_max_right s 2).trans_lt' one_lt_two)
    exact pos_of_mul_pos_left ((pow_pos h₂ 5).trans_le h₁) (by positivity)
  obtain ⟨hb₂, hev⟩ := hb₀ J β q b C₀ hb hθ hC₀.le
  obtain ⟨k₀, hk₀⟩ := theta_pos_of_block (c₀ := β / (2 * C₀)) (θ₀ := θ₀ / 3) (by positivity)
    (by positivity) q
  obtain ⟨k, ⟨s, l, d₀, e, n, M, h⟩, hblock, hkk₀, hk₂⟩ := (hfreq.and_eventually (hev.and
    ((eventually_ge_atTop k₀).and (eventually_ge_atTop 2)))).exists
  obtain ⟨hrich, a, ha₁, ha₂, hP⟩ := hblock s l d₀ e n M h
  obtain ⟨hld, hs₁, -⟩ := h.short_lt
  obtain ⟨hde, hl₁, -⟩ := h.long_lt
  have hes := h.long_le
  -- the first block at a smaller parameter
  have hc₁ := ((continuous_real_local J (local_missed (Q := 2 ^ q) (n := n) ha₁ ha₂
    (5 * (θ₀ ^ 2 / 2 ^ 14) * (2 ^ e / 2 ^ q)))).tendsto β).eventually_const_lt hP
  have hc₂ := ((continuous_real_see J (0 - (2 ^ l / 4 : ℕ)) (2 * (2 ^ l / 4) + 1) fun ξ ↦
    n ≤ size (interval (2 * (2 ^ l / 4) + 1)) (openBonds ξ) (center (2 ^ l / 4))).tendsto
      β).eventually_const_lt (u := θ₀ / 3) (lt_of_lt_of_le (by linarith) hrich)
  have hc₃ : ∀ᶠ β' in 𝓝 β, β / 2 < β' := eventually_gt_nhds (half_lt_self hβ)
  have : (𝓝[<] β).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hβ⟩
  have hc₄ : ∀ᶠ β' in 𝓝[<] β, β' < β := self_mem_nhdsWithin
  have hc₅ := (hc₁.and (hc₂.and hc₃)).filter_mono (nhdsWithin_le_nhds (s := Set.Iio β))
  obtain ⟨β', ⟨hP', hrich', hβ'⟩, hlt⟩ := (hc₅.and hc₄).exists
  have hrich' : θ₀ / 3 < (lineLaw (β' • J)).real (Rich (2 ^ l / 4) n 0) := hrich'
  refine ⟨β', hlt, hk₀ (β' • J) k s l e a n hkk₀ h.half_lt h.le ?_ (by omega) (by omega) ?_ ha₁ ha₂
    (fun j hj ↦ ?_) hrich'.le (hP'.le.trans (measureReal_mono ?_))⟩
  · refine (Nat.pow_le_pow_iff_right one_lt_two).mp (le_trans ?_ h.window_ge)
    exact Nat.le_mul_of_pos_left _ (by omega)
  · have h₁ : k ^ 2 ≤ k ^ b := Nat.pow_le_pow_right (by omega) hb₂
    have h₂ : k ^ b * 2 ^ l ≤ 2 * 2 ^ d₀ := hs₁
    have h₃ : 2 ^ d₀ ≤ k ^ b * 2 ^ d₀ := Nat.le_mul_of_pos_left _ (by positivity)
    have h₄ := Nat.mul_le_mul_right (2 ^ l) h₁
    omega
  · have h₁ := h.coupling j hj
    have h₂ : (β : ℝ) / 2 ≤ β' := by exact_mod_cast hβ'.le
    have h₃ : (0 : ℝ) ≤ 2 ^ j * J (2 ^ j) * (2 ^ e / 2 ^ s) := by positivity
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    calc β / (2 * C₀) * Real.log j ^ 5
        ≤ β / (2 * C₀) * (C₀ * (2 ^ j * J (2 ^ j) * (2 ^ e / 2 ^ s))) := by gcongr
      _ = β / 2 * (2 ^ j * J (2 ^ j) * (2 ^ e / 2 ^ s)) := by field_simp
      _ ≤ β' * (2 ^ j * J (2 ^ j) * (2 ^ e / 2 ^ s)) := by gcongr
      _ = _ := by ring
  · rintro ω ⟨t, ht⟩
    refine ⟨t, ht.trans ?_⟩
    have h₁ : (θ₀ / 3) ^ 2 ≤ (lineLaw (β' • J)).real (Rich (2 ^ l / 4) n 0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrich'.le 2
    have h₂ : 5 * (θ₀ ^ 2 / 2 ^ 14) ≤
        (lineLaw (β' • J)).real (Rich (2 ^ l / 4) n 0) ^ 2 / 256 := by
      have : 0 < θ₀ ^ 2 := by positivity
      linarith
    calc 5 * (θ₀ ^ 2 / 2 ^ 14) * (2 ^ e / 2 ^ q)
        ≤ (lineLaw (β' • J)).real (Rich (2 ^ l / 4) n 0) ^ 2 / 256 * (2 ^ e / 2 ^ q) := by gcongr
      _ = _ := by ring

end StatMech.Excess
