module

public import StatMech.Percolation.JumpCriterion.Growth
public import StatMech.Percolation.JumpCriterion.Recursion
public import StatMech.Percolation.PowersOfTwo.Criterion
public import StatMech.Percolation.PowersOfTwo.ScaleBounds
public import StatMech.Percolation.PowersOfTwo.ScaleSelection
public import StatMech.Percolation.PowersOfTwo.Window

/-!
# Good scales for couplings at the powers of two

Let `2^j J(2^j) ≥ α j^c` for large `j`, and let `k` be large with `Φ(2^k) ≤ k^(1 + c) / α`. The
numbers `2^u` and `2^v` are the largest powers of two that are at most `k^b` and `k^(3 c / 4)`. For
`s` in `(k / 2, k]` the scales are `D = 2^(s - v)`, `D₀ = D / 2^u` and `L = D₀ / 2^u`, with the
sizes `n = L / 2^u` and `M = D`. For one of these `s` the scales are good.

* `Choice`: the numbers `u`, `v`, `l` and what is known about them.
* `eventually_goodScales`: the scales are good.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess.DyadicScales
open ScaleSelection ScaleBounds
open Jump (crossing_mono crossing_nonneg)

variable {J : ℕ → ℝ≥0} {β : ℝ≥0} {α c : ℝ} {q b k u v l i : ℕ}

/-! ### The exponents -/

theorem eventually_exponents (hc : 0 < c) (hb : 4 * c + 17 ≤ b) : ∀ᶠ k : ℕ in atTop, ∃ u v : ℕ,
    1 ≤ u ∧ 2 ≤ v ∧ v ≤ u ∧ 2 ^ u ≤ k ^ b ∧ k ^ b ≤ 2 * 2 ^ u ∧
      (2 : ℝ) ^ v ≤ ((k : ℝ) ^ (c / 4)) ^ 3 ∧ ((k : ℝ) ^ (c / 4)) ^ 3 ≤ 2 * 2 ^ v ∧
        (u : ℝ) ≤ 2 * b * Real.log k ∧ 4 * (4 * u + 3) ≤ k := by
  have hlog : Tendsto (fun k : ℕ ↦ Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hG : ∀ᶠ k : ℕ in atTop, 4 ≤ (k : ℝ) ^ (c / 4) :=
    ((_root_.tendsto_rpow_atTop (by positivity : 0 < c / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  filter_upwards [hG, eventually_log_pow_le (32 * b + 12) 1 one_pos, hlog.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with k hG hk hx hk₂
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  set G := (k : ℝ) ^ (c / 4) with hGdef
  have hb₁ : 1 ≤ b := by
    have : (1 : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hkb : k ^ b ≠ 0 := by positivity
  have hG₃ : 4 ≤ G ^ 3 := by nlinarith [sq_nonneg (G - 1)]
  have hfl : 4 ≤ ⌊G ^ 3⌋₊ := Nat.le_floor (by exact_mod_cast hG₃)
  have hGb : G ^ 3 ≤ (k : ℝ) ^ b := by
    rw [hGdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (k : ℝ) b]
    refine Real.rpow_le_rpow_of_exponent_le hk₁ ?_
    push_cast
    linarith
  have hu₁ := Nat.pow_log_le_self 2 hkb
  have hu₂ := Nat.lt_pow_succ_log_self one_lt_two (k ^ b)
  have hv₁ := Nat.pow_log_le_self 2 (by omega : ⌊G ^ 3⌋₊ ≠ 0)
  have hv₂ := Nat.lt_pow_succ_log_self one_lt_two ⌊G ^ 3⌋₊
  have hu₃ : (Nat.log 2 (k ^ b) : ℝ) ≤ 2 * b * Real.log k :=
    Criterion.digits_le (l := 0) (by simpa using hu₁)
  refine ⟨Nat.log 2 (k ^ b), Nat.log 2 ⌊G ^ 3⌋₊, ?_, ?_, ?_, hu₁, ?_, ?_, ?_, hu₃, ?_⟩
  · refine Nat.le_log_of_pow_le one_lt_two ?_
    calc 2 ^ 1 ≤ k ^ 1 := by simpa using hk₂
      _ ≤ k ^ b := Nat.pow_le_pow_right (by omega) hb₁
  · exact Nat.le_log_of_pow_le one_lt_two (by simpa using hfl)
  · exact Nat.log_mono_right (Nat.floor_le_of_le (by exact_mod_cast hGb))
  · rw [pow_succ] at hu₂
    omega
  · exact le_trans (by exact_mod_cast hv₁) (Nat.floor_le (by positivity))
  · have h₁ : G ^ 3 < ⌊G ^ 3⌋₊ + 1 := Nat.lt_floor_add_one _
    have h₂ : ((⌊G ^ 3⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 ⌊G ^ 3⌋₊ + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hv₂
    push_cast at h₂
    rw [pow_succ (2 : ℝ)] at h₂
    linarith
  · rw [Real.rpow_one, pow_one] at hk
    have h₁ : (4 * (4 * Nat.log 2 (k ^ b) + 3) : ℝ) ≤ k := by nlinarith
    exact_mod_cast h₁

/-- What is known about the numbers `u`, `v`, `l` and `s = l + 2 u + v` for one `k`. -/
structure Choice (J : ℕ → ℝ≥0) (β : ℝ≥0) (α c : ℝ) (b k u v l : ℕ) : Prop where
  hu : 1 ≤ u
  hv : 2 ≤ v
  hvu : v ≤ u
  hu₁ : 2 ^ u ≤ k ^ b
  hu₂ : k ^ b ≤ 2 * 2 ^ u
  hv₁ : (2 : ℝ) ^ v ≤ ((k : ℝ) ^ (c / 4)) ^ 3
  hv₂ : ((k : ℝ) ^ (c / 4)) ^ 3 ≤ 2 * 2 ^ v
  hu₃ : (u : ℝ) ≤ 2 * b * Real.log k
  hk : 4 * (4 * u + 3) ≤ k
  hs : k < 2 * (l + 2 * u + v)
  hsk : l + 2 * u + v ≤ k
  hinc : deficit (β • J) (2 ^ (l + 2 * u + v)) - deficit (β • J) (2 ^ (l + 2 * u + v - (u + 1))) ≤
    4 * (u + 1) * (β / α * (k : ℝ) ^ c)
  hprob : (lineLaw (β • J)).real (Big (l - u) \ Big (l + 2 * u)) ≤ 12 * u / k

theorem exists_choice (hJ : Summable J) (hβ : 0 < β) (hα : 0 < α)
    (hΦ : crossing J (2 ^ k) ≤ (k : ℝ) ^ (1 + c) / α)
    (h : 1 ≤ u ∧ 2 ≤ v ∧ v ≤ u ∧ 2 ^ u ≤ k ^ b ∧ k ^ b ≤ 2 * 2 ^ u ∧
      (2 : ℝ) ^ v ≤ ((k : ℝ) ^ (c / 4)) ^ 3 ∧ ((k : ℝ) ^ (c / 4)) ^ 3 ≤ 2 * 2 ^ v ∧
        (u : ℝ) ≤ 2 * b * Real.log k ∧ 4 * (4 * u + 3) ≤ k) :
    ∃ l, Choice J β α c b k u v l := by
  obtain ⟨hu, hv, hvu, hu₁, hu₂, hv₁, hv₂, hu₃, hk⟩ := h
  have hK : Summable (β • J) := hJ.const_smul β
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hβ₀ : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  have hdef : deficit (β • J) (2 ^ k) ≤ β / α * (k : ℝ) ^ (1 + c) := by
    refine (deficit_le hK _).trans ?_
    change crossing (β • J) (2 ^ k) ≤ _
    rw [crossing_smul]
    refine (mul_le_mul_of_nonneg_left hΦ hβ₀.le).trans_eq ?_
    ring
  obtain ⟨s, hs, hsk, hinc, hprob⟩ := exists_scale hK (by omega) (by positivity) hdef
    (Nat.succ_pos u) (by omega : 0 < 3 * u) v
  obtain ⟨l, rfl⟩ : ∃ l, s = l + 2 * u + v := ⟨s - 2 * u - v, by omega⟩
  rw [Nat.add_sub_cancel, show l + 2 * u - 3 * u = l - u by omega] at hprob
  refine ⟨l, hu, hv, hvu, hu₁, hu₂, hv₁, hv₂, hu₃, hk, hs, hsk, hinc.trans_eq ?_,
    hprob.trans_eq ?_⟩
  · rw [Real.rpow_add hk₀, Real.rpow_one]
    push_cast
    field_simp
  · push_cast
    ring

/-! ### The conditions -/

namespace Choice

variable (h : Choice J β α c b k u v l)
include h

theorem le_four_mul : k ≤ 4 * l := by
  have := h.hk
  have := h.hs
  have := h.hvu
  omega

theorem u_le : u ≤ l := by
  have := h.hk
  have := h.le_four_mul
  omega

theorem k_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := h.hk; omega)

theorem pow_four : ((k : ℝ) ^ (c / 4)) ^ 4 = (k : ℝ) ^ c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.k_pos.le]
  congr 1
  push_cast
  ring

theorem step_le : ((2 ^ (l + 2 * u + v - (u + 1)) : ℕ) : ℝ) / (2 ^ (l + 2 * u + v) : ℕ) ≤
    1 / (k : ℝ) ^ b := by
  have hu := h.hu
  have e : l + 2 * u + v = l + 2 * u + v - (u + 1) + (u + 1) := by omega
  have h₁ : (k : ℝ) ^ b ≤ 2 ^ (u + 1) := by
    rw [pow_succ, mul_comm]
    exact_mod_cast h.hu₂
  have h₂ := h.k_pos
  conv_lhs => rw [e, Nat.add_sub_cancel]
  push_cast
  rw [pow_add, div_mul_cancel_left₀ (by positivity), ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h₁

omit h in
/-- `d K d ≥ β α i^c` for `d = 2^i`. -/
theorem le_rate (hq : ∀ j ≥ q, α * (j : ℝ) ^ c ≤ 2 ^ j * J (2 ^ j)) (hi : q ≤ i) :
    β * α * (i : ℝ) ^ c ≤ ((2 ^ i : ℕ) : ℝ) * ((β • J) (2 ^ i) : ℝ≥0) := by
  have h₁ := mul_le_mul_of_nonneg_left (hq i hi) (NNReal.coe_nonneg β)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  push_cast
  linarith

/-- The density of split pairs at long distances. -/
theorem split_long (hJ : Summable J) (hβ : 0 < β) (hα : 0 < α) (hc : 0 < c) (hb : 1 ≤ b)
    (hq : ∀ j ≥ q, α * (j : ℝ) ^ c ≤ 2 ^ j * J (2 ^ j)) (hql : q ≤ l) (hkl : (k : ℝ) ^ c ≤ 2 ^ l)
    (hx : 1 ≤ Real.log k)
    (hlarge : ∀ ε t : ℝ, ε ≤ 1 / k → t ≤ (2 * b + 1) * Real.log k →
      2 * (β * α / 4 ^ c) / (k : ℝ) ^ (c / 4) +
        11 * √(3 * (1 / (β * α / 4 ^ c) + 1) / (k : ℝ) ^ (c / 4)) + ε +
          16 * (β / α) / (β * α / 4 ^ c) * t / (k : ℝ) ^ (c / 4) ≤ 1 / Real.log k ^ 2)
    (hi : l + u ≤ i) (hi' : i < l + 2 * u) (R n : ℕ) :
    splitDensity (β • J) (2 ^ (l + 2 * u + v)) R n (2 ^ (l + 2 * u)) (2 ^ i) ≤
      1 / Real.log k ^ 2 := by
  have hk₀ := h.k_pos
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (by have := h.hk; omega : 1 ≤ k)
  have hβ₀ : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  have hv := h.hv
  set G := (k : ℝ) ^ (c / 4) with hG
  have hG₀ : 0 < G := Real.rpow_pos_of_pos hk₀ _
  have hG₁ : 1 ≤ G := Real.one_le_rpow hk₁ (by positivity)
  have hG₄ : G ^ 4 = (k : ℝ) ^ c := h.pow_four
  set κ := β * α / 4 ^ c with hκ
  have hκ₀ : 0 < κ := by positivity
  have h₁ : κ * G ^ 4 ≤ ((2 ^ i : ℕ) : ℝ) * ((β • J) (2 ^ i) : ℝ≥0) := by
    refine le_trans ?_ (le_rate hq (by omega))
    have h₂ : (k : ℝ) / 4 ≤ i := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by have := h.le_four_mul; omega : k ≤ i * 4)
    have h₃ := Real.rpow_le_rpow (by positivity) h₂ hc.le
    rw [Real.div_rpow hk₀.le (by norm_num)] at h₃
    have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ β * α)
    rw [hG₄, hκ]
    refine le_trans (le_of_eq ?_) h₄
    ring
  have h₂ : G ^ 4 ≤ ((2 ^ i : ℕ) : ℝ) := by
    rw [hG₄]
    push_cast
    exact hkl.trans (pow_le_pow_right₀ one_le_two (by omega))
  have h₃ : ((2 ^ i : ℕ) : ℝ) / (2 ^ (l + 2 * u + v) : ℕ) ≤ 2 / G ^ 3 := by
    have h₄ : ((2 : ℝ) ^ i) ≤ 2 ^ (l + 2 * u) := pow_le_pow_right₀ one_le_two hi'.le
    push_cast
    rw [pow_add _ (l + 2 * u) v, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2 : ℝ) ^ i * G ^ 3 ≤ 2 ^ (l + 2 * u) * (2 * 2 ^ v) := by
          have := h.hv₂
          gcongr
      _ = _ := by ring
  have h₅ : 1 / (k : ℝ) ^ b ≤ 1 / k :=
    one_div_le_one_div_of_le hk₀ (le_self_pow₀ hk₁ (by omega))
  have h₆ := split_long_le (R := R) (n := n) (hJ.const_smul β) (by positivity : 0 < 2 ^ i)
    (Nat.pow_lt_pow_right one_lt_two (by omega : i < l + 2 * u + v))
    (Nat.pow_le_pow_right two_pos hi'.le)
    (Nat.pow_le_pow_right two_pos (Nat.sub_le (l + 2 * u + v) (u + 1))) hG₁ hκ₀ h₁ h₂ h₃ h.step_le
    h.hinc
  have h₇ := hlarge (1 / (k : ℝ) ^ b) (u + 1) h₅ (by
    have := h.hu₃
    linarith)
  refine (h₆.trans_eq ?_).trans h₇
  rw [← hG₄]
  field_simp
  ring

/-- The density of split pairs at short distances. -/
theorem split_short (hJ : Summable J) (hβ : 0 < β) (hα : 0 < α) (hc : 0 < c) (hb : 4 * c + 17 ≤ b)
    (hq : ∀ j ≥ q, α * (j : ℝ) ^ c ≤ 2 ^ j * J (2 ^ j)) (hq₁ : 1 ≤ q) (hx : 1 ≤ Real.log k)
    (hkκ : 2 / (β * α) ≤ k)
    (hlarge : ∀ H ε t : ℝ, (k : ℝ) ^ (c + 17 / 4) ≤ H → ε ≤ 1 / (k : ℝ) ^ 5 →
      t ≤ (2 * b + 1) * Real.log k → (4 + 11 * √(3 * (1 / (β * α) + 1))) / H + ε +
        8 * (β / α) * t * (k : ℝ) ^ c / H ≤ 1 / (k : ℝ) ^ 4)
    (hi : q ≤ i) (hi' : i < l + u) (R n : ℕ) :
    splitDensity (β • J) (2 ^ (l + 2 * u + v)) R n (2 ^ (l + 2 * u)) (2 ^ i) ≤
      1 / (k : ℝ) ^ 4 := by
  have hk₀ := h.k_pos
  have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast (by have := h.hk; omega : 2 ≤ k)
  have hk₁ : (1 : ℝ) ≤ k := by linarith
  have hβ₀ : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  have hb₁₇ : 17 ≤ b := by
    have : (17 : ℝ) ≤ b := by linarith
    exact_mod_cast this
  set H := (k : ℝ) ^ ((b : ℝ) / 4) with hH
  have hkH : (k : ℝ) ≤ H := by
    have h₁ : (1 : ℝ) ≤ b / 4 := by linarith
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hk₁ h₁)
  have hH₁ : 1 ≤ H := hk₁.trans hkH
  have hH₄ : H ^ 4 = (k : ℝ) ^ b := by
    rw [hH, ← Real.rpow_natCast, ← Real.rpow_mul hk₀.le, ← Real.rpow_natCast (k : ℝ) b]
    congr 1
    push_cast
    ring
  have hu₂ : H ^ 4 ≤ 2 * 2 ^ u := by
    rw [hH₄]
    exact_mod_cast h.hu₂
  have hκ₀ : 0 < β * α := by positivity
  have h₁ : β * α ≤ ((2 ^ i : ℕ) : ℝ) * ((β • J) (2 ^ i) : ℝ≥0) := by
    refine le_trans ?_ (le_rate hq hi)
    exact le_mul_of_one_le_right hκ₀.le
      (Real.one_le_rpow (by exact_mod_cast hq₁.trans hi) hc.le)
  have h₂ : 2 ≤ β * α * H ^ 3 := by
    rw [div_le_iff₀' hκ₀] at hkκ
    have h₃ : (k : ℝ) ≤ H ^ 3 := hkH.trans (le_self_pow₀ hH₁ (by norm_num))
    exact hkκ.trans (mul_le_mul_of_nonneg_left h₃ hκ₀.le)
  have h₃ : (2 : ℝ) ^ (l + u) * H ^ 2 ≤ (2 ^ (l + 2 * u) : ℕ) := by
    have h₄ : H ^ 2 ≤ 2 ^ u := by
      have h₅ : 2 ≤ H ^ 2 := by nlinarith [hk₂.trans hkH]
      have h₆ := mul_le_mul_of_nonneg_right h₅ (sq_nonneg H)
      linarith
    push_cast
    rw [show l + 2 * u = l + u + u by ring, pow_add _ (l + u) u]
    gcongr
  have h₄ : (2 : ℝ) ^ (l + u) / (2 ^ (l + 2 * u + v) : ℕ) ≤ 2 / H ^ 4 := by
    push_cast
    rw [show l + 2 * u + v = l + u + u + v by ring, pow_add _ (l + u + u) v, pow_add _ (l + u) u,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h₅ : (1 : ℝ) ≤ 2 ^ v := one_le_pow₀ one_le_two
    calc (2 : ℝ) ^ (l + u) * H ^ 4 ≤ 2 ^ (l + u) * (2 * 2 ^ u * 2 ^ v) := by
          gcongr
          exact hu₂.trans (le_mul_of_one_le_right (by positivity) h₅)
      _ = _ := by ring
  have h₅ : 1 / (k : ℝ) ^ b ≤ 1 / (k : ℝ) ^ 5 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk₁ (by omega))
  have hv := h.hv
  have h₆ := split_short_le (R := R) (n := n) (D₀ := 2 ^ (l + u)) (hJ.const_smul β)
    (by positivity : 0 < 2 ^ i) (Nat.pow_lt_pow_right one_lt_two (by omega : i < l + 2 * u + v))
    (by push_cast; exact pow_le_pow_right₀ one_le_two hi'.le)
    (Nat.pow_le_pow_right two_pos (Nat.sub_le (l + 2 * u + v) (u + 1))) hH₁ hκ₀ h₂ h₃ h₁ h₄
    h.step_le h.hinc
  have h₇ := hlarge H (1 / (k : ℝ) ^ b) (u + 1)
    (Real.rpow_le_rpow_of_exponent_le hk₁ (by linarith)) h₅ (by
      have := h.hu₃
      linarith)
  refine (h₆.trans_eq ?_).trans h₇
  ring

/-- The probability that a point is rich. -/
theorem rich (hJ : Summable J) (hc : 0 < c) (hb : 4 * c + 17 ≤ b)
    (hΦ : crossing J (2 ^ k) ≤ (k : ℝ) ^ (1 + c) / α) (hkβ : 16 * (β / α) ≤ k) :
    theta (β • J) - 1 / k ≤ (lineLaw (β • J)).real (Rich (2 ^ l / 4) (2 ^ (l - u)) 0) := by
  have hk₀ := h.k_pos
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (by have := h.hk; omega : 1 ≤ k)
  have hl : 2 ≤ l := by
    have := h.hk
    have := h.le_four_mul
    omega
  have hlk : l - 2 ≤ k := by have := h.hsk; omega
  have hK : Summable (β • J) := hJ.const_smul β
  have hR : 2 ^ l / 4 = 2 ^ (l - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.pow_div hl two_pos]
  have h₁ := theta_sub_le_rich hK (R := 2 ^ l / 4) (by rw [hR]; positivity) (2 ^ (l - u))
  refine le_trans (sub_le_sub_left ?_ _) h₁
  have h₂ : crossing (β • J) (2 ^ l / 4) ≤ β / α * (k : ℝ) ^ (1 + c) := by
    refine (crossing_mono hK (hR.le.trans (Nat.pow_le_pow_right two_pos hlk))).trans ?_
    rw [crossing_smul]
    refine (mul_le_mul_of_nonneg_left hΦ (NNReal.coe_nonneg β)).trans_eq ?_
    ring
  have h₃ : (0 : ℝ) ≤ crossing (β • J) (2 ^ l / 4) := crossing_nonneg _ _
  have e₁ : ((2 ^ l / 4 : ℕ) : ℝ) = 2 ^ l / 4 := by
    rw [hR, Nat.cast_pow, Nat.cast_ofNat, pow_sub₀ _ two_ne_zero hl]
    norm_num
    ring
  have e₂ : ((2 ^ (l - u) : ℕ) : ℝ) = 2 ^ l / 2 ^ u := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_sub₀ _ two_ne_zero h.u_le]
    ring
  have h₄ : (k : ℝ) ^ b ≤ 2 * 2 ^ u := by exact_mod_cast h.hu₂
  have h₅ : 16 * (β / α) * (k : ℝ) ^ (1 + c) * k ≤ (k : ℝ) ^ b := by
    have e : (k : ℝ) * (k : ℝ) ^ (1 + c) * k = (k : ℝ) ^ (3 + c) := by
      rw [show 3 + c = 1 + (1 + c) + 1 by ring, Real.rpow_add hk₀ (1 + (1 + c)) 1,
        Real.rpow_add hk₀ 1 (1 + c), Real.rpow_one]
    calc 16 * (β / α) * (k : ℝ) ^ (1 + c) * k ≤ k * (k : ℝ) ^ (1 + c) * k := by gcongr
      _ = (k : ℝ) ^ (3 + c) := e
      _ ≤ (k : ℝ) ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le hk₁ (by linarith)
      _ = _ := Real.rpow_natCast _ _
  rw [e₁, e₂]
  have e₃ : 2 * (2 ^ l / 2 ^ u) * crossing (β • J) (2 ^ l / 4) / (2 ^ l / 4) =
      8 * crossing (β • J) (2 ^ l / 4) / (2 : ℝ) ^ u := by
    field_simp
    ring
  rw [e₃, div_le_div_iff₀ (by positivity) hk₀]
  have h₆ := mul_le_mul_of_nonneg_right h₂ hk₀.le
  linarith

end Choice

/-- The couplings at the later scales. -/
theorem coupling_le (hα : 0 < α) (hc : 0 < c)
    (hq : ∀ j ≥ q, α * (j : ℝ) ^ c ≤ 2 ^ j * J (2 ^ j)) : ∃ C : ℝ, ∀ k s v : ℕ, k < 2 * s → q ≤ s →
      (2 : ℝ) ^ v ≤ ((k : ℝ) ^ (c / 4)) ^ 3 → ∀ j ≥ s,
        Real.log j ^ 5 ≤ C * (2 ^ j * J (2 ^ j) * (1 / 2 ^ v)) := by
  refine ⟨(20 / c) ^ 5 * ((2 : ℝ) ^ (c / 4)) ^ 3 / α, fun k s v hk hqs hv j hj ↦ ?_⟩
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hj₀ : (0 : ℝ) < j := by linarith
  set Y := (j : ℝ) ^ (c / 4) with hY
  have hY₀ : 0 < Y := Real.rpow_pos_of_pos hj₀ _
  set Z := (2 : ℝ) ^ (c / 4) with hZ
  have hZ₀ : 0 < Z := by positivity
  have h₁ : Real.log j ^ 5 ≤ (20 / c) ^ 5 * Y := by
    have h₂ := Real.log_le_rpow_div hj₀.le (by positivity : 0 < c / 20)
    refine (pow_le_pow_left₀ (Real.log_nonneg hj₁) h₂ 5).trans_eq ?_
    rw [div_pow, ← Real.rpow_natCast ((j : ℝ) ^ (c / 20)), ← Real.rpow_mul hj₀.le,
      show c / 20 * (5 : ℕ) = c / 4 by push_cast; ring, ← hY]
    field_simp
  have h₂ : (2 : ℝ) ^ v ≤ Z ^ 3 * Y ^ 3 := by
    refine hv.trans ?_
    rw [← mul_pow, hZ, hY, ← Real.mul_rpow (by norm_num) hj₀.le]
    have : (k : ℝ) ≤ 2 * j := by exact_mod_cast (by omega : k ≤ 2 * j)
    gcongr
  have h₃ : α * Y ^ 4 ≤ 2 ^ j * J (2 ^ j) := by
    refine le_of_eq_of_le ?_ (hq j (hqs.trans hj))
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul hj₀.le]
    congr 2
    push_cast
    ring
  have h₄ : α * Y / Z ^ 3 ≤ 2 ^ j * J (2 ^ j) * (1 / 2 ^ v) := by
    calc α * Y / Z ^ 3 = α * Y ^ 4 * (1 / (Z ^ 3 * Y ^ 3)) := by field_simp
      _ ≤ _ := by gcongr
  calc Real.log j ^ 5 ≤ (20 / c) ^ 5 * Y := h₁
    _ = (20 / c) ^ 5 * Z ^ 3 / α * (α * Y / Z ^ 3) := by field_simp
    _ ≤ _ := by gcongr

/-- **The scales are good.** -/
theorem eventually_goodScales (hJ : Summable J) (hβ : 0 < β) (hα : 0 < α) (hc : 0 < c)
    (hb : 4 * c + 17 ≤ b) (hlow : ∀ᶠ j : ℕ in atTop, α * (j : ℝ) ^ c ≤ 2 ^ j * J (2 ^ j)) :
    ∃ (q : ℕ) (C₀ : ℝ), ∀ᶠ k : ℕ in atTop, crossing J (2 ^ k) ≤ (k : ℝ) ^ (1 + c) / α →
      ∃ s l d₀ e n M, GoodScales J β q b C₀ k s l d₀ e n M := by
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp hlow
  have hq : ∀ j ≥ q₀ + 1, α * (j : ℝ) ^ c ≤ 2 ^ j * J (2 ^ j) := fun j hj ↦ hq₀ j (by omega)
  obtain ⟨C₂, hC₂⟩ := coupling_le hα hc hq
  have hβ₀ : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  have hlog : Tendsto (fun k : ℕ ↦ Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨q₀ + 1, max C₂ (24 * b + 1), ?_⟩
  filter_upwards [eventually_exponents hc hb,
    eventually_long (2 * (β * α / 4 ^ c)) (3 * (1 / (β * α / 4 ^ c) + 1))
      (16 * (β / α) / (β * α / 4 ^ c)) (2 * b + 1) (by positivity) (by positivity : 0 < c / 4),
    eventually_short (4 + 11 * √(3 * (1 / (β * α) + 1))) (8 * (β / α)) (2 * b + 1) c
      (by positivity) hc.le,
    eventually_two_pow 1 c, eventually_two_pow (2 ^ (q₀ + 1)) 1, hlog.eventually_ge_atTop 1,
    hcast.eventually_ge_atTop (2 / (β * α)), hcast.eventually_ge_atTop (16 * (β / α)),
    eventually_ge_atTop (4 * (q₀ + 1))]
    with k hexp hlong hshort hkc hkq hx hkκ hkβ hkq₀ hΦ
  obtain ⟨u, v, hexp⟩ := hexp
  obtain ⟨l, h⟩ := exists_choice hJ hβ hα hΦ hexp
  have hkl := h.le_four_mul
  have hu := h.hu
  have hv := h.hv
  have hul := h.u_le
  have hk₀ := h.k_pos
  have hb₁ : 1 ≤ b := by
    have : (1 : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hC₁ : C₂ ≤ max C₂ (24 * b + 1) := le_max_left _ _
  have hC₃ : 24 * b + 1 ≤ max C₂ (24 * b + 1 : ℝ) := le_max_right _ _
  have hC₄ : 1 ≤ max C₂ (24 * b + 1 : ℝ) := le_trans (by
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith) hC₃
  have hpow (a : ℕ) : k ^ b * 2 ^ a ≤ 2 * 2 ^ (a + u) ∧ 2 ^ (a + u) ≤ k ^ b * 2 ^ a := by
    have h₁ := Nat.mul_le_mul_right (2 ^ a) h.hu₁
    have h₂ := Nat.mul_le_mul_right (2 ^ a) h.hu₂
    have h₃ : 2 ^ (a + u) = 2 ^ u * 2 ^ a := by rw [pow_add, mul_comm]
    rw [h₃]
    exact ⟨h₂.trans_eq (mul_assoc _ _ _), h₁⟩
  refine ⟨l + 2 * u + v, l, l + u, l + u + u, 2 ^ (l - u), 2 ^ (l + 2 * u), h.hs, h.hsk, by omega,
    ⟨by omega, hpow l⟩, ⟨by omega, hpow (l + u)⟩, ?_, ⟨by positivity,
      Nat.pow_le_pow_right two_pos (by omega)⟩, h.rich hJ hc hb hΦ hkβ, ?_, fun i hi hi' ↦ ?_,
    fun i hi hi' ↦ h.split_short hJ hβ hα hc hb hq (by omega) hx hkκ hshort hi hi' _ _,
    fun j hj ↦ ?_⟩
  · have h₁ := hkq l hkl
    rw [Real.rpow_one, mul_comm] at h₁
    exact_mod_cast h₁
  · refine (measureReal_mono (defective_subset _ _ _)).trans (h.hprob.trans ?_)
    refine div_le_div_of_nonneg_right ?_ hk₀.le
    have h₁ := h.hu₃
    have h₂ := mul_le_mul_of_nonneg_right hC₃ (by linarith : 0 ≤ Real.log k)
    linarith
  · refine (h.split_long hJ hβ hα hc hb₁ hq (by omega) (by simpa using hkc l hkl) hx hlong hi
      (by omega) _ _).trans ?_
    gcongr
  · have h₁ := hC₂ k (l + 2 * u + v) v h.hs (by omega) h.hv₁ j hj
    have h₂ : (2 : ℝ) ^ (l + u + u) / 2 ^ (l + 2 * u + v) = 1 / 2 ^ v := by
      rw [show l + 2 * u + v = l + u + u + v by ring, pow_add _ (l + u + u) v]
      field_simp
    rw [h₂]
    refine h₁.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity))

end StatMech.Excess.DyadicScales
