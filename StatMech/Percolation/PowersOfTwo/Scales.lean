module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The choice of the scales

The renormalization gives a recursion for the probability `π S` that a block of `2^S` points has a
large loss, and for its mean loss `ζ S`. From level `S` to level `S + r` the error consists of
`4^r π(S)²`, of a term that is polynomially small in `S` for `2^r ≤ (log S)²`, and of
`exp (-δ 2^r / 16)`. If `π S ≤ y³`, then the choice of `2^r` close to the minimum of `1 / y` and
`(log S)²` gives `π (S + r) ≤ y'³` with `y' = max (y / 2) (1 / √(S + r))`. The errors are summable
along these levels, so the mean loss stays small.

* `exists_step`: the choice of `r`.
* `exists_levels`: arbitrarily large levels with a small `π`.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.Excess.Renorm

/-- The probability that a level is spoiled, in terms of `π`. -/
def spoil (C c : ℝ) (S r : ℕ) (π : ℝ) : ℝ :=
  (2 ^ r) ^ 2 * π ^ 2 + 2 ^ r * (r * (C / S ^ 2 + Real.exp (-(c * Real.log S ^ 5 / 2 ^ r))))

/-- A power of two within a factor of two below a given number. -/
theorem exists_two_pow {W : ℝ} (hW : 1 ≤ W) : ∃ r : ℕ, (2 : ℝ) ^ r ≤ W ∧ W < 2 * 2 ^ r := by
  obtain ⟨r, h₁, h₂⟩ := exists_nat_pow_near hW one_lt_two
  exact ⟨r, h₁, by rwa [pow_succ, mul_comm] at h₂⟩

theorem eventually_pow_le_exp (A : ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, A * x ^ n ≤ Real.exp (b * x) := by
  have h := (Real.tendsto_exp_div_pow_atTop n).comp (tendsto_id.const_mul_atTop hb)
  filter_upwards [h.eventually_ge_atTop (A / b ^ n), eventually_gt_atTop 0] with x hx hx₀
  simp only [Function.comp, id_eq] at hx
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow] at hx
  have hbn : 0 < b ^ n := by positivity
  refine le_of_mul_le_mul_right ?_ hbn
  linarith

theorem sqrt_eq_exp {S : ℕ} (hS : 0 < S) : √(S : ℝ) = Real.exp (Real.log S / 2) := by
  rw [Real.exp_half, Real.exp_log (Nat.cast_pos.mpr hS)]

/-- The comparison term `1 / (2 √S)³` dominates `l⁴ exp (-2 l)` for `l = log S`. -/
theorem base_le {S : ℕ} {C l : ℝ} (hS : 0 < S) (hl : l = Real.log S)
    (h : 64 * (C + 1) * l ^ 4 ≤ Real.exp (1 / 2 * l)) :
    (C + 1) * l ^ 4 * Real.exp (-(2 * l)) ≤ (1 / (2 * √(S : ℝ))) ^ 3 / 8 := by
  have hz : (1 / (2 * √(S : ℝ))) ^ 3 = Real.exp (-(3 / 2 * l)) / 8 := by
    rw [sqrt_eq_exp hS, ← hl, div_pow, one_pow, mul_pow, ← Real.exp_nat_mul, Real.exp_neg]
    rw [show ((3 : ℕ) : ℝ) * (l / 2) = 3 / 2 * l by push_cast; ring]
    field_simp
    norm_num
  rw [hz, show -(2 * l) = -(3 / 2 * l) + -(1 / 2 * l) by ring, Real.exp_add]
  have h : (C + 1) * l ^ 4 * Real.exp (-(1 / 2 * l)) ≤ 1 / 64 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(3 / 2 * l))).le
  linarith

/-- The polynomially small term of a step, for `2^r ≤ l²` and `l = log S`. -/
theorem error_le {S r : ℕ} {C c l : ℝ} (hS : 0 < S) (hl : l = Real.log S) (hC : 0 ≤ C)
    (h₁ : 1 ≤ l) (h₃ : 2 ≤ c * l) (hr : (2 : ℝ) ^ r ≤ l ^ 2) :
    2 ^ r * (r * (C / S ^ 2 + Real.exp (-(c * l ^ 5 / 2 ^ r)))) ≤
      (C + 1) * l ^ 4 * Real.exp (-(2 * l)) := by
  have hR : (0 : ℝ) < 2 ^ r := by positivity
  have hrR : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have hl₀ : 0 < l := by linarith
  have h₇ : Real.exp (-(c * l ^ 5 / 2 ^ r)) ≤ Real.exp (-(2 * l)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [le_div_iff₀ hR]
    calc 2 * l * 2 ^ r ≤ 2 * l * l ^ 2 := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 2 * l ^ 3 := by ring
      _ ≤ c * l * l ^ 3 := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ ≤ c * l * l ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by norm_num)) (by linarith)
      _ = c * l ^ 5 := by ring
  have h₈ : C / (S : ℝ) ^ 2 = C * Real.exp (-(2 * l)) := by
    rw [hl, ← Real.exp_log (Nat.cast_pos.mpr hS : (0 : ℝ) < S), Real.log_exp, ← Real.exp_nat_mul,
      Real.exp_neg, div_eq_mul_inv]
    push_cast
    rfl
  have h₉ := hrR.trans hr
  calc 2 ^ r * (r * (C / S ^ 2 + Real.exp (-(c * l ^ 5 / 2 ^ r))))
      ≤ l ^ 2 * (l ^ 2 * (C * Real.exp (-(2 * l)) + Real.exp (-(2 * l)))) := by
        rw [h₈]
        gcongr
    _ = _ := by ring

/-- What `log S` has to satisfy at a large level. -/
def Late (δ C c l : ℝ) : Prop :=
  2 ≤ l ∧ 4 / δ ≤ l ∧ 2 ≤ c * l ∧ 64 ≤ δ * l ∧ 64 * (C + 1) * l ^ 4 ≤ Real.exp (1 / 2 * l)

theorem eventually_late {δ C c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, Late δ C c l := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (4 / δ), eventually_ge_atTop (2 / c),
    eventually_ge_atTop (64 / δ), eventually_pow_le_exp (64 * (C + 1)) 4 (b := 1 / 2) (by norm_num)]
    with l h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, (div_le_iff₀' hc).mp h₃, (div_le_iff₀' hδ).mp h₄, h₅⟩

/-- A step with a given size `2^r`. -/
theorem step_le {δ C c y : ℝ} {S r : ℕ} (hδ : 0 < δ) (hC : 0 ≤ C) (hS : 0 < S)
    (hL : Late δ C c (Real.log S)) (hy₀ : 0 < y) (hy : 1 / √S ≤ y) (hy32 : y ≤ 1 / 32)
    (hu : 32 * (1 / y) ^ 3 ≤ Real.exp (δ / 32 * (1 / y)))
    (hr₁ : (2 : ℝ) ^ r ≤ min (1 / y) (Real.log S ^ 2))
    (hr₂ : min (1 / y) (Real.log S ^ 2) < 2 * 2 ^ r) :
    spoil C c S r (y ^ 3) ≤ y ^ 3 ∧ spoil C c S r (y ^ 3) + Real.exp (-(δ / 16 * 2 ^ r)) ≤
      (max (y / 2) (1 / √(S + r : ℕ))) ^ 3 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hL
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log S := ⟨_, rfl⟩
  rw [← hl] at h₁ h₂ h₃ h₄ h₅ hr₁ hr₂
  have hsqrt : 0 < √(S : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hS)
  have hRy : (2 : ℝ) ^ r ≤ 1 / y := hr₁.trans (min_le_left _ _)
  have hRl : (2 : ℝ) ^ r ≤ l ^ 2 := hr₁.trans (min_le_right _ _)
  have hbase := base_le hS hl h₅
  have hE := (error_le (r := r) hS hl hC (by linarith) h₃ hRl).trans hbase
  have hl4 : 1 ≤ l ^ 4 := one_le_pow₀ (by linarith)
  have hsq : ((2 : ℝ) ^ r) ^ 2 * (y ^ 3) ^ 2 ≤ y ^ 3 / 32 := by
    have h : (2 : ℝ) ^ r * y ≤ 1 := by rwa [le_div_iff₀ hy₀] at hRy
    calc _ = (2 ^ r * y) ^ 2 * y * y ^ 3 := by ring
      _ ≤ 1 ^ 2 * (1 / 32) * y ^ 3 := by gcongr
      _ = _ := by ring
  have hzy : (1 / (2 * √(S : ℝ))) ^ 3 ≤ y ^ 3 := by
    have h : 1 / (2 * √(S : ℝ)) ≤ y := by
      refine le_trans (one_div_le_one_div_of_le hsqrt ?_) hy
      linarith
    gcongr
  have hrS : r ≤ S := by
    have h : (r : ℝ) ≤ S := by
      calc (r : ℝ) ≤ 2 ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
        _ ≤ l ^ 2 := hRl
        _ ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ 64 * (C + 1) * l ^ 4 := le_mul_of_one_le_left (by positivity) (by linarith)
        _ ≤ Real.exp (1 / 2 * l) := h₅
        _ ≤ Real.exp l := Real.exp_le_exp.mpr (by linarith)
        _ = S := by rw [hl, Real.exp_log (Nat.cast_pos.mpr hS)]
    exact_mod_cast h
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max (y / 2) (1 / √(S + r : ℕ)) := ⟨_, rfl⟩
  have hY₁ : y / 2 ≤ Y := hY ▸ le_max_left _ _
  have hY₂ : 1 / √((S + r : ℕ) : ℝ) ≤ Y := hY ▸ le_max_right _ _
  have hY₀ : 0 < Y := by linarith
  rw [← hY]
  have hYy : y ^ 3 / 8 ≤ Y ^ 3 := by
    calc y ^ 3 / 8 = (y / 2) ^ 3 := by ring
      _ ≤ Y ^ 3 := by gcongr
  have hYz : (1 / (2 * √(S : ℝ))) ^ 3 ≤ Y ^ 3 := by
    have h : √((S + r : ℕ) : ℝ) ≤ 2 * √(S : ℝ) := by
      rw [show (2 : ℝ) * √(S : ℝ) = √(4 * S) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      have : (r : ℝ) ≤ S := by exact_mod_cast hrS
      linarith
    have hpos : 0 < √((S + r : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have h' := (one_div_le_one_div_of_le hpos h).trans hY₂
    gcongr
  have hlast : Real.exp (-(δ / 16 * 2 ^ r)) ≤ Y ^ 3 / 4 := by
    rcases min_choice (1 / y) (l ^ 2) with hm | hm
    · rw [hm] at hr₂
      have h : δ / 32 * (1 / y) ≤ δ / 16 * 2 ^ r := by
        have := mul_le_mul_of_nonneg_left hr₂.le (by positivity : 0 ≤ δ / 32)
        linarith
      have h' : Real.exp (-(δ / 32 * (1 / y))) ≤ y ^ 3 / 32 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        refine le_trans (le_of_eq ?_) hu
        field_simp
      linarith [Real.exp_le_exp.mpr (neg_le_neg h)]
    · rw [hm] at hr₂
      have h : 2 * l ≤ δ / 16 * 2 ^ r := by
        have h₆ := mul_le_mul_of_nonneg_left hr₂.le (by positivity : 0 ≤ δ / 32)
        have h₇ := mul_le_mul_of_nonneg_right h₄ (by linarith : 0 ≤ l)
        linarith
      have h' : Real.exp (-(2 * l)) ≤ (C + 1) * l ^ 4 * Real.exp (-(2 * l)) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)
      have : 0 < Y ^ 3 := by positivity
      linarith [Real.exp_le_exp.mpr (neg_le_neg h)]
  have hy3 : 0 < y ^ 3 := by positivity
  have hY3 : 0 < Y ^ 3 := by positivity
  unfold spoil
  rw [← hl]
  constructor <;> linarith

/-- **One step.** The error of a step is at most `y³`, and with the last term at most `y'³`. -/
theorem exists_step {δ C c : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ (S₀ : ℕ) (y₀ : ℝ), 0 < S₀ ∧ 0 < y₀ ∧ y₀ ≤ 1 / 32 ∧ ∀ (S : ℕ) (y : ℝ), S₀ ≤ S → 1 / √S ≤ y →
      y ≤ y₀ → ∃ r : ℕ, 1 ≤ r ∧ 2 ≤ δ * 2 ^ r ∧ spoil C c S r (y ^ 3) ≤ y ^ 3 ∧
        spoil C c S r (y ^ 3) + Real.exp (-(δ / 16 * 2 ^ r)) ≤
          (max (y / 2) (1 / √(S + r : ℕ))) ^ 3 := by
  have hlog : Tendsto (fun S : ℕ ↦ Real.log S) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp ((hlog.eventually
    (eventually_late (C := C) hδ hc)).and (eventually_gt_atTop 0))
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp ((eventually_pow_le_exp 32 3
    (b := δ / 32) (by positivity)).and (eventually_ge_atTop (4 / δ)))
  refine ⟨S₀, 1 / max u₀ 32, (hS₀ S₀ le_rfl).2, by positivity,
    one_div_le_one_div_of_le (by norm_num) (le_max_right _ _), fun S y hS hy hy' ↦ ?_⟩
  obtain ⟨hL, hSpos⟩ := hS₀ S hS
  have hsqrt : 0 < √(S : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hSpos)
  have hy₀ : 0 < y := (by positivity : 0 < 1 / √(S : ℝ)).trans_le hy
  have hu : max u₀ 32 ≤ 1 / y := (le_one_div (by positivity) hy₀).mpr hy'
  obtain ⟨g₁, g₂⟩ := hu₀ _ ((le_max_left _ _).trans hu)
  have g₃ : 32 ≤ 1 / y := (le_max_right _ _).trans hu
  have hl2 : Real.log S ≤ Real.log S ^ 2 := by nlinarith [hL.1]
  have hW : 2 ≤ min (1 / y) (Real.log S ^ 2) := le_min (by linarith) (by linarith [hL.1])
  have hW' : 4 / δ ≤ min (1 / y) (Real.log S ^ 2) := le_min g₂ (hL.2.1.trans hl2)
  obtain ⟨r, hr₁, hr₂⟩ := exists_two_pow (W := min (1 / y) (Real.log S ^ 2)) (by linarith)
  refine ⟨r, ?_, ?_, step_le hδ hC hSpos hL hy₀ hy
    (hy'.trans (one_div_le_one_div_of_le (by norm_num) (le_max_right _ _))) g₁ hr₁ hr₂⟩
  · rcases Nat.eq_zero_or_pos r with rfl | h
    · rw [pow_zero, mul_one] at hr₂
      linarith
    · exact h
  · have := hW'.trans_lt hr₂
    rw [div_lt_iff₀ hδ] at this
    linarith

/-- The potential `1 / √S` pays for the errors that are polynomially small. -/
theorem one_div_sqrt_sub {S S' : ℕ} (hS : 0 < S) (h : S + 1 ≤ S') :
    (1 / √(S' : ℝ)) ^ 3 / 2 ≤ 1 / √(S : ℝ) - 1 / √(S' : ℝ) := by
  have hu : 0 < √(S : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hS)
  have hv : 0 < √(S' : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hu₂ : √(S : ℝ) ^ 2 = S := Real.sq_sqrt (Nat.cast_nonneg _)
  have hv₂ : √(S' : ℝ) ^ 2 = S' := Real.sq_sqrt (Nat.cast_nonneg _)
  have h' : (S : ℝ) + 1 ≤ S' := by exact_mod_cast h
  have huv : √(S : ℝ) ≤ √(S' : ℝ) := Real.sqrt_le_sqrt (by linarith)
  set u := √(S : ℝ)
  set v := √(S' : ℝ)
  rw [div_sub_div _ _ hu.ne' hv.ne', div_pow, one_pow, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : 1 ≤ (v - u) * (2 * v) := by nlinarith
  have h₂ : u * v ≤ v ^ 2 := by nlinarith
  calc 1 * (u * v) ≤ (v - u) * (2 * v) * v ^ 2 :=
        mul_le_mul h₁ h₂ (by positivity) (by linarith)
    _ = (1 * v - u * 1) * (v ^ 3 * 2) := by ring

/-- **The levels.** Let `π` and `ζ` satisfy the recursion for the tail and the mean of the loss, and
let them be small at a large level `s`. Then `π` is small at arbitrarily large levels. -/
theorem exists_levels {δ₀ C c : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ (S₀ : ℕ) (y₀ : ℝ), 0 < y₀ ∧ ∀ (δ : ℝ) (s : ℕ) (y : ℝ) (π ζ : ℕ → ℝ), δ₀ ≤ δ → S₀ ≤ s →
      1 / √s ≤ y → y ≤ y₀ → (∀ S, 0 ≤ π S) →
      (∀ S r, s ≤ S → ζ (S + r) ≤ ζ S + π S + spoil C c S r (π S)) →
      (∀ S r, s ≤ S → 2 ≤ δ * 2 ^ r → ζ S ≤ δ / 4 →
        π (S + r) ≤ spoil C c S r (π S) + Real.exp (-(δ / 16 * 2 ^ r))) →
      π s ≤ y ^ 3 → ζ s + 4 * y ^ 3 + 8 / √s ≤ δ / 4 → ∀ N, ∃ S ≥ N, s ≤ S ∧ π S ≤ 1 / 4 := by
  obtain ⟨S₀, y₀, hS₀, hy₀, hy₀', step⟩ := exists_step hδ₀ hC hc
  refine ⟨S₀, y₀, hy₀, fun δ s y π ζ hδ hs hy hy' hπ₀ hζ hπ h₁ h₂ N ↦ ?_⟩
  have key : ∀ N : ℕ, ∃ (S : ℕ) (y : ℝ), N ≤ S ∧ s ≤ S ∧ 1 / √S ≤ y ∧ y ≤ y₀ ∧ π S ≤ y ^ 3 ∧
      ζ S + 4 * y ^ 3 + 8 / √S ≤ δ / 4 := by
    intro N
    induction N with
    | zero => exact ⟨s, y, Nat.zero_le _, le_rfl, hy, hy', h₁, h₂⟩
    | succ N ih =>
      obtain ⟨S, y, hN, hsS, hy, hy', h₁, h₂⟩ := ih
      have hSpos : 0 < S := hS₀.trans_le (hs.trans hsS)
      have hy₁ : 0 < y := (by positivity : 0 < 1 / √(S : ℝ)).trans_le hy
      obtain ⟨r, hr, hδr, h₃, h₄⟩ := step S y (hs.trans hsS) hy hy'
      have hmono : spoil C c S r (π S) ≤ spoil C c S r (y ^ 3) := by
        unfold spoil
        have := hπ₀ S
        gcongr
      have hsqrt : √(S : ℝ) ≤ √((S + r : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_add_right _ _))
      have hpos : 0 < √(S : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hSpos)
      have hinv := one_div_le_one_div_of_le hpos hsqrt
      have hY : (max (y / 2) (1 / √(S + r : ℕ))) ^ 3 ≤ y ^ 3 / 8 + (1 / √(S + r : ℕ)) ^ 3 := by
        have h₅ : 0 ≤ (1 / √((S + r : ℕ) : ℝ)) ^ 3 := by positivity
        have h₆ : (y / 2) ^ 3 = y ^ 3 / 8 := by ring
        have h₇ : 0 < y ^ 3 := by positivity
        rcases max_choice (y / 2) (1 / √((S + r : ℕ) : ℝ)) with h | h <;> rw [h] <;> linarith
      have hpot := one_div_sqrt_sub hSpos (S' := S + r) (by omega)
      have h8 : (0 : ℝ) < 8 / √(S : ℝ) := by positivity
      have hy3 : 0 < y ^ 3 := by positivity
      refine ⟨S + r, max (y / 2) (1 / √(S + r : ℕ)), by omega, by omega, le_max_right _ _,
        max_le (by linarith) (hinv.trans (hy.trans hy')), ?_, ?_⟩
      · refine (hπ S r hsS (hδr.trans (by gcongr)) (by linarith)).trans (le_trans ?_ h₄)
        refine add_le_add hmono (Real.exp_le_exp.mpr (neg_le_neg ?_))
        gcongr
      · have h₅ := hζ S r hsS
        have h₆ : 8 / √((S + r : ℕ) : ℝ) = 8 * (1 / √((S + r : ℕ) : ℝ)) := by ring
        have h₇ : 8 / √(S : ℝ) = 8 * (1 / √(S : ℝ)) := by ring
        rw [h₆]
        rw [h₇] at h₂
        linarith
  obtain ⟨S, y, hN, hsS, hy, hy', h₁, -⟩ := key N
  refine ⟨S, hN, hsS, h₁.trans ?_⟩
  have hy₁ : 0 ≤ y := (by positivity : 0 ≤ 1 / √(S : ℝ)).trans hy
  calc y ^ 3 ≤ (1 / 32) ^ 3 := by gcongr; exact hy'.trans hy₀'
    _ ≤ 1 / 4 := by norm_num

end StatMech.Excess.Renorm
