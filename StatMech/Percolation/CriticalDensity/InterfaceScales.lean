module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-!
# Separated scales

Exponents `h 0 < h 1 < …` that grow so fast that a power larger than one of the ratio of consecutive
scales beats the number of positions at the finer scale.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.Excess.InterfaceScales

theorem exists_step {κ : ℝ} (hκ : 1 < κ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) (D j : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ D ≤ 2 ^ d ∧
      (2 : ℝ) ^ (j + d) * Real.exp (-(κ * (d * Real.log 2 - C))) ≤ ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < (κ - 1) * Real.log 2 := mul_pos (by linarith) hlog
  have ht : Tendsto (fun d : ℕ ↦ Real.exp (j * Real.log 2 + κ * C + -((κ - 1) * Real.log 2 * d)))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ ?_)
    exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  obtain ⟨d, hd, hd₁⟩ := ((ht.eventually_lt_const hε).and (eventually_ge_atTop (max 1 D))).exists
  refine ⟨d, (le_max_left _ _).trans hd₁, ((le_max_right _ _).trans hd₁).trans
    Nat.lt_two_pow_self.le, le_trans (le_of_eq ?_) hd.le⟩
  have h₁ : (2 : ℝ) ^ (j + d) = Real.exp ((j + d : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h₁, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem exists_scales {κ : ℝ} (hκ : 1 < κ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) (D H : ℕ) :
    ∃ h : ℕ → ℕ, h 0 = H ∧ ∀ i, ∃ d : ℕ, h (i + 1) = h i + d ∧ 1 ≤ d ∧ D ≤ 2 ^ d ∧
      (2 : ℝ) ^ h (i + 1) * Real.exp (-(κ * (d * Real.log 2 - C))) ≤ ε := by
  choose d hd₁ hd₂ hd₃ using exists_step hκ C hε D
  refine ⟨fun i ↦ i.rec H fun _ j ↦ j + d j, rfl, fun i ↦ ⟨d _, rfl, hd₁ _, hd₂ _, hd₃ _⟩⟩

/-- The exponent in the bound for a crossing, at two consecutive scales. -/
theorem exponent_le {κ : ℝ} (hκ : 0 ≤ κ) {M M' γ d : ℕ} (hγ : 1 ≤ γ) (hd : 1 ≤ d)
    (hM' : 2 * M' ≤ γ) :
    Real.exp (-(κ * (Real.log (((2 ^ d * γ - γ : ℕ) : ℝ) /
      (2 * (((2 * M + (2 * M + 1) * γ + γ : ℕ) : ℝ) + 1))) - 1 -
        2 * M' / ((2 * M + (2 * M + 1) * γ + γ : ℕ) : ℝ)))) ≤
      Real.exp (-(κ * (d * Real.log 2 - (Real.log (4 * (4 * M + 3)) + 2)))) := by
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have h2d : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ d := pow_le_pow_right₀ one_le_two hd
  have hsub : γ ≤ 2 ^ d * γ := Nat.le_mul_of_pos_left γ (by positivity)
  have hA : (2 : ℝ) ^ d * γ / 2 ≤ ((2 ^ d * γ - γ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsub]
    push_cast
    nlinarith
  set g := 2 * M + (2 * M + 1) * γ + γ with hg
  have hgγ : (γ : ℝ) ≤ g := Nat.cast_le.mpr (by omega)
  have hg₁ : (g : ℝ) + 1 ≤ (4 * M + 3) * γ := by
    rw [hg]
    push_cast
    have : (0 : ℝ) ≤ M * (γ - 1) := mul_nonneg M.cast_nonneg (by linarith)
    nlinarith
  have h₁ : (d : ℝ) * Real.log 2 - Real.log (4 * (4 * M + 3)) ≤
      Real.log (((2 ^ d * γ - γ : ℕ) : ℝ) / (2 * ((g : ℝ) + 1))) := by
    rw [← Real.log_pow, ← Real.log_div (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ := mul_le_mul_of_nonneg_left hg₁ (by positivity : (0 : ℝ) ≤ 2 ^ d * 2)
    have h₃ := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 4 * (4 * M + 3))
    linarith
  have h₂ : 2 * (M' : ℝ) / g ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 2 * (M' : ℝ) ≤ γ := by exact_mod_cast hM'
    linarith
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hκ))

end StatMech.Excess.InterfaceScales
