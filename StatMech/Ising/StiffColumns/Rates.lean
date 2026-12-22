module

public import StatMech.Ising.StiffColumns.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Limits of the decay rates, and the choice of a slowly growing index. -/
@[expose] public section
noncomputable section
open Real Finset Filter Topology
namespace StatMech.StiffColumns

/-- The error term `2 β A (√(6 (h + m^(-1/2))) - √(6 h))` with `h = H(ε_s) + ρ log 2`. -/
def rateError (β A s ρ : ℝ) (m : ℕ) : ℝ :=
  2 * β * A * (√(6 * (binEntropy (wallFraction β A s) + ρ * log 2 + (√m)⁻¹)) -
    √(6 * (binEntropy (wallFraction β A s) + ρ * log 2)))

theorem tendsto_sqrt_natCast : Tendsto (fun m : ℕ ↦ √(m : ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_rateError (β A s ρ : ℝ) : Tendsto (rateError β A s ρ) atTop (𝓝 0) := by
  set h := binEntropy (wallFraction β A s) + ρ * log 2 with hh
  have h1 : Tendsto (fun m : ℕ ↦ 6 * (h + (√(m : ℝ))⁻¹)) atTop (𝓝 (6 * (h + 0))) :=
    (tendsto_const_nhds.add tendsto_sqrt_natCast.inv_tendsto_atTop).const_mul 6
  have h2 := ((h1.sqrt.sub_const √(6 * h)).const_mul (2 * β * A))
  rw [add_zero, sub_self, mul_zero] at h2
  exact h2

/-- For large `m` the errors from atypical shapes and atypical horizontal couplings are small. -/
theorem eventually_small (C : ℝ) : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ exp (-(m : ℝ)) ≤ 1 / 4 ∧
    3 * exp (-(m : ℝ)) + 2 * C ^ 2 * exp (-(3 * √m)) ≤ 1 / 2 := by
  have h1 : Tendsto (fun m : ℕ ↦ exp (-(m : ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m : ℕ ↦ exp (-(3 * √(m : ℝ)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_sqrt_natCast.const_mul_atTop three_pos)
  have h3 := (h1.const_mul 3).add (h2.const_mul (2 * C ^ 2))
  rw [mul_zero, mul_zero, add_zero] at h3
  filter_upwards [eventually_ge_atTop 1, h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    h3.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with m h4 h5 h6
  exact ⟨h4, h5, h6⟩

theorem pow_le_two_mul_exp {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 4) (n : ℕ) :
    (1 - x) ^ (n / 4) ≤ 2 * exp (-(x / 4 * n)) := by
  have h1 : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by
    have : n ≤ 4 * (n / 4) + 3 := by omega
    exact_mod_cast this
  have h2 : exp (3 / 16) ≤ 2 := by
    have h3 : exp (3 / 16) * exp (-(3 / 16)) = 1 := by rw [← exp_add]; simp
    nlinarith [add_one_le_exp (-(3 / 16) : ℝ), exp_pos (3 / 16)]
  calc (1 - x) ^ (n / 4) ≤ exp (-x) ^ (n / 4) :=
        pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-x)]) _
    _ = exp (-(x * (n / 4 : ℕ))) := by rw [← exp_nat_mul]; congr 1; ring
    _ ≤ exp (3 / 16 + -(x / 4 * n)) := exp_le_exp.2 (by nlinarith)
    _ = exp (3 / 16) * exp (-(x / 4 * n)) := exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (exp_pos _).le

/-- With `ρ = 1 / s` the cost of the walls in a stiff column vanishes as `s → ∞`. -/
theorem tendsto_wallCost (β A : ℝ) :
    Tendsto (fun s ↦ wallCost β A s (1 / s)) atTop (𝓝 0) := by
  have h1 : Tendsto (wallFraction β A) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun s : ℝ ↦ 1 / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 := (((binEntropy_continuous.tendsto 0).comp h1).add (h2.mul_const (log 2))).const_mul 6
  have h4 := h3.sqrt.const_mul (2 * β * A)
  simpa [wallCost, Function.comp_def] using h4

/-- If every member of a sequence of properties holds for large `m`, then there are indices
`φ m → ∞` such that the property with index `φ m` holds for `m`. -/
theorem exists_slow_index {p : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ m in atTop, p j m) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ m₀, ∀ m ≥ m₀, p (φ m) m := by
  classical
  choose M hM using fun j ↦ eventually_atTop.1 (h j)
  let good (m j : ℕ) : Prop := ∀ i ≤ j, M i ≤ m
  refine ⟨fun m ↦ Nat.findGreatest (good m) m, ?_, M 0, fun m hm ↦ ?_⟩
  · refine tendsto_atTop.2 fun J ↦ ?_
    filter_upwards [eventually_ge_atTop J, eventually_ge_atTop (∑ i ∈ range (J + 1), M i)] with
      m h1 h2
    refine Nat.le_findGreatest h1 fun i hi ↦ ?_
    exact (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.2 (by omega))).trans h2
  · have h1 : good m (Nat.findGreatest (good m) m) :=
      Nat.findGreatest_spec (Nat.zero_le m) fun i hi ↦ by
        rwa [Nat.le_zero.1 hi]
    exact hM _ _ (h1 _ le_rfl)

end StatMech.StiffColumns
