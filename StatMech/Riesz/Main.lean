module

public import StatMech.Riesz.BrascampLieb
public import StatMech.Probability.LogConcaveTails

@[expose] public section

/-!
# Uniform particle displacements: assembly

The unit flow of `Network` has energy at most `32 / a`, so the Brascamp–Lieb step gives
`E (Y_i - i)² ≤ 3 (32 / a) / (β a (1 - a)) = C_a / β` with `C_a = 96 / (a² (1 - a))`. The
coordinate `Y_i - i` is an affine statistic of the log-concave Palm law, so the exponential-tail
lemma applies with `σ = (C_a / β)^{1/2}`.

The model is defined in `Statement`; the theorem is stated and proved here, after the modules it
depends on.
-/

namespace Peapods.NegativeRiesz

noncomputable section

open MeasureTheory Set
open OAI.LeanBlast.KLS
open StatMech.LogConcave

export StatMech.LogConcave (tailRate)

theorem integrable_sq_sub_palm {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β) {N : ℕ}
    (hN : 2 ≤ N) {i : ℕ} (hi : i < N) :
    Integrable (fun y ↦ (pos N y i - i) ^ 2) (palmLaw a β N) := by
  have hN1 : 1 ≤ N := by omega
  exact integrable_palmLaw_of_bdd ha0.le ha1.le hβ.le hN1
    (((continuous_pos i).sub continuous_const).pow 2).measurable ((N : ℝ) ^ 2) fun y hy ↦ by
      have h0 := pos_nonneg hy (i := i) hi.le
      have hle := pos_le hN1 hy (i := i) hi.le
      have hi' : (i : ℝ) < N := by exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith) (by linarith)

/-- The quadratic bound `E (Y_i - i)² ≤ C_a / β` with `C_a = 96 / (a² (1 - a))`. -/
theorem integral_sq_sub_le_palm {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β) {N : ℕ}
    (hN : 2 ≤ N) {i : ℕ} (hi : i < N) :
    ∫ y, (pos N y i - i) ^ 2 ∂palmLaw a β N ≤ 96 / (a ^ 2 * (1 - a)) / β := by
  obtain ⟨θ, hflow, hD⟩ := exists_unit_flow_le ha0 ha1 hN hi
  have h1a : 0 < 1 - a := by linarith
  calc ∫ y, (pos N y i - i) ^ 2 ∂palmLaw a β N ≤ 3 * (32 / a) / (β * a * (1 - a)) :=
        integral_sq_sub_le ha0 ha1 hβ hN hi hflow hD
    _ = 96 / (a ^ 2 * (1 - a)) / β := by
        field_simp
        ring

/-- **Theorem 1** (`thm:finite`). For each `0 < a < 1` there is `C_a > 0` such that for every
`N ≥ 2`, `β > 0` and `0 ≤ i < N`, the Palm law is a probability measure,
`E Y_i = i`, `E |Y_i - i|² ≤ C_a / β`, and, with `σ = (C_a / β)^{1/2}` and `κ = log 3 / 4`,
`P(|Y_i - i| > t) ≤ 2 exp(-κ t / σ)` for `t ≥ 0` and `E exp(κ |Y_i - i| / (2σ)) ≤ 3`. -/
theorem uniform_particle_displacements {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 < β → ∀ i < N,
      IsProbabilityMeasure (palmLaw a β N) ∧
      ∫ y, pos N y i ∂palmLaw a β N = i ∧
      ∫⁻ y, ENNReal.ofReal ((pos N y i - i) ^ 2) ∂palmLaw a β N ≤ ENNReal.ofReal (C / β) ∧
      (∀ t : ℝ, 0 ≤ t → palmLaw a β N {y | t < |pos N y i - i|} ≤
        ENNReal.ofReal (2 * Real.exp (-(tailRate * t / Real.sqrt (C / β))))) ∧
      ∫⁻ y, ENNReal.ofReal
          (Real.exp (tailRate * |pos N y i - i| / (2 * Real.sqrt (C / β)))) ∂palmLaw a β N ≤ 3 := by
  have h1a : 0 < 1 - a := by linarith
  have hC : 0 < 96 / (a ^ 2 * (1 - a)) := by positivity
  refine ⟨96 / (a ^ 2 * (1 - a)), hC, fun N hN β hβ i hi ↦ ?_⟩
  set C := 96 / (a ^ 2 * (1 - a)) with hCdef
  have hN1 : 1 ≤ N := by omega
  have hP := isProbabilityMeasure_palmLaw ha0.le ha1.le hβ.le hN1
  -- Second moment.
  have hint := integrable_sq_sub_palm ha0 ha1 hβ hN hi
  have hl : ∫⁻ y, ENNReal.ofReal ((pos N y i - i) ^ 2) ∂palmLaw a β N ≤
      ENNReal.ofReal (C / β) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_sq_sub_le_palm ha0 ha1 hβ hN hi)
  -- Tails.
  have hCβ : 0 < C / β := div_pos hC hβ
  set σ := Real.sqrt (C / β) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hCβ
  have hσ2 : σ ^ 2 = C / β := Real.sq_sqrt hCβ.le
  have hXm : Measurable fun y : Config N ↦ pos N y i - i :=
    ((continuous_pos i).sub continuous_const).measurable
  have h2 : ∫⁻ y, ENNReal.ofReal ((pos N y i - i) ^ 2) ∂palmLaw a β N ≤
      ENNReal.ofReal (σ ^ 2) := by
    rw [hσ2]; exact hl
  have hS : IsLogConcaveFunction fun t ↦
      (palmLaw a β N {y | t ≤ pos N y i - i}).toReal := by
    have e : ∀ y, pos N y i - i = posL N i y + (posC N i - i) := fun y ↦ by
      rw [pos_eq]; ring
    simp_rw [e]
    exact isLogConcaveFunction_palm_survival ha0.le ha1.le hβ.le hN1 _ _
  have hS' : IsLogConcaveFunction fun t ↦
      (palmLaw a β N {y | t ≤ -(pos N y i - i)}).toReal := by
    have e : ∀ y, -(pos N y i - i) = (-posL N i) y + (i - posC N i) := fun y ↦ by
      rw [pos_eq, neg_apply]; ring
    simp_rw [e]
    exact isLogConcaveFunction_palm_survival ha0.le ha1.le hβ.le hN1 _ _
  have htail := measure_abs_tail (X := fun y ↦ pos N y i - i) hXm hσ h2 hS hS'
  exact ⟨hP, integral_pos ha0.le ha1 hβ.le hN hi.le, hl, fun t _ ↦ htail t,
    lintegral_exp_abs_le hXm hσ fun t _ ↦ htail t⟩

end

end Peapods.NegativeRiesz
