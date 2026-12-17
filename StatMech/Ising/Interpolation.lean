module

public import StatMech.Finite.Gibbs
public import StatMech.Ising.Binary
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Exact mixed finite differences of finite spin averages. The edge type indexes just the
replaced bonds. A Boolean choice of `false` selects the plus endpoint. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Interpolation

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
  (μ : Weight Ω) (O : Ω → ℝ) (b : E → Ω → ℝ) (u : E → Bool → ℝ)

def factor (s : E → Bool) (σ : Ω) : ℝ := ∏ e, (1 + u e (s e) * b e σ)

def gap : ℝ := ∏ e, (u e false - u e true)

def parity (s : E → Bool) : ℝ := ∏ e, Tilt.sign (s e)

omit [Fintype Ω] in
private theorem factor_difference (σ : Ω) :
    ∑ s, parity s * factor b u s σ = gap u * ∏ e, b e σ := by
  simp only [factor, parity, gap, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : E ↦ Bool) (fun e a ↦
    Tilt.sign a * (1 + u e a * b e σ))]
  refine prod_congr rfl fun e _ ↦ ?_
  simp [Tilt.sign]
  ring

/-- The alternating sum removes the constant term in every coordinate, pointwise in σ.
The identity holds even when some endpoints coincide. -/
theorem mixed_difference :
    ∑ s, parity s * μ.expect (fun σ ↦ O σ * factor b u s σ) =
      gap u * μ.expect (fun σ ↦ O σ * ∏ e, b e σ) := by
  simp only [Weight.expect, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  calc
    _ = μ.total⁻¹ * μ.mass σ * O σ * ∑ s, parity s * factor b u s σ := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ac_rfl
    _ = _ := by rw [factor_difference]; ac_rfl

/-- Normalizing factor for the replacement, relative to the original law. -/
def ratio (s : E → Bool) : ℝ := μ.expect (factor b u s)

def Valid : Prop := ∀ e a σ, 1 + u e a * b e σ ∈ Set.Ioc (0 : ℝ) 2

omit [DecidableEq E] [Fintype Ω] in
theorem factor_bounds (hu : Valid b u) (s : E → Bool) (σ : Ω) :
    0 < factor b u s σ ∧ factor b u s σ ≤ 2 ^ Fintype.card E := by
  refine ⟨prod_pos (fun e _ ↦ (hu e (s e) σ).1), ?_⟩
  exact (prod_le_prod₀ (fun e _ ↦ (hu e (s e) σ).1.le) (fun e _ ↦ (hu e (s e) σ).2)).trans
    (by simp)

omit [DecidableEq E] in
theorem mass_pos (hu : Valid b u) (s : E → Bool) :
    0 < ∑ σ, μ.mass σ * factor b u s σ := by
  obtain ⟨σ, hσ, hμ⟩ := (sum_pos_iff_of_nonneg (fun σ _ ↦ μ.nonneg σ)).mp μ.pos
  exact sum_pos' (fun τ _ ↦ mul_nonneg (μ.nonneg τ) (factor_bounds b u hu s τ).1.le)
    ⟨σ, hσ, mul_pos hμ (factor_bounds b u hu s σ).1⟩

/-- The modified finite law keeps its own normalization for each endpoint choice. -/
def replacement (hu : Valid b u) (s : E → Bool) : Weight Ω where
  mass σ := μ.mass σ * factor b u s σ
  nonneg σ := mul_nonneg (μ.nonneg σ) (factor_bounds b u hu s σ).1.le
  pos := mass_pos μ b u hu s

omit [DecidableEq E] in
theorem ratio_bounds (hu : Valid b u) (s : E → Bool) :
    0 < ratio μ b u s ∧ ratio μ b u s ≤ 2 ^ Fintype.card E := by
  unfold ratio
  constructor
  · exact mul_pos (inv_pos.mpr μ.total_pos) (mass_pos μ b u hu s)
  conv_rhs => rw [← μ.expect_const (2 ^ Fintype.card E : ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦
    mul_le_mul_of_nonneg_left (factor_bounds b u hu s σ).2 (μ.nonneg σ))
    (inv_nonneg.mpr μ.total_pos.le)

omit [DecidableEq E] in
theorem reweight (hu : Valid b u) (s : E → Bool) :
    μ.expect (fun σ ↦ O σ * factor b u s σ) =
      ratio μ b u s * (replacement μ b u hu s).expect O := by
  have ht := (replacement μ b u hu s).total_pos
  have hr : ratio μ b u s = μ.total⁻¹ * (replacement μ b u hu s).total := rfl
  rw [hr, Weight.expect, Weight.expect]
  simp only [smul_eq_mul, mul_assoc, mul_inv_cancel_left₀ ht.ne']
  refine congrArg (μ.total⁻¹ * ·) (sum_congr rfl fun σ _ ↦ ?_)
  change μ.mass σ * (O σ * factor b u s σ) = μ.mass σ * factor b u s σ * O σ
  ac_rfl

/-- The mixed divided difference in terms of normalized replacement correlations. -/
theorem replacement_exact (hu : Valid b u) (hg : gap u ≠ 0) :
    μ.expect (fun σ ↦ O σ * ∏ e, b e σ) =
      (∑ s, parity s * ratio μ b u s * (replacement μ b u hu s).expect O) / gap u := by
  rw [eq_div_iff hg, mul_comm, ← mixed_difference]
  exact sum_congr rfl fun s _ ↦ by rw [reweight μ O b u hu s, mul_assoc]

private theorem coefficient_bound (hu : Valid b u) :
    ∑ s, (parity s * ratio μ b u s) ^ 2 ≤ 8 ^ Fintype.card E := by
  calc
    _ ≤ ∑ _ : E → Bool, ((2 : ℝ) ^ Fintype.card E) ^ 2 := by
      refine sum_le_sum fun s _ ↦ ?_
      have hs : parity s ^ 2 = 1 := by
        rw [parity, ← prod_pow]
        refine prod_eq_one fun e _ ↦ ?_
        cases s e <;> norm_num [Tilt.sign]
      rw [mul_pow, hs, one_mul]
      exact pow_le_pow_left₀ (ratio_bounds μ b u hu s).1.le (ratio_bounds μ b u hu s).2 2
    _ = (2 : ℝ) ^ Fintype.card E * (2 ^ Fintype.card E) ^ 2 := by simp
    _ = 8 ^ Fintype.card E := by rw [sq, ← mul_pow, ← mul_pow]; norm_num

/-- Squared correlation bound from Cauchy–Schwarz on the sign cube. -/
theorem replacement_sq (hu : Valid b u) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ e, δ ≤ u e false - u e true) :
    μ.expect (fun σ ↦ O σ * ∏ e, b e σ) ^ 2 ≤
      8 ^ Fintype.card E / (δ ^ Fintype.card E) ^ 2 *
        ∑ s, (replacement μ b u hu s).expect O ^ 2 := by
  have hgap : δ ^ Fintype.card E ≤ gap u := by
    simpa only [gap, prod_const, card_univ] using
      prod_le_prod₀ (s := univ) (fun _ _ ↦ hδ.le) (fun e _ ↦ hg e)
  have hp : 0 < δ ^ Fintype.card E := pow_pos hδ _
  rw [replacement_exact μ O b u hu (hp.trans_le hgap).ne', div_pow, div_mul_eq_mul_div]
  apply div_le_div₀
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact (sum_mul_sq_le_sq_mul_sq univ (fun s ↦ parity s * ratio μ b u s)
      (fun s ↦ (replacement μ b u hu s).expect O)).trans
      (mul_le_mul_of_nonneg_right (coefficient_bound μ b u hu)
        (sum_nonneg fun _ _ ↦ sq_nonneg _))
  · exact pow_pos hp 2
  exact pow_le_pow_left₀ hp.le hgap 2

variable (β : ℝ) (J W : E → ℝ) (B : E → Ω → Bool)

def endpoints (e : E) (a : Bool) : ℝ :=
  tanh (β * (Tilt.sign a * W e - J e))

def bonds (e : E) (σ : Ω) : ℝ := Tilt.sign (B e σ)

omit [Fintype E] [DecidableEq E] [Fintype Ω] in
theorem valid_endpoints : Valid (bonds B) (endpoints β J W) := by
  intro e a σ
  have h1 := neg_one_lt_tanh (β * (Tilt.sign a * W e - J e))
  have h2 := tanh_lt_one (β * (Tilt.sign a * W e - J e))
  rw [Set.mem_Ioc, endpoints, bonds]
  cases B e σ <;> constructor <;>
    simp only [show Tilt.sign false = 1 from rfl, show Tilt.sign true = -1 from rfl] <;>
    linarith

omit [Fintype E] [DecidableEq E] in
theorem endpoint_gap (e : E) :
    endpoints β J W e false - endpoints β J W e true =
      sinh (2 * β * W e) / (cosh (β * (W e - J e)) * cosh (β * (W e + J e))) := by
  have h : β * (-1 * W e - J e) = -(β * (W e + J e)) := by ring
  have d : 2 * β * W e = β * (W e - J e) + β * (W e + J e) := by ring
  simp only [endpoints, Tilt.sign, Bool.false_eq_true, ↓reduceIte, one_mul, h, tanh_neg,
    sub_neg_eq_add, d, sinh_add]
  simp only [tanh_eq_sinh_div_cosh]
  have hp := cosh_pos (β * (W e - J e))
  have hq := cosh_pos (β * (W e + J e))
  field_simp

private theorem exp_bond (a : ℝ) (c : Bool) :
    exp (a * Tilt.sign c) = cosh a * (1 + tanh a * Tilt.sign c) := by
  rw [tanh_eq_sinh_div_cosh, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ (cosh_pos a).ne']
  cases c <;> simp [Tilt.sign, cosh_add_sinh, ← sub_eq_add_neg, cosh_sub_sinh]

variable [Nonempty Ω] (A : Ω → ℝ)

/-- Gibbs law with unmodified score A off the chosen bonds. -/
def law : Weight Ω :=
  Weight.gibbs β fun σ ↦ A σ + ∑ e, J e * bonds B e σ

def switched (s : E → Bool) (e : E) : ℝ := Tilt.sign (s e) * W e

omit [DecidableEq E] in
private theorem mass_switch (s : E → Bool) (σ : Ω) :
    (law β (switched W s) B A).mass σ =
      (∏ e, cosh (β * (switched W s e - J e))) *
        (law β J B A).mass σ * factor (bonds B) (endpoints β J W) s σ := by
  let x (e : E) := β * (switched W s e - J e)
  have he :
      β * (A σ + ∑ e, switched W s e * bonds B e σ) =
      β * (A σ + ∑ e, J e * bonds B e σ) + ∑ e, x e * bonds B e σ := by
    simp only [x, mul_add, mul_sum, add_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun e _ ↦ by ring
  simp only [law, Weight.gibbs, he, exp_add, exp_sum]
  simp only [bonds, exp_bond, prod_mul_distrib,
    factor, endpoints, x, switched]
  ac_rfl

omit [DecidableEq E] in
theorem expect_switch (s : E → Bool) :
    (replacement (law β J B A) (bonds B) (endpoints β J W) (valid_endpoints β J W B) s).expect O =
      (law β (switched W s) B A).expect O := by
  let C := ∏ e, cosh (β * (switched W s e - J e))
  have hc : 0 < C := prod_pos fun _ _ ↦ cosh_pos _
  let ν := replacement (law β J B A) (bonds B) (endpoints β J W) (valid_endpoints β J W B) s
  have hm (σ : Ω) : (law β (switched W s) B A).mass σ = C * ν.mass σ := by
    rw [mass_switch β J W B A, mul_assoc]
    rfl
  have ht : (law β (switched W s) B A).total = C * ν.total := by
    simp only [Weight.total, hm, mul_sum]
  change ν.expect O = _
  rw [Weight.expect, Weight.expect, ht]
  simp only [smul_eq_mul, hm, mul_assoc, ← mul_sum, mul_inv_rev, inv_mul_cancel_left₀ hc.ne']

/-- Formula (5) for actual Gibbs correlations. The score A contains the untouched interactions. -/
theorem gibbs_exact (hβ : 0 < β) (hW : ∀ e, 0 < W e) :
    (law β J B A).expect (fun σ ↦ O σ * ∏ e, bonds B e σ) =
      (∑ s, parity s * ratio (law β J B A) (bonds B) (endpoints β J W) s *
        (law β (switched W s) B A).expect O) / gap (endpoints β J W) := by
  have hg : 0 < gap (endpoints β J W) := by
    refine prod_pos fun e _ ↦ ?_
    rw [endpoint_gap]
    exact div_pos (sinh_pos_iff.mpr (mul_pos (mul_pos two_pos hβ) (hW e)))
      (mul_pos (cosh_pos _) (cosh_pos _))
  simpa only [expect_switch] using replacement_exact (law β J B A) O (bonds B)
    (endpoints β J W) (valid_endpoints β J W B) hg.ne'

/-- Uniform separation when the new magnitudes lie in [a,d] and the old ones are at most M. -/
def separation (a d M : ℝ) : ℝ := sinh (2 * β * a) / cosh (β * (d + M)) ^ 2

omit [Fintype E] [DecidableEq E] in
theorem separation_le {a d M : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hW : ∀ e, W e ∈ Set.Icc a d) (hJ : ∀ e, |J e| ≤ M) (e : E) :
    separation β a d M ≤ endpoints β J W e false - endpoints β J W e true := by
  rw [endpoint_gap, separation, sq]
  have hw : 0 < W e := ha.trans_le (hW e).1
  have hc (x : ℝ) (hx : |x| ≤ M) :
      cosh (β * (W e + x)) ≤ cosh (β * (d + M)) := by
    rw [cosh_le_cosh, abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := add_le_add (show |W e| ≤ d by rw [abs_of_pos hw]; exact (hW e).2) hx
    exact (abs_add_le _ _).trans (h.trans (le_abs_self _))
  rw [sub_eq_add_neg (W e)]
  exact div_le_div₀ (sinh_pos_iff.mpr (mul_pos (mul_pos two_pos hβ) hw)).le
    (sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (hW e).1 (mul_pos two_pos hβ).le))
    (mul_pos (cosh_pos _) (cosh_pos _))
    (mul_le_mul (hc (-J e) (by simpa only [abs_neg] using hJ e))
      (hc (J e) (hJ e)) (cosh_pos _).le (cosh_pos _).le)

/-- Formula (6) at fixed disorder, with the explicit separation constant. -/
theorem gibbs_sq {a d M : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hW : ∀ e, W e ∈ Set.Icc a d) (hJ : ∀ e, |J e| ≤ M) :
    (law β J B A).expect (fun σ ↦ O σ * ∏ e, bonds B e σ) ^ 2 ≤
      8 ^ Fintype.card E / (separation β a d M ^ Fintype.card E) ^ 2 *
        ∑ s, (law β (switched W s) B A).expect O ^ 2 := by
  have hp : 0 < separation β a d M :=
    div_pos (sinh_pos_iff.mpr (mul_pos (mul_pos two_pos hβ) ha)) (pow_pos (cosh_pos _) 2)
  simpa only [expect_switch] using replacement_sq (law β J B A) O (bonds B)
    (endpoints β J W) (valid_endpoints β J W B) hp (separation_le β J W hβ ha hW hJ)

end StatMech.Interpolation
