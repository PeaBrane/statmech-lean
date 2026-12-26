module

public import StatMech.FK.Tiles.LoopNetwork
public import StatMech.FK.Tiles.Vacuum

/-!
# Comparing capped loop and FK laws

Given a bound `h` on the defect in the loop count, the capped law and the FK law on
the reference network compare within a factor `d ^ h`, where `d = 2 * cos lam`.
The same factor works after conditioning both laws on any nonempty set of configurations.
The two count inequalities are separate combinatorial inputs.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)

/-- Open tiles record exactly the differences from the reference smoothing. -/
def switchEquiv : Finset (Tile M) ≃ (Tile M → Bool) where
  toFun := switched σ
  invFun τ := univ.filter fun t ↦ τ t ≠ σ t
  left_inv A := by
    ext t
    by_cases ht : t ∈ A <;> simp [switched, ht]
  right_inv τ := by
    funext t
    cases hs : σ t <;> cases ht : τ t <;> simp [switched, hs, ht]

/-- The observable `g` on the event that the open tiles belong to `S`, and zero elsewhere. -/
def switchOn (S : Finset (Finset (Tile M))) (g : (Tile M → Bool) → ℝ) (τ : Tile M → Bool) : ℝ :=
  if (switchEquiv σ).symm τ ∈ S then g τ else 0

@[simp] theorem switchOn_univ (g : (Tile M → Bool) → ℝ) : switchOn σ univ g = g := by
  funext τ
  simp [switchOn]

/-- Unnormalised FK expectation on `S` with constant activity `d` and cluster weight `d²`. -/
def fkSum (lam : ℝ) (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (S : Finset (Finset (Tile M))) (g : (Tile M → Bool) → ℝ) : ℝ :=
  ∑ A ∈ S, (D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) A *
    g (switched σ A)

theorem loopMass_switchOn (lam : ℝ) (S : Finset (Finset (Tile M))) (g : (Tile M → Bool) → ℝ) :
    D.loopMass lam cap (switchOn σ S g) =
      ∑ A ∈ S, (2 * cos lam) ^ D.loops cap (switched σ A) * g (switched σ A) := by
  rw [loopMass, ← (switchEquiv σ).sum_comp]
  simp only [switchOn, Equiv.symm_apply_apply, mul_ite, mul_zero, ← sum_filter]
  rw [show univ.filter (fun A ↦ A ∈ S) = S by ext; simp]
  rfl

variable {lam : ℝ} {h : ℕ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)

private theorem fugacity_ge_one (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) : 1 ≤ 2 * cos lam := by
  have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
  rw [cos_pi_div_three] at hc
  linarith

include h₀ h₁ in
theorem loopMass_switchOn_one_pos (S : Finset (Finset (Tile M))) (hS : S.Nonempty) :
    0 < D.loopMass lam cap (switchOn σ S 1) := by
  have hd := zero_lt_one.trans_le (fugacity_ge_one h₀ h₁)
  rw [loopMass_switchOn]
  exact sum_pos (fun A _ ↦ mul_pos (pow_pos hd _) one_pos) hS

include h₀ h₁ in
theorem capMean_switchOn_one_pos (S : Finset (Finset (Tile M))) (hS : S.Nonempty) :
    0 < D.capMean lam cap (switchOn σ S 1) := by
  rw [capMean_eq_loopMass_div _ _ h₀ h₁]
  exact div_pos (D.loopMass_switchOn_one_pos cap σ h₀ h₁ S hS) (D.loopMass_one_pos cap h₀ h₁)

include h₀ h₁ in
theorem fkSum_one_pos (S : Finset (Finset (Tile M))) (hS : S.Nonempty) :
    0 < D.fkSum lam cap σ S 1 := by
  have hd := zero_lt_one.trans_le (fugacity_ge_one h₀ h₁)
  simp only [fkSum, Network.fkMass, Network.bondMass, prod_const, Pi.one_apply, mul_one]
  exact sum_pos (fun A _ ↦ mul_pos (pow_pos hd _) (pow_pos (pow_pos hd _) _)) hS

private theorem ratio_bounds {x y z w a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hy : 0 < y) (hxz : a * x ≤ z ∧ z ≤ c * (a * x)) (hyw : a * y ≤ w ∧ w ≤ c * (a * y)) :
    x / y ≤ c * (z / w) ∧ z / w ≤ c * (x / y) := by
  have hp := mul_pos ha hy
  have hw := hp.trans_le hyw.1
  have hax := mul_nonneg ha.le hx
  rw [← mul_div_mul_left x y ha.ne']
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ hp hw]
    refine (mul_le_mul hxz.1 hyw.2 hw.le (hax.trans hxz.1)).trans_eq ?_
    ac_rfl
  · rw [← mul_div_assoc, div_le_div_iff₀ hw hp]
    exact mul_le_mul hxz.2 hyw.1 hp.le (mul_nonneg hc hax)

variable (hlo : ∀ A : Finset (Tile M), 2 * (D.network cap σ).count A + A.card ≤
    D.loops cap (switched σ A) + D.loops cap σ + h)
  (hhi : ∀ A : Finset (Tile M), D.loops cap (switched σ A) + D.loops cap σ ≤
    2 * (D.network cap σ).count A + A.card)

include h₀ h₁ hlo hhi

/-- The FK mass is the loop weight times the reference weight, up to the count defect. -/
theorem switched_fkMass_bounds (A : Finset (Tile M)) :
    (2 * cos lam) ^ D.loops cap σ * (2 * cos lam) ^ D.loops cap (switched σ A) ≤
      (D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) A ∧
    (D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) A ≤
      (2 * cos lam) ^ h *
        ((2 * cos lam) ^ D.loops cap σ * (2 * cos lam) ^ D.loops cap (switched σ A)) := by
  have hd := fugacity_ge_one h₀ h₁
  simp only [Network.fkMass, Network.bondMass, prod_const, ← pow_mul, ← pow_add]
  exact ⟨pow_le_pow_right₀ hd (by simpa only [add_comm] using hhi A),
    pow_le_pow_right₀ hd (by simpa only [add_comm, add_left_comm, add_assoc] using hlo A)⟩

/-- Sum the pointwise comparison on an arbitrary event, before normalising. -/
theorem loopMass_switchOn_fkSum_bounds (S : Finset (Finset (Tile M))) (g : (Tile M → Bool) → ℝ)
    (hg : ∀ τ, 0 ≤ g τ) :
    (2 * cos lam) ^ D.loops cap σ * D.loopMass lam cap (switchOn σ S g) ≤ D.fkSum lam cap σ S g ∧
    D.fkSum lam cap σ S g ≤
      (2 * cos lam) ^ h *
        ((2 * cos lam) ^ D.loops cap σ * D.loopMass lam cap (switchOn σ S g)) := by
  rw [loopMass_switchOn, fkSum]
  simp only [mul_sum, ← mul_assoc]
  constructor
  · exact sum_le_sum fun A _ ↦
      mul_le_mul_of_nonneg_right (D.switched_fkMass_bounds cap σ h₀ h₁ hlo hhi A).1 (hg _)
  · refine sum_le_sum fun A _ ↦ ?_
    simpa only [← mul_assoc] using
      mul_le_mul_of_nonneg_right (D.switched_fkMass_bounds cap σ h₀ h₁ hlo hhi A).2
        (hg (switched σ A))

theorem loopMass_fkSum_bounds (g : (Tile M → Bool) → ℝ) (hg : ∀ τ, 0 ≤ g τ) :
    (2 * cos lam) ^ D.loops cap σ * D.loopMass lam cap g ≤ D.fkSum lam cap σ univ g ∧
    D.fkSum lam cap σ univ g ≤
      (2 * cos lam) ^ h * ((2 * cos lam) ^ D.loops cap σ * D.loopMass lam cap g) := by
  simpa only [switchOn_univ] using D.loopMass_switchOn_fkSum_bounds cap σ h₀ h₁ hlo hhi univ g hg

/-- Conditioning on the same nonempty event preserves the factor `d ^ h` in both directions. -/
theorem capMean_cond_fkSum_bounds (S : Finset (Finset (Tile M))) (hS : S.Nonempty)
    (g : (Tile M → Bool) → ℝ) (hg : ∀ τ, 0 ≤ g τ) :
    D.capMean lam cap (switchOn σ S g) / D.capMean lam cap (switchOn σ S 1) ≤
      (2 * cos lam) ^ h * (D.fkSum lam cap σ S g / D.fkSum lam cap σ S 1) ∧
    D.fkSum lam cap σ S g / D.fkSum lam cap σ S 1 ≤
      (2 * cos lam) ^ h * (D.capMean lam cap (switchOn σ S g) /
        D.capMean lam cap (switchOn σ S 1)) := by
  have hd := zero_lt_one.trans_le (fugacity_ge_one h₀ h₁)
  rw [capMean_eq_loopMass_div _ _ h₀ h₁, capMean_eq_loopMass_div _ _ h₀ h₁,
    div_div_div_cancel_right₀ (D.loopMass_one_pos cap h₀ h₁).ne']
  refine ratio_bounds (pow_pos hd _) (pow_nonneg hd.le _) ?_
    (D.loopMass_switchOn_one_pos cap σ h₀ h₁ S hS)
    (D.loopMass_switchOn_fkSum_bounds cap σ h₀ h₁ hlo hhi S g hg)
    (D.loopMass_switchOn_fkSum_bounds cap σ h₀ h₁ hlo hhi S 1 fun _ ↦ zero_le_one)
  rw [loopMass_switchOn]
  exact sum_nonneg fun A _ ↦ mul_nonneg (pow_nonneg hd.le _) (hg _)

/-- The capped mean and the FK expectation agree within a factor `d ^ h` for every
nonnegative observable. In particular they coincide for zero defect. -/
theorem capMean_fkSum_bounds (g : (Tile M → Bool) → ℝ) (hg : ∀ τ, 0 ≤ g τ) :
    D.capMean lam cap g ≤
      (2 * cos lam) ^ h * (D.fkSum lam cap σ univ g / D.fkSum lam cap σ univ 1) ∧
    D.fkSum lam cap σ univ g / D.fkSum lam cap σ univ 1 ≤
      (2 * cos lam) ^ h * D.capMean lam cap g := by
  have hone : D.capMean lam cap 1 = 1 := by
    rw [capMean_eq_loopMass_div _ _ h₀ h₁, div_self (D.loopMass_one_pos cap h₀ h₁).ne']
  simpa only [switchOn_univ, hone, div_one] using
    D.capMean_cond_fkSum_bounds cap σ h₀ h₁ hlo hhi univ univ_nonempty g hg

end StatMech.Tiles.Diagram
