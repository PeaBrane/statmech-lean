module

public import StatMech.FK.Tiles.LeafMean

/-!
# Vacuum cancellation for capped diagrams

The capped mean is the law with weight `d ^ loops` for every loop, including winding loops.
The spin partition in `capWeight` contributes a common scale. Adding `vacuumLog` to the feature
costs cancels this scale in both comparisons of (I4). The bounds on the resulting ratios of
loop sums are separate estimates.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles
namespace Diagram

variable {M : ℕ} [NeZero M] {lam : ℝ}

/-- Unnormalised sum with loop fugacity `2 * cos lam` and insertion `g`. -/
def loopMass (lam : ℝ) (D : Diagram M) (cap : Flag M → Flag M) (g : (Tile M → Bool) → ℝ) : ℝ :=
  ∑ σ, (2 * cos lam) ^ D.loops cap σ * g σ

/-- The same sum relative to the empty torus with the same loop fugacity. -/
def loopRatio (lam : ℝ) (D : Diagram M) (cap : Flag M → Flag M) (g : (Tile M → Bool) → ℝ) : ℝ :=
  D.loopMass lam cap g / (empty M).loopMass lam id 1

/-- The logarithm of the empty capped partition in units of the empty spin partition. -/
def vacuumLog (lam : ℝ) (M : ℕ) [NeZero M] : ℝ :=
  log (∑ σ, (empty M).capWeight lam id σ)

variable (D : Diagram M) (cap : Flag M → Flag M)

private theorem vacuumScale_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    0 < switchWeight lam ^ (M ^ 2) / ‖(empty M).value lam‖ := by
  have hp : lam < π := by linarith [pi_pos]
  exact div_pos (pow_pos (switchWeight_pos h₀ hp) _) (norm_value_empty_pos h₀ hp)

theorem capWeight_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (σ : Tile M → Bool) :
    0 < D.capWeight lam cap σ := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [capWeight, ← div_mul_eq_mul_div]
  exact mul_pos (vacuumScale_pos h₀ h₁) (by positivity)

theorem sum_capWeight_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    0 < ∑ σ, D.capWeight lam cap σ :=
  sum_pos (fun σ _ ↦ D.capWeight_pos cap h₀ h₁ σ) univ_nonempty

theorem loopMass_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) {g : (Tile M → Bool) → ℝ}
    (hg : ∀ σ, 0 < g σ) : 0 < D.loopMass lam cap g := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  exact sum_pos (fun σ _ ↦ mul_pos (by positivity) (hg σ)) univ_nonempty

theorem loopMass_one_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    0 < D.loopMass lam cap 1 :=
  D.loopMass_pos cap h₀ h₁ (fun _ ↦ one_pos)

private theorem sum_capWeight_mul_eq (lam : ℝ) (g : (Tile M → Bool) → ℝ) :
    ∑ σ, D.capWeight lam cap σ * g σ =
      switchWeight lam ^ (M ^ 2) / ‖(empty M).value lam‖ * D.loopMass lam cap g := by
  simp only [capWeight, loopMass, mul_sum, div_mul_eq_mul_div, mul_assoc]

private theorem sum_capWeight_eq (lam : ℝ) :
    ∑ σ, D.capWeight lam cap σ =
      switchWeight lam ^ (M ^ 2) / ‖(empty M).value lam‖ * D.loopMass lam cap 1 := by
  simpa only [Pi.one_apply, mul_one] using D.sum_capWeight_mul_eq cap lam 1

/-- The common switch weight and the spin partition disappear from the capped law. -/
theorem capMean_eq_loopMass_div (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (g : (Tile M → Bool) → ℝ) :
    D.capMean lam cap g = D.loopMass lam cap g / D.loopMass lam cap 1 := by
  rw [capMean, sum_capWeight_mul_eq, sum_capWeight_eq,
    mul_div_mul_left _ _ (vacuumScale_pos (M := M) h₀ h₁).ne']

/-- Separate the loop partition relative to the empty loop vacuum from the capped mean. -/
theorem loopRatio_eq_mul_capMean (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (g : (Tile M → Bool) → ℝ) :
    D.loopRatio lam cap g = D.loopRatio lam cap 1 * D.capMean lam cap g := by
  rw [capMean_eq_loopMass_div _ _ h₀ h₁, loopRatio, loopRatio, div_mul_eq_mul_div,
    mul_div_cancel₀ _ (D.loopMass_one_pos cap h₀ h₁).ne']

/-- Exact change of vacuum for a weighted partition with an arbitrary insertion. -/
theorem partition_mul_capMean_eq (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (g : (Tile M → Bool) → ℝ) :
    (∑ σ, D.capWeight lam cap σ) * D.capMean lam cap g =
      exp (vacuumLog lam M) * D.loopRatio lam cap g := by
  rw [← sum_capWeight_mul h₀ h₁, sum_capWeight_mul_eq, vacuumLog,
    exp_log ((empty M).sum_capWeight_pos id h₀ h₁), sum_capWeight_eq, loopRatio, mul_assoc,
    mul_div_cancel₀ _ ((empty M).loopMass_one_pos id h₀ h₁).ne']

/-- The leaf comparison in `LeafInputs.baseline` with baseline `vacuumLog lam M + F`.
The original signs of the point costs are used even for reflected leaves. -/
theorem leafBaseline_iff (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (r : ℕ) (G : ℝ → ℝ) (F K : ℝ) :
    (∑ σ, D.capWeight lam cap σ) *
        D.capMean lam cap (fun σ ↦ (cos lam / sin lam) ^ D.arcsAtTips r σ) *
        exp (∑ v with D.Point v, G |D.charge v|) ≤ exp (vacuumLog lam M + F + K) ↔
      D.loopRatio lam cap (fun σ ↦ (cos lam / sin lam) ^ D.arcsAtTips r σ) *
        exp (∑ v with D.Point v, G |D.charge v|) ≤ exp (F + K) := by
  rw [partition_mul_capMean_eq _ _ h₀ h₁, add_assoc, exp_add (vacuumLog lam M), mul_assoc,
    mul_le_mul_iff_right₀ (exp_pos _)]

/-- The root insertion `U T` for the chosen lattice cutoff. Point charges include `lam`. -/
def rootTilt (lam : ℝ) (r : ℕ) (σ : Tile M → Bool) : ℝ :=
  (∏ v with D.Point v, (cos (lam + D.charge v) / cos lam) ^ D.loopsAround r σ v) *
    (cos lam / sin lam) ^ D.arcsAtTips r σ

/-- The positive capped normalisation for the root in the units used by `Inputs`. -/
def rootNormalisation (lam : ℝ) (r : ℕ) : ℝ :=
  (∑ σ, D.capWeight lam cap σ) * D.capMean lam cap (D.rootTilt lam r)

theorem rootNormalisation_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (r : ℕ)
    (hp : ∀ v, D.Point v → 0 < D.charge v ∧ lam + D.charge v < π / 2) :
    0 < D.rootNormalisation cap lam r := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  rw [rootNormalisation, partition_mul_capMean_eq _ _ h₀ h₁, loopRatio]
  refine mul_pos (exp_pos _) (div_pos (D.loopMass_pos cap h₀ h₁ ?_)
    ((empty M).loopMass_one_pos id h₀ h₁))
  intro σ
  unfold rootTilt
  refine mul_pos (prod_pos ?_) (by positivity)
  intro v hv
  obtain ⟨hv₀, hv₁⟩ := hp v (mem_filter.mp hv).2
  exact pow_pos (div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hv₁⟩) hc) _

/-- The root lower bound in `Inputs.normalisation` with the same offset as the leaves. -/
theorem rootNormalisation_iff (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (r : ℕ) (F K : ℝ) :
    exp (vacuumLog lam M + F) ≤ D.rootNormalisation cap lam r * exp K ↔
      exp F ≤ D.loopRatio lam cap (D.rootTilt lam r) * exp K := by
  rw [rootNormalisation, partition_mul_capMean_eq _ _ h₀ h₁, exp_add, mul_assoc,
    mul_le_mul_iff_right₀ (exp_pos _)]

/-- The denominator multiplying the stencil is exactly the tilted loop sum in switch units. -/
theorem rootNormalisation_mul_empty (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (r : ℕ) :
    D.rootNormalisation cap lam r * ‖(empty M).value lam‖ =
      switchWeight lam ^ (M ^ 2) * D.loopMass lam cap (D.rootTilt lam r) := by
  rw [rootNormalisation, ← sum_capWeight_mul h₀ h₁, sum_capWeight_mul_eq, div_mul_eq_mul_div,
    div_mul_cancel₀ _ (norm_value_empty_pos h₀ (by linarith [pi_pos])).ne']

end Diagram
end StatMech.Tiles
