module

public import StatMech.FK.Tiles.PatchGrid
public import StatMech.FK.Tiles.SlitComparison
public import StatMech.FK.Tiles.VacuumWinding
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt

/-!
# The winding tilt relative to the checkerboard FK law

On the empty square torus, twelve squares along the seams suffice for the second
moment of the winding tilt. A single fixed passage-tail rate under the induced FK
law gives a volume-independent bound for the density of the unprojected arrow law.
All observables here are functions of the switches, after summing orientations.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {lam C : ℝ} {he : Even M}

/-- The empty torus has comparison exponent two, with neither tips nor marks. -/
theorem empty_checker_reference (he : Even M) (hM : 16 ≤ M) :
    (empty M).Reference id (checker he 0) 2 := by
  have hr : (empty M).Regular 1 := by
    constructor
    · exact he
    · simpa using hM
    all_goals simp [empty, Mark, Point, charge]
  have hc : (empty M).Caps id := by constructor <;> simp [empty]
  have hf : (empty M).FiniteSlits := by simp [FiniteSlits, empty]
  exact slit_reference hr hc hf (by simp [tipEnds, Mark, empty])

/-- The grid with no wall or string patches, leaving six squares per seam. -/
def seamPatch (M : ℕ) : Fin 12 → PassagePatch M :=
  patchGrid 0 M (fun i : Fin 0 ↦ Fin.elim0 i)

private theorem seam_cover (hM : 8 ≤ M) : (empty M).PassageCover 0 (seamPatch M) := by
  have h : (empty M).PassageCover M (seamPatch M) :=
    passageCover_patchGridOfBoxes (B := 0) hM le_rfl (fun i : Fin 0 ↦ Fin.elim0 i)
      (by simp [empty])
  exact ⟨by simp [empty], h.vertical, h.horizontal⟩

/-- Only marginal passage tails under the checkerboard FK law are required. -/
def SeamTails (lam C : ℝ) (he : Even M) : Prop :=
  ∀ i (k : ℕ), (empty M).bondMean lam id (checker he 0)
    (fun σ ↦ if k ≤ (empty M).patchCount (seamPatch M i) σ then 1 else 0) ≤
    C * exp (-((PassageCover.rate lam 2 12 + log 2) * k))

/-- The winding tilt squared under the all-loop law. The comparison cost is paid
once to transfer the passage tails from FK. -/
theorem SeamTails.moment (ht : SeamTails lam C he) (hM : 16 ≤ M)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C) :
    (empty M).capMean lam id (fun σ ↦ ((cos lam)⁻¹ ^ windingCount σ) ^ 2) ≤
      24 * C * (2 * cos lam) ^ 2 := by
  have ref := empty_checker_reference he hM
  have ht' (i : Fin 12) (k : ℕ) : (empty M).capMean lam id
      (fun σ ↦ if k ≤ (empty M).patchCount (seamPatch M i) σ then 1 else 0) ≤
      (2 * cos lam) ^ 2 * C * exp (-((PassageCover.rate lam 2 12 + log 2) * k)) := by
    rw [mul_assoc]
    exact ref.transfer h₀ h₁ (fun σ ↦ by split <;> simp)
      (mul_le_mul_of_nonneg_left (ht i k) (sq_nonneg _))
  have hm := (seam_cover (M := M) (by omega)).moment_le (cap := id) h₀ h₁
    (by norm_num : (0 : ℝ) < 2) (le_of_eq (Fintype.card_fin 12))
    (show 0 ≤ 2 * ((2 * cos lam) ^ 2 * C) by positivity)
    (fun i ↦ (empty M).patchCount (seamPatch M i)) (fun _ _ ↦ le_rfl)
    (fun i ↦ capMean_exp_le_of_tail h₀ h₁ (by positivity) _ _ (ht' i))
  refine (capMean_mono h₀ h₁ id (fun σ ↦ ?_)).trans (hm.trans_eq (by push_cast; ring))
  have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
  rw [cos_pi_div_three] at hc
  have hs := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hd : (cos lam)⁻¹ ≤ 2 / sin lam := by
    rw [← one_div, div_le_div_iff₀ (by linarith) hs]
    linarith [sin_le_one lam]
  rw [windingCount_eq_passages, show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num,
    mul_comm ((2 : ℕ) : ℝ), ← Nat.cast_mul, rpow_natCast, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hd _) _

/-- The probability of a switch choice after summing all orientations without a
flux projection. The normalization is already included in `capWeight`. -/
def arrowWeight (lam : ℝ) (σ : Tile M → Bool) : ℝ :=
  (empty M).capWeight lam id σ * (cos lam)⁻¹ ^ windingCount σ

/-- Empty unprojected arrow expectation on switches. -/
def arrowMean (lam : ℝ) (X : (Tile M → Bool) → ℝ) : ℝ :=
  ∑ σ, arrowWeight lam σ * X σ

theorem arrowWeight_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (σ : Tile M → Bool) :
    0 < arrowWeight lam σ := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  exact mul_pos ((empty M).capWeight_pos id h₀ h₁ σ) (by positivity)

theorem arrowMean_one (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    arrowMean (M := M) lam 1 = 1 := by
  simpa only [arrowMean, arrowWeight, Pi.one_apply, mul_one] using
    sum_capWeight_winding he h₀ h₁

/-- The induced checkerboard FK probability of an individual switch configuration. -/
def checkerWeight (lam : ℝ) (he : Even M) (σ : Tile M → Bool) : ℝ :=
  ((empty M).network id (checker he 0)).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2)
    ((switchEquiv (checker he 0)).symm σ) / (empty M).fkSum lam id (checker he 0) univ 1

theorem checkerWeight_pos (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (σ : Tile M → Bool) : 0 < checkerWeight lam he σ := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  refine div_pos ?_ ((empty M).fkSum_one_pos id (checker he 0) h₀ h₁ univ univ_nonempty)
  simp only [Network.fkMass, Network.bondMass, prod_const]
  positivity

theorem bondMean_eq_checker_sum (lam : ℝ) (he : Even M) (X : (Tile M → Bool) → ℝ) :
    (empty M).bondMean lam id (checker he 0) X = ∑ σ, checkerWeight lam he σ * X σ := by
  rw [← (switchEquiv (checker he 0)).sum_comp]
  simp only [checkerWeight, Equiv.symm_apply_apply, div_mul_eq_mul_div, ← sum_div]
  rfl

/-- Tails of disjoint raw passages across buffered squares imply the required seam
tails. Only squares on the scale of the torus with room for an outer collar enter. -/
theorem SeamTails.of_raw (hM : 8 ≤ M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (ht : ∀ (v : Tile M) (s : ℕ), M ≤ 12 * s → 6 * s < M → ∀ k : ℕ,
      (empty M).bondMean lam id (checker he 0)
        (fun σ ↦ if (empty M).rawPassages (.square v s) σ k then 1 else 0) ≤
        C * exp (-((PassageCover.rate lam 2 12 + log 2) * k))) : SeamTails lam C he := by
  intro i k
  obtain ⟨n, v, s, hn, hp, hs, -, hm⟩ := patchGrid_clearance (B := 0) hM le_rfl
    (fun i : Fin 0 ↦ (Fin.elim0 i : Tile M)) i
  have en : n = M := hn.elim id id
  subst n
  refine le_trans ?_ (ht v s hs hm k)
  rw [bondMean_eq_checker_sum, bondMean_eq_checker_sum]
  refine sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (checkerWeight_pos he h₀ h₁ σ).le
  rw [seamPatch, hp]
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (rawPassages_of_patchCount (fun _ ↦ rfl) h)).elim
  · exact zero_le_one
  · exact le_rfl

/-- Density of the unprojected arrow switch law relative to the induced FK law. -/
def windingDensity (lam : ℝ) (he : Even M) (σ : Tile M → Bool) : ℝ :=
  arrowWeight lam σ / checkerWeight lam he σ

theorem bondMean_windingDensity (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (X : (Tile M → Bool) → ℝ) :
    (empty M).bondMean lam id (checker he 0) (fun σ ↦ windingDensity lam he σ * X σ) =
      arrowMean lam X := by
  rw [bondMean_eq_checker_sum, arrowMean]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [windingDensity, ← mul_assoc, mul_div_cancel₀ _ (checkerWeight_pos he h₀ h₁ σ).ne']

private theorem empty_mass_le_one (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    ∑ σ, (empty M).capWeight lam id σ ≤ 1 := by
  have h := (exp_vacuumLog_lt_one he h₀ h₁).le
  rwa [vacuumLog, exp_log ((empty M).sum_capWeight_pos id h₀ h₁)] at h

private theorem windingDensity_le (he : Even M) (hM : 16 ≤ M)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (σ : Tile M → Bool) :
    windingDensity lam he σ ≤ (2 * cos lam) ^ 2 * (cos lam)⁻¹ ^ windingCount σ := by
  have h := ((empty_checker_reference he hM).comparison h₀ h₁
    (fun τ ↦ if τ = σ then 1 else 0) (fun _ ↦ by split <;> simp)).1
  rw [capMean, bondMean_eq_checker_sum] at h
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hb := (le_div_self ((empty M).capWeight_pos id h₀ h₁ σ).le
    ((empty M).sum_capWeight_pos id h₀ h₁) (empty_mass_le_one he h₀ h₁)).trans h
  rw [windingDensity, div_le_iff₀ (checkerWeight_pos he h₀ h₁ σ), arrowWeight,
    mul_right_comm ((2 * cos lam) ^ 2)]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- Uniform second moment of the actual density. Each of the two factors of
`(2 * cos lam) ^ 2` comes from one checkerboard comparison. -/
theorem windingDensity_sq_le (ht : SeamTails lam C he) (hM : 16 ≤ M)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C) :
    (empty M).bondMean lam id (checker he 0) (fun σ ↦ windingDensity lam he σ ^ 2) ≤
      24 * C * (2 * cos lam) ^ 4 := by
  let T := fun σ : Tile M → Bool ↦ (cos lam)⁻¹ ^ windingCount σ
  calc
    _ = arrowMean lam (windingDensity lam he) := by
      simp only [sq]
      exact bondMean_windingDensity he h₀ h₁ _
    _ ≤ (2 * cos lam) ^ 2 * ∑ σ, (empty M).capWeight lam id σ * T σ ^ 2 := by
      rw [arrowMean, mul_sum]
      refine sum_le_sum fun σ _ ↦ ?_
      refine (mul_le_mul_of_nonneg_left (windingDensity_le he hM h₀ h₁ σ)
        (arrowWeight_pos h₀ h₁ σ).le).trans_eq ?_
      unfold arrowWeight T
      ring
    _ ≤ (2 * cos lam) ^ 2 * (24 * C * (2 * cos lam) ^ 2) := by
      rw [sum_capWeight_mul h₀ h₁]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (mul_le_of_le_one_left (capMean_nonneg h₀ h₁ id (fun _ ↦ sq_nonneg _))
        (empty_mass_le_one he h₀ h₁)).trans (ht.moment hM h₀ h₁ hC)
    _ = _ := by ring

/-- The unprojected arrow expectation of any absolute test observable is bounded
by its FK root mean square with a factor independent of the torus size. -/
theorem arrowMean_abs_le (ht : SeamTails lam C he) (hM : 16 ≤ M)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C) (X : (Tile M → Bool) → ℝ) :
    arrowMean lam (fun σ ↦ |X σ|) ≤
      (2 * cos lam) ^ 2 * √(24 * C) *
        √((empty M).bondMean lam id (checker he 0) (fun σ ↦ X σ ^ 2)) := by
  let w := checkerWeight lam he
  let ρ := windingDensity lam he
  have hw (σ) : 0 ≤ w σ := (checkerWeight_pos he h₀ h₁ σ).le
  have hmul (σ) : √(w σ) * ρ σ * (√(w σ) * |X σ|) = w σ * (ρ σ * |X σ|) := by
    rw [mul_mul_mul_comm, mul_self_sqrt (hw σ)]
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun σ ↦ √(w σ) * ρ σ)
    (fun σ ↦ √(w σ) * |X σ|)
  simp only [hmul, mul_pow, sq_sqrt (hw _), sq_abs] at h
  rw [← bondMean_windingDensity he h₀ h₁, bondMean_eq_checker_sum, bondMean_eq_checker_sum]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  have hb := windingDensity_sq_le ht hM h₀ h₁ hC
  rw [bondMean_eq_checker_sum] at hb
  refine (sqrt_le_sqrt hb).trans_eq ?_
  rw [mul_comm (24 * C), show (2 * cos lam) ^ 4 = ((2 * cos lam) ^ 2) ^ 2 by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq (sq_nonneg _)]

end StatMech.Tiles.Diagram
