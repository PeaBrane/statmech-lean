module

public import StatMech.FK.Tiles.TransferLaw
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Zero-spin weights on the square torus

For parallel essential loops with a common signed intersection number up to orientation,
count the choices with zero total flux. Normalizing the resulting tilt of the all-loop
law gives a switch law with a uniform FK second moment on growing even squares.

The geometric identification of the flux, evenness of the essential count and the
identification with a physical spin projection are separate from this comparison.
The local limit below concerns switches, before any marked insertions or cylinder limit.
-/

@[expose] public section
noncomputable section
open Finset Real Filter
namespace StatMech.Tiles.LocalLaw
open Diagram

/-- Orientations are subsets of the loops, those carrying intersection number `s`
instead of `-s`. Count the orientations of total intersection zero. -/
def sectorCount (k : ℕ) (s : ℤ) : ℕ :=
  #{A ∈ (univ : Finset (Fin k)).powerset | (2 * (A.card : ℤ) - k) * s = 0}

/-- If the section detects the loops, exactly half must point each way. -/
theorem sectorCount_eq {k : ℕ} (hk : Even k) (s : ℤ) :
    sectorCount k s = if s = 0 then 2 ^ k else k.choose (k / 2) := by
  by_cases hs : s = 0
  · simp [sectorCount, hs]
  have hf (A : Finset (Fin k)) : (2 * (A.card : ℤ) - k) * s = 0 ↔ A.card = k / 2 := by
    rw [mul_eq_zero, or_iff_left hs]
    obtain ⟨n, hn⟩ := hk
    omega
  simp only [sectorCount, hf, ← powersetCard_eq_filter, card_powersetCard, card_univ,
    Fintype.card_fin, ite_eq_right hs]

@[simp] theorem sectorCount_zero (s : ℤ) : sectorCount 0 s = 1 := by
  simp [sectorCount_eq (show Even (0 : ℕ) by decide)]

variable {lam C : ℝ}

private theorem sector_cos_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) : 0 < cos lam :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

theorem sector_floor_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) : 0 < 1 - cos lam := by
  apply sub_pos.mpr
  simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [pi_pos] : lam ≤ π) h₀

private theorem geom_last_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    (1 - x) * x ^ k * (k + 1 : ℝ) ≤ 1 := by
  have h : (∑ _ ∈ range (k + 1), x ^ k) ≤ ∑ i ∈ range (k + 1), x ^ i :=
    sum_le_sum fun _ hi ↦ pow_le_pow_of_le_one hx hx' (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  calc
    _ = ((k + 1 : ℝ) * x ^ k) * (1 - x) := by ring
    _ ≤ (∑ i ∈ range (k + 1), x ^ i) * (1 - x) :=
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx')
    _ ≤ 1 := by rw [geom_sum_mul_neg]; exact sub_le_self _ (pow_nonneg hx _)

/-- Uniform comparison with the canonical loop weight, including the empty family.
The lower constant is positive for each fixed angle, with no uniformity at zero. -/
theorem sectorCount_bounds (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) {k : ℕ} (hk : Even k) (s : ℤ) :
    (1 - cos lam) * (2 * cos lam) ^ k ≤ (sectorCount k s : ℝ) ∧
      (sectorCount k s : ℝ) ≤ 2 ^ k := by
  have hc := sector_cos_pos h₀ h₁
  have hmid : 2 ^ k ≤ (k + 1) * k.choose (k / 2) := by
    rw [← Nat.sum_range_choose]
    simpa using (sum_le_sum (s := range (k + 1))
      (fun i _ ↦ Nat.choose_le_middle i k))
  have hb : k.choose (k / 2) ≤ sectorCount k s ∧ sectorCount k s ≤ 2 ^ k := by
    rw [sectorCount_eq hk]
    split <;> simp [Nat.choose_le_two_pow]
  refine ⟨?_, by exact_mod_cast hb.2⟩
  calc
    _ = (1 - cos lam) * cos lam ^ k * 2 ^ k := by rw [mul_pow]; ring
    _ ≤ (1 - cos lam) * cos lam ^ k * ((k + 1 : ℝ) * (k.choose (k / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hmid)
        (mul_nonneg (sector_floor_pos h₀ h₁).le (pow_nonneg hc.le _))
    _ ≤ (k.choose (k / 2) : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (geom_last_le hc.le (cos_le_one lam) k)
    _ ≤ _ := by exact_mod_cast hb.1

variable {m : ℕ} [NeZero m] {he : Even m}
  {flux : (Tile m → Bool) → ℤ}

/-- Replace each essential loop's canonical weight by the allowed orientation count. -/
def sectorTilt (lam : ℝ) (flux : (Tile m → Bool) → ℤ) (σ : Tile m → Bool) : ℝ :=
  (sectorCount (windingCount σ) (flux σ) : ℝ) / (2 * cos lam) ^ windingCount σ

theorem sectorTilt_bounds (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (σ : Tile m → Bool) (hk : Even (windingCount σ)) :
    1 - cos lam ≤ sectorTilt lam flux σ ∧
      sectorTilt lam flux σ ≤ (cos lam)⁻¹ ^ windingCount σ := by
  have hc := sector_cos_pos h₀ h₁
  have hd : 0 < (2 * cos lam) ^ windingCount σ := by positivity
  obtain ⟨hl, hu⟩ := sectorCount_bounds h₀ h₁ hk (flux σ)
  refine ⟨(le_div_iff₀ hd).mpr hl, (div_le_iff₀ hd).mpr (hu.trans_eq ?_)⟩
  rw [← mul_pow, mul_left_comm, inv_mul_cancel₀ hc.ne', mul_one]

theorem capProb_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (σ : Tile m → Bool) :
    0 < capProb lam σ :=
  div_pos ((empty m).capWeight_pos id h₀ h₁ σ) ((empty m).sum_capWeight_pos id h₀ h₁)

/-- Lower bound for the projected partition function relative to the all-loop one. -/
theorem sectorMass_lower (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hk : ∀ σ : Tile m → Bool, Even (windingCount σ)) :
    1 - cos lam ≤ mean (capProb lam) (sectorTilt lam flux) := by
  have ht : ∑ σ : Tile m → Bool, capProb lam σ = 1 := by
    simp only [capProb, ← sum_div, div_self ((empty m).sum_capWeight_pos id h₀ h₁).ne']
  calc
    _ = ∑ σ : Tile m → Bool, capProb lam σ * (1 - cos lam) := by rw [← sum_mul, ht, one_mul]
    _ ≤ _ := sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
      (sectorTilt_bounds h₀ h₁ σ (hk σ)).1 (capProb_pos h₀ h₁ σ).le

/-- The projected switch probabilities, normalized with their own partition function. -/
def sectorLaw (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (flux : (Tile m → Bool) → ℤ)
    (hk : ∀ σ : Tile m → Bool, Even (windingCount σ)) : FiniteLaw (Tile m → Bool) :=
  FiniteLaw.ofWeights (fun σ ↦ capProb lam σ * sectorTilt lam flux σ)
    (fun σ ↦ mul_nonneg (capProb_pos h₀ h₁ σ).le
      ((sector_floor_pos h₀ h₁).le.trans (sectorTilt_bounds h₀ h₁ σ (hk σ)).1))
    ((sector_floor_pos h₀ h₁).trans_le (sectorMass_lower h₀ h₁ hk))

theorem sectorLaw_prob (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hk : ∀ σ : Tile m → Bool, Even (windingCount σ)) (σ : Tile m → Bool) :
    (sectorLaw h₀ h₁ flux hk).prob σ =
      capProb lam σ * sectorTilt lam flux σ / mean (capProb lam) (sectorTilt lam flux) := rfl

/-- The projected law is translation invariant if the section's zero-intersection
test is. Reversing the convention for the common orientation has no effect. -/
theorem sectorLaw_invariant (he : Even m) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hk : ∀ σ : Tile m → Bool, Even (windingCount σ))
    (hf : ∀ v σ, flux (shift v σ) = 0 ↔ flux σ = 0) :
    Invariant (sectorLaw h₀ h₁ flux hk).prob := by
  intro v σ
  have hc := sector_cos_pos h₀ h₁
  have hw : windingCount (shift v σ) = windingCount σ := by
    have h := empty_weight_shift he hc v σ
    rw [empty_loops_shift he] at h
    have hi : 1 < (cos lam)⁻¹ := (one_lt_inv₀ hc).mpr (sub_pos.mp (sector_floor_pos h₀ h₁))
    exact (pow_right_strictMono₀ hi).injective (mul_left_cancel₀ (by positivity) h)
  simp only [sectorLaw_prob, capProb_invariant he lam v σ, sectorTilt, hw, sectorCount_eq (hk σ), hf]

private theorem capProb_le_checker (he : Even m) (hm : 16 ≤ m)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (σ : Tile m → Bool) :
    capProb lam σ ≤ (2 * cos lam) ^ 2 * checkerWeight lam he σ := by
  have h := ((empty_checker_reference he hm).comparison h₀ h₁
    (fun τ ↦ if τ = σ then 1 else 0) (fun _ ↦ by split <;> simp)).1
  rw [← mean_capProb, mean, bondMean_eq_checker_sum] at h
  simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using h

/-- Second moment of the normalized projected density relative to checkerboard FK.
Only the seam-tail constant and the angle enter the bound. -/
theorem sectorDensity_sq_le (ht : SeamTails lam C he) (hm : 16 ≤ m)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C)
    (hk : ∀ σ : Tile m → Bool, Even (windingCount σ)) :
    (empty m).bondMean lam id (checker he 0)
      (fun σ ↦ ((sectorLaw h₀ h₁ flux hk).prob σ / checkerWeight lam he σ) ^ 2) ≤
      24 * C * (2 * cos lam) ^ 4 / (1 - cos lam) ^ 2 := by
  let T := fun σ : Tile m → Bool ↦ (cos lam)⁻¹ ^ windingCount σ
  let S := sectorTilt lam flux
  let Z := mean (capProb lam) S
  have hf := sector_floor_pos h₀ h₁
  have hz : 1 - cos lam ≤ Z := sectorMass_lower h₀ h₁ hk
  have hmom : mean (capProb lam) (fun σ ↦ T σ ^ 2) ≤ 24 * C * (2 * cos lam) ^ 2 := by
    rw [mean_capProb]
    exact ht.moment hm h₀ h₁ hC
  calc
    _ ≤ (2 * cos lam) ^ 2 / (1 - cos lam) ^ 2 * mean (capProb lam) (fun σ ↦ T σ ^ 2) := by
      rw [bondMean_eq_checker_sum, mean, mul_sum]
      refine sum_le_sum fun σ _ ↦ ?_
      have hq := checkerWeight_pos he h₀ h₁ σ
      have hp := capProb_pos h₀ h₁ σ
      have hratio := (div_le_iff₀ hq).mpr (capProb_le_checker he hm h₀ h₁ σ)
      have hs : 1 - cos lam ≤ S σ ∧ S σ ≤ T σ := sectorTilt_bounds h₀ h₁ σ (hk σ)
      have ht' : S σ ^ 2 / Z ^ 2 ≤ T σ ^ 2 / (1 - cos lam) ^ 2 :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (hf.le.trans hs.1) hs.2 _)
          (by positivity) (pow_le_pow_left₀ hf.le hz _)
      rw [sectorLaw_prob]
      calc
        _ = capProb lam σ * ((capProb lam σ / checkerWeight lam he σ) *
              (S σ ^ 2 / Z ^ 2)) := by
          dsimp [Z, S]
          have hZ := hf.trans_le hz
          dsimp [Z, S] at hZ
          field_simp
        _ ≤ capProb lam σ * ((2 * cos lam) ^ 2 * (T σ ^ 2 / (1 - cos lam) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hratio ht' (by positivity) (sq_nonneg _)) hp.le
        _ = _ := by ring
    _ ≤ (2 * cos lam) ^ 2 / (1 - cos lam) ^ 2 * (24 * C * (2 * cos lam) ^ 2) :=
      mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = _ := by ring

/-- The same uniform comparison for an arbitrary absolute test on switches. -/
theorem sectorMean_abs_le (ht : SeamTails lam C he) (hm : 16 ≤ m)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C)
    (hk : ∀ σ : Tile m → Bool, Even (windingCount σ)) (X : (Tile m → Bool) → ℝ) :
    mean (sectorLaw h₀ h₁ flux hk).prob (fun σ ↦ |X σ|) ≤
      √(24 * C * (2 * cos lam) ^ 4 / (1 - cos lam) ^ 2) *
        √((empty m).bondMean lam id (checker he 0) (fun σ ↦ X σ ^ 2)) := by
  have h := sectorDensity_sq_le (flux := flux) ht hm h₀ h₁ hC hk
  rw [bondMean_eq_checker_sum] at h ⊢
  have hq := checkerWeight_pos he h₀ h₁
  have hh := mean_abs_le_of_density (q := checkerWeight lam he)
    (ρ := fun σ ↦ (sectorLaw h₀ h₁ flux hk).prob σ / checkerWeight lam he σ)
    (fun σ ↦ (hq σ).le) h X
  simpa only [mean, mul_div_cancel₀ _ (hq _).ne'] using hh

variable {α : Type*} {l : Filter α} {M : α → ℕ} [∀ i, NeZero (M i)]
  {even : ∀ i, Even (M i)} {ν : (Plane → ℝ) → ℝ}

/-- Local convergence of the projected switch law on growing even square tori.
The reference hypotheses are those for the unprojected transfer. The projected
probabilities must be invariant, for instance by `sectorLaw_invariant`. -/
theorem Converges.empty_sector (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hM : Tendsto M l atTop)
    (hμ : Converges l M (fun i ↦ (empty (M i)).bondMean lam id (checker (even i) 0)) ν)
    (hv : VarianceDecay ν) (hC : 0 ≤ C) (ht : ∀ᶠ i in l, SeamTails lam C (even i))
    (s : ∀ i, (Tile (M i) → Bool) → ℤ)
    (hk : ∀ i (σ : Tile (M i) → Bool), Even (windingCount σ))
    (hi : ∀ᶠ i in l, Invariant (sectorLaw h₀ h₁ (s i) (hk i)).prob) :
    Converges l M (fun i ↦ mean (sectorLaw h₀ h₁ (s i) (hk i)).prob) ν := by
  apply hμ.transfer hv (C := √(24 * C * (2 * cos lam) ^ 4 / (1 - cos lam) ^ 2))
  · filter_upwards [hi] with i hi'
    exact ⟨(sectorLaw h₀ h₁ (s i) (hk i)).nonneg, (sectorLaw h₀ h₁ (s i) (hk i)).total, hi'⟩
  filter_upwards [hM.eventually (eventually_ge_atTop 16), ht] with i hm ht'
  exact sectorMean_abs_le ht' hm h₀ h₁ hC (hk i)

end StatMech.Tiles.LocalLaw
