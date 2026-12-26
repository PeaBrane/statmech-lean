module

public import StatMech.FK.Tiles.BondComparison
import Mathlib.Algebra.BigOperators.Option

/-!
# Single-site moments for the leaf estimates

Each marked bank and each distant point counts once. The tip weight is one further
factor. Moments of order `2 * J` control the second moment of the entire product if
there are at most `J` factors, even when some can vanish. Only the tip weight needs
a reciprocal moment. All estimates use a single FK law.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M} {σ : Tile M → Bool}
    {lam C : ℝ} {J r : ℕ}

private theorem prod_sq_le_one_add_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (hJ : s.card ≤ J) (x : ι → ℝ) :
    (∏ i ∈ s, x i) ^ 2 ≤ 1 + ∑ i ∈ s, x i ^ (2 * J) := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image s (fun j ↦ x j ^ 2) hs
  have hsum : ∀ j ∈ s, 0 ≤ x j ^ (2 * J) := fun j _ ↦ by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  rw [← prod_pow]
  refine (prod_le_prod₀ (fun j _ ↦ sq_nonneg (x j)) hmax).trans ?_
  rw [prod_const]
  rcases le_total (x i ^ 2) 1 with h | h
  · exact (pow_le_one₀ (sq_nonneg _) h).trans (le_add_of_nonneg_right (sum_nonneg hsum))
  · refine (pow_le_pow_right₀ h hJ).trans ?_
    rw [← pow_mul]
    exact (single_le_sum hsum hi).trans (le_add_of_nonneg_left zero_le_one)

private theorem moment_mass_nonneg (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (W : Finset (Tile M)) :
    0 ≤ (D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) W := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [Network.fkMass, Network.bondMass, prod_const]
  positivity

private theorem bondMean_prod_sq_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (hJ : s.card ≤ J) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C)
    (X : ι → (Tile M → Bool) → ℝ)
    (hm : ∀ i ∈ s, D.bondMean lam cap σ (fun τ ↦ X i τ ^ (2 * J)) ≤ C) :
    D.bondMean lam cap σ (fun τ ↦ (∏ i ∈ s, X i τ) ^ 2) ≤ 1 + J * C := by
  have hz := D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty
  have hp : D.fkSum lam cap σ univ (fun τ ↦ (∏ i ∈ s, X i τ) ^ 2) ≤
      D.fkSum lam cap σ univ 1 + ∑ i ∈ s, D.fkSum lam cap σ univ (fun τ ↦ X i τ ^ (2 * J)) := by
    simp only [fkSum, Pi.one_apply]
    rw [sum_comm (s := s), ← sum_add_distrib]
    refine sum_le_sum fun W _ ↦ ?_
    rw [← mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (prod_sq_le_one_add_sum hs hJ _) (moment_mass_nonneg h₀ h₁ W)
  refine (div_le_div_of_nonneg_right hp hz.le).trans ?_
  simp only [bondMean, div_eq_mul_inv] at hm
  rw [add_div, div_self hz.ne', div_eq_mul_inv, sum_mul]
  refine add_le_add le_rfl ((sum_le_sum hm).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) hC

/-- A single high moment at each marked bank, point and at the tips together suffices
for the square estimate. No independence or lower bound on any factor is required. -/
theorem bondMean_localFactor_sq_le (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hJ : D.sites.card + 1 ≤ J) (hC : 0 ≤ C)
    (hs : ∀ i ∈ D.sites, D.bondMean lam cap σ (fun τ ↦ D.siteFactor lam r i τ ^ (2 * J)) ≤ C)
    (ht : D.bondMean lam cap σ
      (fun τ ↦ ((cos lam / sin lam) ^ D.arcsAtTips r τ) ^ (2 * J)) ≤ C) :
    D.bondMean lam cap σ (fun τ ↦ D.localFactor lam r τ ^ 2) ≤ 1 + J * C := by
  let X := fun i : Option (Flag M ⊕ Tile M) ↦
    i.elim (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) (D.siteFactor lam r)
  have eq : D.localFactor lam r = fun τ ↦ ∏ i ∈ D.sites.insertNone, X i τ := by
    funext τ
    simp only [localFactor, prod_insertNone, X, Option.elim, sites, prod_disjSum, siteFactor]
    ac_rfl
  rw [eq]
  refine bondMean_prod_sq_le insertNone_nonempty (by rwa [card_insertNone]) h₀ h₁ hC X ?_
  exact forall_mem_insertNone.mpr ⟨ht, hs⟩

private theorem one_le_bondMean_mul_inv (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    {X : (Tile M → Bool) → ℝ} (hx : ∀ τ, 0 < X τ) :
    1 ≤ D.bondMean lam cap σ X * D.bondMean lam cap σ (fun τ ↦ (X τ)⁻¹) := by
  have hz := D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty
  rw [bondMean, bondMean, div_mul_div_comm, ← sq, one_le_div (pow_pos hz _)]
  simp only [fkSum, Pi.one_apply, mul_one]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun W _ ↦ mul_nonneg (moment_mass_nonneg h₀ h₁ W) (hx _).le)
    (fun W _ ↦ mul_nonneg (moment_mass_nonneg h₀ h₁ W) (inv_nonneg.mpr (hx _).le)) fun W _ ↦ ?_
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (hx _).ne', mul_one, sq]

/-- The positive tip weight has a polynomial lower bound whenever its reciprocal
has the corresponding polynomial upper bound in the same FK law. -/
theorem bondMean_tips_ge (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (ht : D.bondMean lam cap σ (fun τ ↦ (sin lam / cos lam) ^ D.arcsAtTips r τ) ≤ exp C) :
    exp (-C) ≤ D.bondMean lam cap σ (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  let X := fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ
  have hx : ∀ τ, 0 < X τ := fun _ ↦ pow_pos (div_pos hc hs) _
  have hm : 0 ≤ D.bondMean lam cap σ X :=
    div_nonneg (sum_nonneg fun W _ ↦ mul_nonneg (moment_mass_nonneg h₀ h₁ W) (hx _).le)
      (D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty).le
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  refine (one_le_bondMean_mul_inv (D := D) (cap := cap) (σ := σ) h₀ h₁ hx).trans
    (mul_le_mul_of_nonneg_left ?_ hm)
  simpa only [X, ← inv_pow, inv_div] using ht

/-- The `square` and `tips` inequalities of `LeafData`, with the same comparison factor
and polynomial exponent. The logarithmic allowance pays for the number of factors
and the deficit of the reference smoothing. -/
theorem bondMean_leaf_moments {A L K : ℝ} {n h : ℕ}
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hA : 0 ≤ A) (hJ : D.sites.card + 1 ≤ J)
    (hs : ∀ i ∈ D.sites, D.bondMean lam cap σ (fun τ ↦ D.siteFactor lam r i τ ^ (2 * J)) ≤
      exp (A * log n + L))
    (ht : D.bondMean lam cap σ (fun τ ↦ ((cos lam / sin lam) ^ D.arcsAtTips r τ) ^ (2 * J)) ≤
      exp (A * log n + L))
    (hi : D.bondMean lam cap σ (fun τ ↦ (sin lam / cos lam) ^ D.arcsAtTips r τ) ≤
      exp (A * log n + L))
    (hK : log (1 + J * exp L) + h * log (2 * cos lam) ≤ K) :
    (2 * cos lam) ^ h * D.bondMean lam cap σ (fun τ ↦ D.localFactor lam r τ ^ 2) ≤
      exp (A * log n + K) ∧
    (2 * cos lam) ^ h * exp (-(A * log n + K)) ≤
      D.bondMean lam cap σ (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hd := mul_pos two_pos hc
  have he : 0 < 1 + J * exp L := by positivity
  constructor
  · have hsquare := bondMean_localFactor_sq_le h₀ h₁ hJ (exp_pos _).le hs ht
    have hp : 1 + J * exp (A * log n + L) ≤ exp (A * log n + log (1 + J * exp L)) := by
      rw [exp_add, exp_add, exp_log he, mul_add, mul_one, mul_left_comm (exp (A * log n))]
      exact add_le_add (one_le_exp (mul_nonneg hA (log_natCast_nonneg n))) le_rfl
    refine (mul_le_mul_of_nonneg_left (hsquare.trans hp) (pow_nonneg hd.le h)).trans ?_
    rw [← exp_log hd, ← exp_nat_mul, ← exp_add, exp_le_exp]
    linarith
  · have hj : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
    have hl : L ≤ log (1 + J * exp L) := by
      rw [← exp_le_exp, exp_log he]
      exact (le_mul_of_one_le_left (exp_pos L).le hj).trans (le_add_of_nonneg_left zero_le_one)
    refine le_trans ?_ (bondMean_tips_ge h₀ h₁ hi)
    rw [← exp_log hd, ← exp_nat_mul, ← exp_add, exp_le_exp]
    linarith

end StatMech.Tiles.Diagram
