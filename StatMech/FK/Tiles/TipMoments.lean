module

public import StatMech.FK.Tiles.BankMoments
public import StatMech.FK.Tiles.TipLocalization
import Mathlib.Algebra.BigOperators.Field

/-!
# Polynomial moments for the product of tip weights

Localize small arcs on the opposite bank of each tip. Four classes of dyadic shells
control each tip separately. Bounding the aggregate count by the largest count times
the number of tips works even when the shells of different tips overlap.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {n r J : ℕ} {lam t C : ℝ}
    {cap : Flag M → Flag M} {σ : Tile M → Bool}

/-- With at most `J` tips, the exponential rate for each tip is multiplied by `J`.
The extra unit in the sum covers diagrams without tips. -/
private theorem tip_exp_le_one_add_sum (ht : 0 ≤ t) (hT : D.tipEnds.card ≤ J)
    (Z : Flag M → ℕ) {N : ℕ} (hN : N ≤ ∑ f ∈ D.tipEnds, Z f) :
    exp (t * N) ≤ 1 + ∑ f ∈ D.tipEnds, exp (t * J * Z f) := by
  rcases D.tipEnds.eq_empty_or_nonempty with he | hn
  · simp [he] at hN
    simp [he, hN]
  obtain ⟨f, hf, hmax⟩ := exists_max_image _ Z hn
  have hz : N ≤ J * Z f := by
    refine (hN.trans (sum_le_sum hmax)).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hT
  have hz' : (N : ℝ) ≤ J * (Z f : ℝ) := by exact_mod_cast hz
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz' ht)).trans ?_
  rw [← mul_assoc]
  exact (single_le_sum (f := fun g ↦ exp (t * J * Z g)) (fun _ _ ↦ (exp_pos _).le) hf).trans
    (le_add_of_nonneg_left zero_le_one)

private theorem bondMean_le_of_tip_sum {B : ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hT : D.tipEnds.card ≤ J) (hB : 0 ≤ B) (X : (Tile M → Bool) → ℝ)
    (F : Flag M → (Tile M → Bool) → ℝ) (hx : ∀ τ, X τ ≤ 1 + ∑ f ∈ D.tipEnds, F f τ)
    (hf : ∀ f ∈ D.tipEnds, D.bondMean lam cap σ (F f) ≤ exp B) :
    D.bondMean lam cap σ X ≤ exp (B + log (1 + (J : ℝ))) := by
  have hz := D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty
  have hp : D.fkSum lam cap σ univ X ≤ D.fkSum lam cap σ univ 1 +
      ∑ f ∈ D.tipEnds, D.fkSum lam cap σ univ (F f) := by
    simp only [fkSum, Pi.one_apply]
    rw [sum_comm (s := D.tipEnds), ← sum_add_distrib]
    refine sum_le_sum fun W _ ↦ ?_
    rw [← mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left (hx _) ?_
    simpa [fkSum] using (D.fkSum_one_pos cap σ h₀ h₁ {W} (singleton_nonempty W)).le
  refine (div_le_div_of_nonneg_right hp hz.le).trans ?_
  rw [add_div, div_self hz.ne', sum_div, exp_add, exp_log (by positivity), mul_comm (exp B),
    add_mul, one_mul]
  refine add_le_add (one_le_exp hB) ((sum_le_sum hf).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (exp_pos _).le

/-- The aggregate tip count has an exponential moment at rate `t` from one raw passage
tail rate on the opposite banks. The polynomial exponent is independent of the tip count
once the tail prefactor `C` is fixed. -/
theorem bondMean_exp_arcsAtTips_le_of_tails (hD : D.Regular r) (hr : r ≤ n)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (ht : 0 ≤ t) (hT : D.tipEnds.card ≤ J) (hC : 1 ≤ C)
    (hraw : ∀ f ∈ D.tipEnds, BankShell.Tails D lam cap σ r (opp f) (t * J * 4 + log 2) C) :
    D.bondMean lam cap σ (fun τ ↦ exp (t * D.arcsAtTips r τ)) ≤
      exp ((log 2)⁻¹ * log (2 * C) * log n + (t * J * 4 + log 4 + log (1 + (J : ℝ)))) := by
  let Z (f : Flag M) (τ : Tile M → Bool) :=
    4 + ∑ j ∈ range (Nat.log 2 r - 1), BankShell.rawCount D (opp f) j τ
  have hL : 1 ≤ 2 * C := by linarith
  have hB : 0 ≤ (log 2)⁻¹ * log (2 * C) * log n + (t * J * 4 + log 4) :=
    add_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (log_nonneg (by norm_num)))
      (log_nonneg hL)) (log_natCast_nonneg n))
      (add_nonneg (by positivity) (log_nonneg (by norm_num)))
  rw [← add_assoc]
  refine bondMean_le_of_tip_sum h₀ h₁ hT hB _ (fun f τ ↦ exp (t * J * Z f τ))
    (fun τ ↦ tip_exp_le_one_add_sum ht hT (fun f ↦ Z f τ) (arcsAtTips_le_rawCounts hD τ)) ?_
  intro f hf
  have hm := BankShell.Tails.moment (hraw f hf) h₀ h₁ (zero_le_one.trans hC) hD.size
  refine (bondMean_exp_le_of_shells (b := 4) (d := 1) (L := 2 * C) h₀ h₁
    (mul_nonneg ht (Nat.cast_nonneg J)) hL (by decide) (BankShell.group D (opp f) hD.size)
    (BankShell.length_le D (opp f) hD.size hr) (by simpa using hm) (Z f)
    (fun τ ↦ by rw [one_mul, BankShell.sum_total])).trans_eq ?_
  push_cast
  congr 1
  ring

/-- One raw passage rate sufficient for both the order `2 * J` and the inverse first moment. -/
def tipRate (lam : ℝ) (J : ℕ) : ℝ :=
  ((2 * J : ℕ) : ℝ) * log (2 / sin lam) * J * 4 + log 2

/-- Constant term in the logarithmic moment bound, accounting for the four mesh-scale
exceptions per tip, four classes of scales and the sum over at most `J` tips. -/
def tipLoss (lam : ℝ) (J : ℕ) : ℝ :=
  ((2 * J : ℕ) : ℝ) * log (2 / sin lam) * J * 4 + log 4 + log (1 + (J : ℝ))

/-- Both tip estimates used in the leaf moment bounds, under a single FK law. Throughout
the angle range, `2 / sin lam` dominates both the cotangent and its reciprocal. -/
theorem bondMean_tips_le_of_tails (hD : D.Regular r) (hr : r ≤ n)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hJ : 1 ≤ J) (hT : D.tipEnds.card ≤ J) (hC : 1 ≤ C)
    (ht : ∀ f ∈ D.tipEnds, BankShell.Tails D lam cap σ r (opp f) (tipRate lam J) C) :
    D.bondMean lam cap σ (fun τ ↦ ((cos lam / sin lam) ^ D.arcsAtTips r τ) ^ (2 * J)) ≤
      exp ((log 2)⁻¹ * log (2 * C) * log n + tipLoss lam J) ∧
    D.bondMean lam cap σ (fun τ ↦ (sin lam / cos lam) ^ D.arcsAtTips r τ) ≤
      exp ((log 2)⁻¹ * log (2 * C) * log n + tipLoss lam J) := by
  have hs := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
  rw [cos_pi_div_three] at hc
  have hc' : 0 < cos lam := by linarith
  have h2 : 2 ≤ 2 / sin lam := by rw [le_div_iff₀ hs]; linarith [sin_le_one lam]
  have hbase : 1 ≤ 2 / sin lam := by linarith
  have he := bondMean_exp_arcsAtTips_le_of_tails hD hr h₀ h₁
    (mul_nonneg (Nat.cast_nonneg (2 * J)) (log_nonneg hbase)) hT hC ht
  have bound {x : ℝ} {q : ℕ} (hx : 0 ≤ x) (h : x ≤ 2 / sin lam) (hq : q ≤ 2 * J) :
      D.bondMean lam cap σ (fun τ ↦ (x ^ D.arcsAtTips r τ) ^ q) ≤
        exp ((log 2)⁻¹ * log (2 * C) * log n + tipLoss lam J) := by
    refine le_trans ?_ he
    refine div_le_div_of_nonneg_right ?_ (D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty).le
    refine sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
    · refine (pow_le_pow_left₀ (pow_nonneg hx _) (pow_le_pow_left₀ hx h _) q).trans ?_
      refine (pow_le_pow_right₀ (one_le_pow₀ hbase) hq).trans_eq ?_
      dsimp only
      rw [mul_assoc, exp_nat_mul, mul_comm (log _), exp_nat_mul, exp_log (by positivity)]
    · simpa [fkSum] using (D.fkSum_one_pos cap σ h₀ h₁ {W} (singleton_nonempty W)).le
  constructor
  · exact bound (div_nonneg hc'.le hs.le) (by
      rw [div_le_div_iff_of_pos_right hs]
      linarith [cos_le_one lam]) le_rfl
  · have h : sin lam / cos lam ≤ 2 := by rw [div_le_iff₀ hc']; linarith [sin_le_one lam]
    simpa only [pow_one] using
      bound (q := 1) (div_nonneg hs.le hc'.le) (h.trans h2) (by omega)

end StatMech.Tiles.Diagram
