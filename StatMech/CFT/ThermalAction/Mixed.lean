module

public import StatMech.CFT.ThermalAction.Gram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairing the thermal scalar with a centered pair

The disk two-point identity of §3 extends to mixed matrix elements. First
act on the pair by the reflected affine chart. The primary factors at the
two points and the transformed distance then cancel the auxiliary scale.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate

namespace StatMech.RadialGap.Spectrum.DiskAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : Spectrum H} (A : S.DiskAction)

/-- The disk map fixing zero, with derivative b at zero. -/
def fixMap (b c z : ℂ) : ℂ := b * z / (1 - c * z)

/-- Geometric mean of the two derivative norms. -/
def pairScale (b c x y : ℂ) : ℝ := ‖b‖ / ‖(1-c*x)*(1-c*y)‖

/-- Covariance of the centered pair under the maps fixing zero. -/
def FixPairLaw (W : ℂ → ℂ → H) : Prop :=
  ∀ b c : ℂ, b ≠ 0 → ‖c‖ + ‖b‖ < 1 → ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
    A.G b c (W x y) = (↑(pairScale b c x y ^ (4/15 : ℝ) : ℝ) : ℂ) •
      W (fixMap b c x) (fixMap b c y)

private theorem den_pos {c z : ℂ} (hc : ‖c‖ < 1) (hz : ‖z‖ < 1) : 0 < ‖1 - c*z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (c*z)
  rw [norm_one, norm_mul] at h
  linarith [mul_le_of_le_one_right (norm_nonneg c) hz.le]

theorem fixMap_disk {b c z : ℂ} (hcb : ‖c‖ + ‖b‖ < 1) (hz : ‖z‖ < 1) :
    ‖fixMap b c z‖ < 1 := by
  rw [fixMap, norm_div, norm_mul, div_lt_iff₀
    (den_pos ((le_add_of_nonneg_right (norm_nonneg b)).trans_lt hcb) hz)]
  have h := norm_sub_norm_le (1 : ℂ) (c*z)
  rw [norm_one, norm_mul] at h
  linarith [mul_le_of_le_one_right (norm_nonneg c) hz.le,
    mul_le_of_le_one_right (norm_nonneg b) hz.le]

theorem fixMap_dist {b c x y : ℂ} (hc : ‖c‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖fixMap b c x - fixMap b c y‖ = pairScale b c x y * ‖x-y‖ := by
  have hx' := norm_pos_iff.mp (den_pos hc hx)
  have hy' := norm_pos_iff.mp (den_pos hc hy)
  have he : fixMap b c x - fixMap b c y = b / ((1-c*x)*(1-c*y)) * (x-y) := by
    rw [fixMap, fixMap, div_sub_div _ _ hx' hy', div_mul_eq_mul_div]
    congr 1
    ring
  rw [he, norm_mul, norm_div]
  rfl

private theorem factors {s d l : ℝ} (hs : 0 < s) (hd : 0 < d) (hl : 0 < l) :
    s ^ (-(4/5 : ℝ)) * ((s / d) ^ (4/15 : ℝ) * ((s / d * l) ^ (8/15 : ℝ))) =
    l ^ (8/15 : ℝ) * d ^ (-(4/5 : ℝ)) := by
  have ht : 0 < s / d := div_pos hs hd
  rw [Real.mul_rpow ht.le hl.le, ← mul_assoc ((s/d) ^ (4/15 : ℝ)),
    ← Real.rpow_add ht, show (4/15 : ℝ) + 8/15 = 4/5 by norm_num,
    Real.div_rpow hs.le hd.le, Real.rpow_neg hs.le, Real.rpow_neg hd.le]
  have hn := (Real.rpow_pos_of_pos hs (4/5 : ℝ)).ne'
  field_simp

/-- The thermal state at p evaluated against a neutral pair at x,y. The
amplitude is fixed by the projected pair at the reference separation. -/
theorem center_pair (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar)
    {W : ℂ → ℂ → H} (hw : A.PairLaw W) (hg : A.FixPairLaw W)
    {v : H} (hv : S.P (4/5) v = v) (hn : ‖v‖ = 1) {a : ℝ}
    (hvac : S.P (4/5) (W (1/2) (-(1/2))) = (a : ℂ) • v)
    {p x y : ℂ} (hp : ‖p‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    ⟪A.center p v, W x y⟫_ℂ =
      (↑(a * ‖x-y‖ ^ (8/15 : ℝ) *
        ‖(1-conj p*x)*(1-conj p*y)‖ ^ (-(4/5 : ℝ)) : ℝ) : ℂ) := by
  let s := (1 - ‖p‖) / 8
  let d := ‖(1-conj p*x)*(1-conj p*y)‖
  have hs : 0 < s := by unfold s; linarith
  have hc : ‖conj p‖ < 1 := by simpa
  have hd : 0 < d := by
    unfold d
    rw [norm_mul]
    exact mul_pos (den_pos hc hx) (den_pos hc hy)
  have hps : ‖p‖ + ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
    unfold s
    linarith
  have hcs : ‖conj p‖ + ‖(s : ℂ)‖ < 1 := by simpa only [Complex.norm_conj] using hps
  have hs' := Complex.ofReal_ne_zero.mpr hs.ne'
  have hj : pairScale s (conj p) x y = s / d := by
    rw [pairScale, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hl : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ha : fixMap s (conj p) x ≠ fixMap s (conj p) y := by
    apply sub_ne_zero.mp
    apply norm_pos_iff.mp
    rw [fixMap_dist hc hx hy, hj]
    exact mul_pos (div_pos hs hd) hl
  have hm := A.project_shape h rot hw (fixMap_disk hcs hx) (fixMap_disk hcs hy) ha
  rw [fixMap_dist hc hx hy, hj, hvac] at hm
  have he (w : H) : ⟪v, w⟫_ℂ = ⟪v, S.P (4/5) w⟫_ℂ := by
    rw [A.project_symm h, hv]
  change ⟪(↑(s ^ (-(4/5 : ℝ)) : ℝ) : ℂ) • A.T p s v, W x y⟫_ℂ = _
  rw [inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm, A.adj p _ hs' hps,
    inner_conj_symm, Complex.conj_ofReal, hg _ _ hs' hcs x y hx hy hxy, hj, inner_smul_right,
    he, hm, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  rw [show a * ‖x-y‖ ^ (8/15 : ℝ) * d ^ (-(4/5 : ℝ)) =
    a * (s ^ (-(4/5 : ℝ)) * ((s / d) ^ (4/15 : ℝ) * ((s / d * ‖x-y‖) ^ (8/15 : ℝ)))) by
      rw [factors hs hd hl, mul_assoc]]
  push_cast
  ring

end StatMech.RadialGap.Spectrum.DiskAction
