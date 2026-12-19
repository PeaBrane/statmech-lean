module

public import StatMech.CFT.ThermalScalar
public import StatMech.CFT.ThermalHarmonic.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The thermal Gram kernel from disk geometry

Reflect the affine chart at p, then compose with the affine chart at q.
The resulting map factors as a fixing-zero contraction followed by an
affine one. Taking both charts small gives strict contractions throughout.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.RadialGap.Spectrum.DiskAction

open ThermalHarmonic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : Spectrum H} (A : S.DiskAction)

/-- The disk semigroup law for equal composites, stated on the two needed
families. Equality is tested pointwise in the unit disk. -/
def Coherent : Prop :=
  ∀ b c p t m u d e : ℂ,
    b ≠ 0 → ‖c‖ + ‖b‖ < 1 → t ≠ 0 → ‖p‖ + ‖t‖ < 1 →
    u ≠ 0 → ‖m‖ + ‖u‖ < 1 → d ≠ 0 → ‖e‖ + ‖d‖ < 1 →
    (∀ z : ℂ, ‖z‖ < 1 → b * (p+t*z) / (1-c*(p+t*z)) = m + u * (d*z / (1-e*z))) →
    ∀ x, A.G b c (A.T p t x) = A.T m u (A.G d e x)

private def radius (p : ℂ) := (1 - ‖p‖) / 8

private theorem size {p : ℂ} (hp : ‖p‖ < 1) :
    0 < radius p ∧ ‖p‖ + ‖(radius p : ℂ)‖ < 1 := by
  have h : 0 < radius p := by unfold radius; linarith
  refine ⟨h, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg h.le]
  unfold radius
  linarith

private theorem den_bound {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    ‖conj p * q‖ < 1 ∧ 0 < ‖1 - conj p * q‖ ∧
      8 * radius p ≤ ‖1 - conj p * q‖ ∧ 8 * radius q ≤ ‖1 - conj p * q‖ := by
  have ha := norm_sub_norm_le (1 : ℂ) (conj p * q)
  have hc : ‖conj p * q‖ ≤ ‖p‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) hq.le
  have hd : ‖conj p * q‖ ≤ ‖q‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.le
  rw [norm_one] at ha
  unfold radius
  exact ⟨hc.trans_lt hp, by linarith, by linarith, by linarith⟩

private theorem factor_size {p q : ℂ} {s t : ℝ} {D : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (hs : 0 < s) (ht : 0 < t) (hD : 0 < ‖D‖) (h₁ : 8 * s ≤ ‖D‖) (h₂ : 8 * t ≤ ‖D‖) :
    ‖s * q / D‖ + ‖((1/2 : ℝ) : ℂ)‖ < 1 ∧
    ‖conj p * t / D‖ + ‖((2*s*t : ℝ) : ℂ) * (D^2)⁻¹‖ < 1 := by
  simp only [norm_div, norm_mul, Complex.norm_conj, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (show (0 : ℝ) ≤ 1/2 by norm_num),
    Real.norm_of_nonneg (show 0 ≤ 2*s*t by positivity)]
  have h₃ : s * ‖q‖ / ‖D‖ ≤ 1/8 := by
    rw [div_le_iff₀ hD]
    linarith [mul_le_of_le_one_right hs.le hq.le]
  have h₄ : ‖p‖ * t / ‖D‖ ≤ 1/8 := by
    rw [div_le_iff₀ hD]
    linarith [mul_le_of_le_one_left ht.le hp.le]
  have h₅ : 2*s*t * (‖D‖^2)⁻¹ ≤ 1/32 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hD _)]
    linarith [mul_le_mul h₁ h₂ (by positivity) hD.le]
  constructor <;> linarith

private theorem factor_eq {p q : ℂ} {s t : ℝ} {D : ℂ} (hD : D = 1 - conj p * q)
    (hD' : 0 < ‖D‖) (he : ‖conj p * t / D‖ < 1) (z : ℂ) (hz : ‖z‖ < 1) :
    s * (q+t*z) / (1-conj p*(q+t*z)) =
      s * q / D + ((1/2 : ℝ) : ℂ) *
        ((((2*s*t : ℝ) : ℂ) * (D^2)⁻¹)*z / (1-(conj p*t / D)*z)) := by
  have hD0 := norm_pos_iff.mp hD'
  have hw : 1 - (conj p*t / D)*z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hf
    have hlt : ‖(conj p*t / D)*z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz.le).trans_lt he
    rw [← hf, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hfac : 1 - conj p * (q + t*z) = D * (1 - (conj p*t / D)*z) := by
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hD0]
    rw [hD]
    ring
  rw [hfac]
  push_cast
  have hd : D - conj p * t * z ≠ 0 := by
    convert mul_ne_zero hD0 hw using 1
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hD0, mul_one]
  rw [show 1 - conj p * t / D * z = (D - conj p * t * z) / D by field_simp]
  generalize hden : D - conj p * t * z = den at hd ⊢
  field_simp
  rw [← hden, hD]
  ring

private theorem factors {s t d : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : 0 < d) :
    s ^ (-(4/5 : ℝ)) * t ^ (-(4/5 : ℝ)) * (2*s*t * (d^2)⁻¹) ^ (4/5 : ℝ) *
      (1/2 : ℝ) ^ (4/5 : ℝ) = d ^ (-8/5 : ℝ) := by
  rw [Real.rpow_neg hs.le, Real.rpow_neg ht.le, ← Real.inv_rpow hs.le, ← Real.inv_rpow ht.le,
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  rw [show s⁻¹ * t⁻¹ * (2*s*t * (d^2)⁻¹) * (1/2) = (d^2)⁻¹ by field_simp]
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hd.le]
  rw [show (-8/5 : ℝ) = -((2 : ℕ) * (4/5 : ℝ)) by norm_num, Real.rpow_neg hd.le]

/-- A homogeneous spin-j vector transforms by its phase and a real power. -/
theorem weighted_fix (h : ∀ v, S.Above (4/5) v) {j : ℤ} {v : H} (hv : S.P (4/5) v = v)
    (hw : HasWeight A.R j v) {b c : ℂ} (hb : b ≠ 0) (hcb : ‖c‖ + ‖b‖ < 1) :
    A.G b c v = (↑(‖b‖ ^ (4/5 : ℝ) : ℝ) : ℂ) •
      Complex.exp ((j : ℂ) * b.arg * Complex.I) • v := by
  have ht := A.fix_zero h b c hb hcb v
  rwa [hv, hw] at ht

private theorem overlap_half (h : ∀ v, S.Above (4/5) v) {j : ℤ} {v : H}
    (hv : S.P (4/5) v = v) (hn : ‖v‖ = 1) (hw : HasWeight A.R j v)
    {m : ℂ} (hm : ‖m‖ + ‖((1/2 : ℝ) : ℂ)‖ < 1) :
    ⟪v, A.T m ((1/2 : ℝ) : ℂ) v⟫_ℂ = (↑((1/2 : ℝ) ^ (4/5 : ℝ) : ℝ) : ℂ) := by
  rw [A.adj m _ (by norm_num) hm, Complex.conj_ofReal,
    A.weighted_fix h hv hw (by norm_num) (by simpa only [Complex.norm_conj] using hm)]
  rw [Complex.arg_ofReal_of_nonneg (by norm_num), Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, one_smul, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
    hn]
  simp

private theorem kernel_pair (h : ∀ v, S.Above (4/5) v) (hc : A.Coherent)
    {j : ℤ} {v : H} (hv : S.P (4/5) v = v) (hn : ‖v‖ = 1) (hw : HasWeight A.R j v)
    {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    ⟪(↑(radius p ^ (-(4/5 : ℝ)) : ℝ) : ℂ) • A.T p (radius p) v,
     (↑(radius q ^ (-(4/5 : ℝ)) : ℝ) : ℂ) • A.T q (radius q) v⟫_ℂ =
      kernel j (conj p * q) := by
  let s := radius p
  let t := radius q
  let D := 1 - conj p * q
  let m := s * q / D
  let b := ((2*s*t : ℝ) : ℂ) * (D^2)⁻¹
  let c := conj p * t / D
  obtain ⟨hs, hps⟩ := size hp
  obtain ⟨ht, hqt⟩ := size hq
  obtain ⟨hsmall, hD, h₁, h₂⟩ := den_bound hp hq
  obtain ⟨hm, hcb⟩ := factor_size hp hq hs ht hD h₁ h₂
  have hst : 0 < 2*s*t := by unfold s t; positivity
  have hb : b ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hst.ne')
    (inv_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hD)))
  have he : ‖c‖ < 1 := (le_add_of_nonneg_right (norm_nonneg b)).trans_lt hcb
  have hsplit := hc s (conj p) q t m ((1/2 : ℝ) : ℂ) b c
    (Complex.ofReal_ne_zero.mpr hs.ne') (by simpa only [Complex.norm_conj] using hps)
    (Complex.ofReal_ne_zero.mpr ht.ne') hqt (by norm_num) hm hb hcb (factor_eq rfl hD he) v
  have harg : b.arg = ((D ^ 2)⁻¹).arg := Complex.arg_real_mul _ hst
  have hnorm : ‖b‖ = 2*s*t * (‖D‖ ^ 2)⁻¹ := by
    rw [show b = _ from rfl, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hst.le]
  rw [inner_smul_left, Complex.conj_ofReal, inner_smul_right,
    ← inner_conj_symm, A.adj p _ (Complex.ofReal_ne_zero.mpr hs.ne') hps,
    Complex.conj_ofReal, hsplit, A.weighted_fix h hv hw hb hcb, harg, hnorm,
    map_smul, map_smul, inner_conj_symm, inner_smul_right, inner_smul_right,
    A.overlap_half h hv hn hw hm, ← polar_eq_kernel j _ hsmall, ← factors hs ht hD]
  dsimp [D, s, t]
  push_cast
  ring

/-- A weight vector supplies the precise Gram kernel needed for the harmonic test. -/
theorem center_kernel (h : ∀ v, S.Above (4/5) v) (hc : A.Coherent)
    {j : ℤ} {v : H} (hv : S.P (4/5) v = v) (hn : ‖v‖ = 1) (hw : HasWeight A.R j v) :
    HasKernel j (fun p ↦ A.center p v) :=
  fun _ _ hp hq ↦ A.kernel_pair h hc hv hn hw hp hq

/-- A strongly continuous circle action commuting with dilations. -/
structure Circle : Prop where
  zero : ∀ x, A.R 0 x = x
  period : ∀ x, A.R (2 * Real.pi) x = x
  add : ∀ t s x, A.R (t+s) x = A.R t (A.R s x)
  cont : ∀ x, Continuous fun t ↦ A.R t x
  commute : ∀ t r, 0 < r → r < 1 → ∀ x, S.D r (A.R t x) = A.R t (S.D r x)

/-- All integer rotation weights at the thermal floor vanish. -/
theorem scalar [CompleteSpace H] (h : ∀ v, S.Above (4/5) v) (hc : A.Coherent)
    (hr : A.Circle) : A.Scalar := by
  have hs (t : ℝ) (x : H) :
      S.P (4/5) (A.R t (S.P (4/5) x)) = A.R t (S.P (4/5) x) := by
    refine tendsto_nhds_unique_of_eventuallyEq (S.strong h _) tendsto_const_nhds ?_
    have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 :=
      Filter.Eventually.and self_mem_nhdsWithin
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))
    filter_upwards [he] with r hr'
    exact S.scaled_fixed (by
      rw [hr.commute t r hr'.1 hr'.2, S.atom _ x (h x) r hr'.1 hr'.2, map_smul]) hr'.1
  exact rotation_fixed_of_continuous A.R (S.P (4/5)) hr.zero hr.period hr.add hr.cont hs
    (fun _ _ hv hn hw ↦ ⟨_, A.center_kernel h hc hv hn hw⟩)

/-- The disk two-point function of the normalized thermal scalar. -/
theorem center_inner (h : ∀ v, S.Above (4/5) v) (hc : A.Coherent) (rot : A.Scalar)
    {v : H} (hv : S.P (4/5) v = v) (hn : ‖v‖ = 1) {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    ⟪A.center p v, A.center q v⟫_ℂ = (↑(‖1 - conj p * q‖ ^ (-8/5 : ℝ) : ℝ) : ℂ) := by
  have hw : HasWeight A.R 0 v := by
    intro θ
    have he := rot θ v
    rw [hv] at he
    simpa using he
  rw [A.center_kernel h hc hv hn hw p q hp hq, ← polar_eq_kernel 0 _ (den_bound hp hq).1]
  simp

end StatMech.RadialGap.Spectrum.DiskAction
