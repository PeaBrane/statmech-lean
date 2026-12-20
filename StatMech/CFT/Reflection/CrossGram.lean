module

public import StatMech.CFT.SpinRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The charged diagonal from four reflected moments

Use the one-site word at zero on both sides of a reflected comparison.
All coordinate factors separate by word. The two mixed entries agree up to the
origin eigenvalue by self-adjointness. No nonzero overlap assumption is needed.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.ThreeState.OS

variable (I : SquareBox.ArmInput) (G : GramSpace (gram I.F)) {n : ℕ}

def chartWord (s : Fin n → Bool) (x : DiskSites n) : UpperWord :=
  upperWord s (chart x)

def chartOrigin (a : Bool) : UpperWord := chartWord (fun _ ↦ a) originSite

private theorem disk_real {m : ℕ} (s : Fin n → Bool) (x : DiskSites n)
    (t : Fin m → Bool) (y : DiskSites m) :
    (⟪diskVec I G s x, diskVec I G t y⟫_ℂ).re =
      multiplier x * (multiplier y * (gram I.F (chartWord s x) (chartWord t y)).re) := by
  rw [diskVec, diskVec, inner_smul_left, inner_smul_right, Complex.conj_ofReal, G.inner]
  simp [Complex.mul_re, chartWord]

private theorem cross_word (s : Fin n → Bool) (x y : DiskSites n) (a : Bool) (c : ℝ)
    (h : (gram I.F (chartWord s x) (chartWord s y)).re *
          (gram I.F (chartOrigin a) (chartOrigin a)).re ≤
        c * ((gram I.F (chartWord s x) (chartOrigin a)).re *
          (gram I.F (chartOrigin a) (chartWord s y)).re)) :
    (⟪diskVec I G s x, diskVec I G s y⟫_ℂ).re * (⟪originSpin I G a, originSpin I G a⟫_ℂ).re ≤
      c * ((⟪diskVec I G s x, originSpin I G a⟫_ℂ).re *
        (⟪originSpin I G a, diskVec I G s y⟫_ℂ).re) := by
  have hp := mul_nonneg (mul_nonneg (multiplier_pos x).le (multiplier_pos y).le)
    (sq_nonneg (multiplier originSite))
  rw [originSpin, disk_real, disk_real, disk_real, disk_real]
  unfold chartOrigin at h
  convert mul_le_mul_of_nonneg_left h hp using 1 <;> ring

/-- A cross inequality for the four unscaled chart entries gives the reflected
diagonal estimate at this radius. -/
theorem cross_diagonal (a : Bool) (s : Fin n → Bool) (x : DiskSites n)
    {r c : ℝ} (hr : 0 < r) (hr' : r < 1) (hc : 0 ≤ c)
    (h : (gram I.F (chartWord s x) (chartWord s (dilSites x r hr hr'))).re *
          (gram I.F (chartOrigin a) (chartOrigin a)).re ≤
        c * ((gram I.F (chartWord s x) (chartOrigin a)).re *
          (gram I.F (chartOrigin a) (chartWord s (dilSites x r hr hr'))).re)) :
    (⟪diskVec I I.reflectedSpace s x, radVec I I.reflectedSpace s x r⟫_ℂ).re ≤
      c * r ^ (2 / 15 : ℝ) * ‖⟪originSpin I I.reflectedSpace a,
        diskVec I I.reflectedSpace s x⟫_ℂ‖ ^ 2 := by
  let v := diskVec I I.reflectedSpace s x
  let u := originSpin I I.reflectedSpace a
  have hD : (⟪u, radVec I I.reflectedSpace s x r⟫_ℂ).re =
      r ^ (2 / 15 : ℝ) * (⟪u, v⟫_ℂ).re := by
    rw [← I.radial.words s x r hr hr',
      ← (I.radial.positive r hr hr').inner_left_eq_inner_right, show I.radial.S.D r u = _
        from (I.origin a).2 r hr hr', inner_smul_left, Complex.conj_ofReal]
    simp [Complex.mul_re, v, u]
  have hd := cross_word I I.reflectedSpace s x (dilSites x r hr hr') a c h
  rw [inner_self_eq_one_of_norm_eq_one (I.origin a).1, Complex.one_re, mul_one] at hd
  have hscale : 0 ≤ (r ^ (2/15 : ℝ)) ^ n := pow_nonneg (Real.rpow_nonneg hr.le _) _
  have hx : (⟪v, radVec I I.reflectedSpace s x r⟫_ℂ).re ≤
      c * ((⟪v, u⟫_ℂ).re * (⟪u, radVec I I.reflectedSpace s x r⟫_ℂ).re) := by
    rw [radVec_eq I _ _ _ hr hr', inner_smul_right, inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, v, u]
    convert mul_le_mul_of_nonneg_left hd hscale using 1
    ring
  rw [hD, ← inner_conj_symm v u, Complex.conj_re] at hx
  have hs : (⟪u, v⟫_ℂ).re ^ 2 ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  refine hx.trans ?_
  convert mul_le_mul_of_nonneg_left hs (mul_nonneg hc (Real.rpow_nonneg hr.le (2/15 : ℝ)))
    using 1
  ring

end StatMech.ThreeState.OS
