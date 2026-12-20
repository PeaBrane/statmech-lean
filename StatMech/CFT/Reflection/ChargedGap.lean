module

public import StatMech.CFT.Reflection.SpinWord
import Mathlib.Tactic.Linarith

/-!
# The charged gap on the reflected word space

The relative cross estimate controls single charged words. Apply each cutoff to the
orthogonal residual before passing to the closed charge sector, so the constants
need not be uniform in the number of insertions or their positions.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.ThreeState.OS

variable (A : SquareBox.ArmInput) (G : GramSpace (gram A.F))

/-- A bounded operator vanishing on each disk word of a fixed charge vanishes on
the corresponding closed sector. -/
theorem sector_ext_zero (q : ZMod 3) (L : G.H →L[ℂ] G.H)
    (hL : ∀ {n : ℕ} (s : Fin n → Bool) (x : DiskSites n),
      (∑ i, clock (s i)) = q → L (diskVec A G s x) = 0)
    (v : G.H) (hv : v ∈ sector A G q) : L v = 0 := by
  have he : L.comp (sector A G q).starProjection = 0 := by
    apply ContinuousLinearMap.ext_on (diskVec_total A G)
    rintro _ ⟨n, s, x, rfl⟩
    rw [ContinuousLinearMap.comp_apply, zero_apply]
    by_cases hc : (∑ i, clock (s i)) = q
    · have hw : diskVec A G s x ∈ sector A G q := hc ▸ diskVec_mem_sector A G s x
      rw [Submodule.starProjection_eq_self_iff.mpr hw]
      exact hL s x hc
    have hw := (sector_orthogonal A G hc).le (diskVec_mem_sector A G s x)
    rw [(sector A G q).starProjection_apply_eq_zero_iff.mpr hw, map_zero]
  have hl := DFunLike.congr_fun he v
  rwa [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hv,
    zero_apply] at hl

/-- The scaled dilation on a charged sector differs from projection onto its origin
spin by at most the relative cross error power, with constant one. -/
theorem charged_gap (S : RadialGap.Spectrum G.H) (h : OnWords A G S)
    (hp : ∀ r, 0 < r → r < 1 → (S.D r).IsPositive)
    (a : Bool) (hn : ‖originSpin A G a‖ = 1)
    (he : ∀ r : ℝ, 0 < r → r < 1 →
      S.D r (originSpin A G a) = (↑(r ^ (2 / 15 : ℝ) : ℝ) : ℂ) • originSpin A G a)
    {η : ℝ} (hc : ChargedCross A G a η) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (v : G.H) (hv : v ∈ sector A G (clock a)) :
    ‖S.scaled (2 / 15) r v - ⟪originSpin A G a, v⟫_ℂ • originSpin A G a‖ ≤ r ^ η * ‖v‖ := by
  let u := originSpin A G a
  let Q := InnerProductSpace.rankOne ℂ u u
  have ho (w : G.H) : ⟪Q w, w - Q w⟫_ℂ = 0 := by
    change ⟪⟪u, w⟫_ℂ • u, w - ⟪u, w⟫_ℂ • u⟫_ℂ = 0
    rw [inner_smul_left, inner_sub_right, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one (show ‖u‖ = 1 from hn), mul_one, sub_self, mul_zero]
  have hi (w : G.H) : ⟪w, Q w⟫_ℂ = ⟪Q w, Q w⟫_ℂ := by
    have hz := ho w
    rw [inner_sub_right, sub_eq_zero] at hz
    rw [← inner_conj_symm, hz, inner_self_conj]
  have hQ (t : ℝ) (ht : 0 < t) (ht' : t < 1) (w : G.H) :
      S.D t (Q w) = (↑(t ^ (2 / 15 : ℝ) : ℝ) : ℂ) • Q w := by
    change S.D t (⟪u, w⟫_ℂ • u) = _ • (⟪u, w⟫_ℂ • u)
    rw [map_smul, show S.D t u = _ from he t ht ht', smul_comm]
  have ha : S.Above (2 / 15 + η) (v - Q v) := by
    intro b hb
    refine sector_ext_zero A G (clock a)
      ((S.P b).comp (ContinuousLinearMap.id ℂ G.H - Q)) ?_ v hv
    intro n s x hx
    let w := diskVec A G s x
    change S.P b (w - Q w) = 0
    refine S.above_of_decay ?_ b hb
    obtain ⟨C, hC⟩ := hc s x hx
    refine ⟨C * ‖Q w‖ ^ 2, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with t ht h0 h1
    change 0 < t at h0
    change t < 1 at h1
    have hz : ⟪Q w, S.D t (w - Q w)⟫_ℂ = 0 := by
      rw [← (hp t h0 h1).inner_left_eq_inner_right, hQ t h0 h1, inner_smul_left, ho, mul_zero]
    have hnw : ‖Q w‖ = ‖⟪originSpin A G a, diskVec A G s x⟫_ℂ‖ := by
      change ‖⟪u, w⟫_ℂ • u‖ = _
      rw [norm_smul, show ‖u‖ = 1 from hn, mul_one]
    rw [← h s x t h0 h1, ← hnw] at ht
    rw [inner_sub_left, hz, sub_zero, map_sub, inner_sub_right, hQ t h0 h1,
      inner_smul_right, hi, Complex.sub_re, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex (x := ⟪Q w, Q w⟫_ℂ), inner_self_eq_norm_sq, Real.rpow_add h0]
    linarith
  have hs := S.scaled_le ha hr hr' (2 / 15)
  rw [map_sub, S.scaled_fixed (hQ r hr hr' v) hr, add_sub_cancel_left] at hs
  have hv' : ‖v - Q v‖ ≤ ‖v‖ := by
    have ht := norm_sub_sq (𝕜 := ℂ) v (Q v)
    rw [hi, inner_self_eq_norm_sq] at ht
    nlinarith [norm_nonneg v, sq_nonneg ‖Q v‖]
  exact hs.trans (mul_le_mul_of_nonneg_left hv' (Real.rpow_nonneg hr.le _))

end StatMech.ThreeState.OS
