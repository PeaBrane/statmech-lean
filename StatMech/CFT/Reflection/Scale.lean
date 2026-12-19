module

public import StatMech.Potts.ArmNormalization
public import StatMech.CFT.ThermalPair
import Mathlib.Tactic.FinCases

/-!
# Dilation on reflected pair vectors

Möbius covariance moves a dilation through the reflected Gram form.
The neutral-pair estimate bounds the scaled orbits on generators, before
extension to the completed pair space or any choice of spectral cutoffs.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace StatMech.ThreeState.OS
open ThermalPair NeutralPair

abbrev Insertion := {p : ℂ × ℂ // Interior p.1 p.2}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def scaled (W : ℂ → ℂ → H) (r : ℝ) (p : Insertion) : H :=
  (↑(r ^ ((4 : ℝ) / 15)) : ℂ) • W (r * p.val.1) (r * p.val.2)

private theorem move_reflection (z : ℂ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * reflect (r * z) = reflect z := by
  rw [reflect, reflect, map_mul, Complex.conj_ofReal, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]

private theorem metric_scale (x y : ℂ) {r : ℝ} (hr : 0 < r) :
    metric (r * x) (r * y) = r ^ ((-8 : ℝ) / 15) * metric x y := by
  unfold metric
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), Real.mul_rpow hr.le (norm_nonneg _), mul_mul_mul_comm,
    ← Real.rpow_add hr, show (-4 : ℝ) / 15 + -4 / 15 = -8 / 15 by norm_num]

private theorem vacuum_scale (x y : ℂ) {r : ℝ} (hr : 0 < r) :
    vacuum (r * x) (r * y) = r ^ ((-4 : ℝ) / 15) * vacuum x y := by
  rw [vacuum, ← mul_sub, norm_mul, Complex.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), vacuum]

variable (A : SquareBox.ArmInput) (W : ℂ → ℂ → H)
  (hg : ∀ x y u v, Interior x y → Interior u v →
    ⟪W x y, W u v⟫_ℂ =
      ↑(metric x y) * A.F 4 (fourWord 1) ![reflect y, reflect x, u, v] -
      ↑(vacuum x y * vacuum u v))

private theorem move_four {x y u v : ℂ} (hx : Interior x y) (hu : Interior u v)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    A.F 4 (fourWord 1) ![reflect y, reflect x, ↑r * u, ↑r * v] =
      ↑(r ^ ((-8 : ℝ) / 15)) *
        A.F 4 (fourWord 1) ![reflect (r * y), reflect (r * x), u, v] := by
  let m : Mobius := ⟨r, 0, 0, 1, by simp [hr.ne']⟩
  let z : Fin 4 → ℂ := ![reflect (r * y), reflect (r * x), u, v]
  have hm : m.apply ∘ z = ![reflect y, reflect x, ↑r * u, ↑r * v] := by
    funext i
    fin_cases i <;> simp [z, m, Mobius.apply, Mobius.denom, move_reflection _ hr]
  have hj (w : ℂ) : m.jac w = r := by
    simp [Mobius.jac, Mobius.denom, m, hr.le]
  have hd (i) : m.denom (z i) ≠ 0 := by simp [Mobius.denom, m]
  rw [← hm, A.covariant (n := 4) _ z (matrix_injective (hx.scaled hr hr') hu) m hd]
  simp only [hj, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_mul_natCast hr.le, Nat.cast_ofNat, show (-2 : ℝ) / 15 * 4 = -8 / 15 by norm_num]
  rfl

include hg

/-- A positive real dilation passes through the centered pairing. -/
theorem scaled_symmetric (r : ℝ) (hr : 0 < r) (hr' : r < 1) (p q : Insertion) :
    ⟪scaled W r p, W q.val.1 q.val.2⟫_ℂ = ⟪W p.val.1 p.val.2, scaled W r q⟫_ℂ := by
  rw [scaled, scaled, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hg _ _ _ _ (p.property.scaled hr hr') q.property,
    hg _ _ _ _ p.property (q.property.scaled hr hr'),
    move_four A p.property q.property hr hr', metric_scale _ _ hr,
    vacuum_scale _ _ hr, vacuum_scale _ _ hr]
  simp only [Complex.ofReal_mul]
  ring

theorem scaled_sq (r : ℝ) (hr : 0 < r) (hr' : r < 1) (p q : Insertion) :
    ⟪scaled W r p, scaled W r q⟫_ℂ = ⟪W p.val.1 p.val.2, scaled W (r * r) q⟫_ℂ := by
  let q' : Insertion := ⟨(r * q.val.1, r * q.val.2), q.property.scaled hr hr'⟩
  change ⟪scaled W r p, (↑(r ^ ((4 : ℝ) / 15)) : ℂ) • W q'.val.1 q'.val.2⟫_ℂ = _
  rw [inner_smul_right, scaled_symmetric A W hg r hr hr' p q']
  simp only [scaled, q', inner_smul_right, Real.mul_rpow hr.le hr.le, Complex.ofReal_mul,
    mul_assoc]

/-- Squaring the norm places the small pair at radius `r²` and fixes the spectators. -/
theorem scaled_norm_sq (r : ℝ) (hr : 0 < r) (hr' : r < 1) (p : Insertion) :
    ‖scaled W r p‖ ^ 2 = metric p.val.1 p.val.2 * vacuum p.val.1 p.val.2 *
      (centered A.F (frame p.val.1 p.val.2 (r * r))).re := by
  have hpos := mul_pos hr hr
  have hlt := (mul_le_of_le_one_right hr.le hr'.le).trans_lt hr'
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), scaled_sq A W hg r hr hr',
    scaled, inner_smul_right, hg _ _ _ _ p.property (p.property.scaled hpos hlt),
    centered_matrix A.base p.property p.property hpos, RCLike.re_to_complex,
    Complex.re_ofReal_mul]
  rfl

theorem scaled_bounded (hu : NeutralPairUpper A.F) (p : Insertion) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖scaled W r p‖ ≤ C := by
  obtain ⟨D, hb⟩ := p.property.upper hu
  have ht : Tendsto (fun r : ℝ ↦ r * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul tendsto_id |>.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hr hr
  refine ⟨Real.sqrt (metric p.val.1 p.val.2 * vacuum p.val.1 p.val.2 * |D|), ?_⟩
  filter_upwards [ht.eventually hb, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hD hr hr'
  apply Real.le_sqrt_of_sq_le
  rw [scaled_norm_sq A W hg r hr hr']
  apply mul_le_mul_of_nonneg_left _ (mul_pos p.property.metric_pos p.property.vacuum_pos).le
  change 0 < r at hr
  change r < 1 at hr'
  have hlt := (mul_le_of_le_one_right hr.le hr'.le).trans_lt hr'
  exact hD.trans ((mul_le_mul_of_nonneg_right (le_abs_self D)
    (Real.rpow_nonneg (mul_pos hr hr).le _)).trans
    (mul_le_of_le_one_right (abs_nonneg D)
      (Real.rpow_le_one (mul_pos hr hr).le hlt.le (by norm_num))))

end StatMech.ThreeState.OS
