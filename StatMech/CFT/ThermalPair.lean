module

public import StatMech.CFT.PairLower.Reflected
public import StatMech.CFT.RadialGap
import Mathlib.Tactic.FinCases

/-!
# Thermal projection from reflected pairs

Sections 2–3 of the three-state Potts paper, equations `rad:scalarbounds` and
`rad:scalarfusion`. The reflection law and spectral cutoffs refer to the radial
pair space. The correlation estimates concern separated points in the plane.
Only the pair at ±1/2 needs a positive lower estimate.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace StatMech.ThreeState.ThermalPair
open ReferenceGauge NeutralPair RadialGap

/-- We use nonzero sites to keep both reflections in the finite chart. -/
structure Interior (x y : ℂ) : Prop where
  left : ‖x‖ < 1
  right : ‖y‖ < 1
  ne : x ≠ y
  fst : x ≠ 0
  snd : y ≠ 0

def reflect (x : ℂ) := (conj x)⁻¹

/-- Reflection conjugates the charges, putting the reflected second site first. -/
def frame (x y : ℂ) (r : ℝ) : Config := ![reflect y, reflect x, ↑r * x, ↑r * y]

def metric (x y : ℂ) : ℝ := ‖x‖ ^ ((-4 : ℝ) / 15) * ‖y‖ ^ ((-4 : ℝ) / 15)

def vacuum (x y : ℂ) : ℝ := ‖x - y‖ ^ ((-4 : ℝ) / 15)

variable {x y : ℂ} {r : ℝ}

theorem witness : Interior (1 / 2) (-(1 / 2)) := by
  constructor <;> norm_num

theorem frame_witness (r : ℝ) : frame (1 / 2) (-(1 / 2)) r = reflected r := by
  funext i
  fin_cases i <;> norm_num [frame, reflect, reflected, map_ofNat] <;> ring

theorem Interior.metric_pos (h : Interior x y) : 0 < metric x y :=
  mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr h.fst) _)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr h.snd) _)

theorem Interior.vacuum_pos (h : Interior x y) : 0 < vacuum x y :=
  Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr h.ne) _

theorem Interior.vacuum_reflect (h : Interior x y) :
    metric x y * vacuum (reflect y) (reflect x) = vacuum x y := by
  have hy : conj y ≠ 0 := by simpa using h.snd
  have hx : conj x ≠ 0 := by simpa using h.fst
  unfold vacuum reflect
  rw [inv_sub_inv hy hx, ← map_sub, norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj,
    Complex.norm_conj, mul_comm ‖y‖, Real.div_rpow (norm_nonneg _) (by positivity),
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact mul_div_cancel₀ _ h.metric_pos.ne'

theorem Interior.reflect_ne (h : Interior x y) : reflect y ≠ reflect x := by
  exact fun he ↦ h.ne.symm (star_injective (inv_injective he))

private theorem scaled_lt_one (hx : ‖x‖ < 1) (hr : 0 < r) (hr' : r < 1) :
    ‖(r : ℂ) * x‖ < 1 := by
  rw [norm_mul, Complex.norm_of_nonneg hr.le]
  exact (mul_lt_mul_of_pos_left hx hr).trans (by simpa using hr')

private theorem one_lt_reflect (hx : ‖x‖ < 1) (hx' : x ≠ 0) : 1 < ‖reflect x‖ := by
  rw [reflect, norm_inv, Complex.norm_conj]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hx')).mpr hx

private theorem small : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 :=
  Filter.Eventually.and self_mem_nhdsWithin
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))

private theorem pair_distance (x y : ℂ) (hr : 0 < r) :
    ‖(r : ℂ) * x - r * y‖ = r * ‖x - y‖ := by
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg hr.le]

theorem vacuum_scaled (x y : ℂ) (hr : 0 < r) :
    r ^ ((4 : ℝ) / 15) * vacuum (r * x) (r * y) = vacuum x y := by
  rw [vacuum, pair_distance x y hr, Real.mul_rpow hr.le (norm_nonneg _), ← mul_assoc,
    ← Real.rpow_add hr, show (4 : ℝ) / 15 + -4 / 15 = 0 by norm_num,
    Real.rpow_zero, one_mul, vacuum]

theorem cancel_normalization (h : x ≠ y) (hr : 0 < r) :
    vacuum x y * ‖(r : ℂ) * x - r * y‖ ^ ((4 : ℝ) / 15) = r ^ ((4 : ℝ) / 15) := by
  rw [pair_distance x y hr, Real.mul_rpow hr.le (norm_nonneg _), mul_left_comm, vacuum,
    ← Real.rpow_add (norm_sub_pos_iff.mpr h), show (-4 : ℝ) / 15 + 4 / 15 = 0 by norm_num,
    Real.rpow_zero, mul_one]

variable {F : Correlations} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : Spectrum H} {W : ℂ → ℂ → H}

/-- Data of the radial representation on the centered pair span.
The vacuum coefficient in the Gram kernel is the product of the two means. -/
structure Model (S : Spectrum H) (F : Correlations) (W : ℂ → ℂ → H) : Prop where
  base : SpinBase F
  span : Dense (Submodule.span ℂ {w | ∃ x y : ℂ, Interior x y ∧ W x y = w} : Set H)
  dilate : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y → ∀ r : ℝ, 0 < r → r < 1 →
    S.D r (W x y) = (↑(r ^ ((4 : ℝ) / 15)) : ℂ) • W (r * x) (r * y)
  gram : ∀ x y u v, Interior x y → Interior u v →
    ⟪W x y, W u v⟫_ℂ =
      ↑(metric x y) * F 4 (fourWord 1) ![reflect y, reflect x, u, v] -
      ↑(vacuum x y * vacuum u v)

theorem Interior.scaled (h : Interior x y) (hr : 0 < r) (hr' : r < 1) :
    Interior (r * x) (r * y) := by
  have hz := Complex.ofReal_ne_zero.mpr hr.ne'
  exact ⟨scaled_lt_one h.left hr hr', scaled_lt_one h.right hr hr',
    fun e ↦ h.ne (mul_left_cancel₀ hz e), mul_ne_zero hz h.fst, mul_ne_zero hz h.snd⟩

theorem matrix_injective {u v : ℂ} (hx : Interior x y) (hu : Interior u v) :
    Function.Injective ![reflect y, reflect x, u, v] := by
  have h₀ := one_lt_reflect hx.right hx.snd
  have h₁ := one_lt_reflect hx.left hx.fst
  have ne (z w : ℂ) (hz : 1 < ‖z‖) (hw : ‖w‖ < 1) : z ≠ w :=
    fun e ↦ (hw.trans hz).ne (congrArg norm e.symm)
  have n₀₂ := ne _ _ h₀ hu.left
  have n₀₃ := ne _ _ h₀ hu.right
  have n₁₂ := ne _ _ h₁ hu.left
  have n₁₃ := ne _ _ h₁ hu.right
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hx.reflect_ne, hx.reflect_ne.symm, n₀₂, n₀₂.symm, n₀₃, n₀₃.symm,
      n₁₂, n₁₂.symm, n₁₃, n₁₃.symm, hu.ne, hu.ne.symm]

theorem Interior.separated (hx : Interior x y) (hr : 0 < r) (hr' : r < 1) :
    Function.Injective (frame x y r) := matrix_injective hx (hx.scaled hr hr')

theorem frame_tendsto (x y : ℂ) :
    Tendsto (frame x y) (𝓝[>] 0) (𝓝 (frame x y 0)) := by
  have hr := (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact hr.ofReal.mul_const x
  · exact hr.ofReal.mul_const y

/-- Shape control and the scale-dependent envelope for an arbitrary nonzero
interior pair. The constants in the plane estimate may depend on this pair. -/
theorem Interior.upper (hx : Interior x y) (hu : NeutralPairUpper F) :
    ∃ D : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (centered F (frame x y r)).re ≤ D * r ^ ((4 : ℝ) / 5) := by
  let q := frame x y 0
  have hv : q 0 ≠ q 1 := hx.reflect_ne
  have hw : q 0 ≠ q 2 := by
    change reflect y ≠ ↑(0 : ℝ) * x
    simp [reflect, hx.snd]
  have hs : q 1 ≠ q 2 := by
    change reflect x ≠ ↑(0 : ℝ) * x
    simp [reflect, hx.fst]
  have hd : 0 < scale q := lt_min (norm_sub_pos_iff.mpr hw) (norm_sub_pos_iff.mpr hs)
  have lim := frame_tendsto x y
  have hn (i j : Fin 4) := ((tendsto_pi_nhds.mp lim i).sub (tendsto_pi_nhds.mp lim j)).norm
  have hD : Tendsto (fun r ↦ scale (frame x y r)) (𝓝[>] 0) (𝓝 (scale q)) :=
    (hn 0 2).min (hn 1 2)
  have hshape : Tendsto (fun r ↦ shape (frame x y r)) (𝓝[>] 0) (𝓝 (shape q)) :=
    (((hn 0 2).max (hn 1 2)).div hD hd.ne').max (hD.div (hn 0 1) (norm_sub_pos_iff.mpr hv).ne')
  have hratio : Tendsto (fun r ↦ ratio (frame x y r)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (hn 2 3).div hD hd.ne'
    have he : frame x y 0 2 = frame x y 0 3 := by
      change ↑(0 : ℝ) * x = ↑(0 : ℝ) * y
      simp
    rw [he, sub_self, norm_zero, zero_div] at ht
    exact ht
  let R := |shape q| + 1
  have hR : shape q < R := (le_abs_self _).trans_lt (lt_add_one _)
  obtain ⟨C, _, δ, hδ, hb⟩ := hu R (by unfold R; positivity)
  let f (z : Config) := C * (scale z ^ ((-4 : ℝ) / 15) *
    (‖x-y‖ / scale z) ^ ((4 : ℝ) / 5))
  have hf : Tendsto (fun r ↦ f (frame x y r)) (𝓝[>] 0) (𝓝 (f q)) :=
    ((hD.rpow_const (.inl hd.ne')).mul
      ((tendsto_const_nhds.div hD hd.ne').rpow_const (.inr (by norm_num)))).const_mul _
  refine ⟨f q + 1, ?_⟩
  filter_upwards [small, hshape.eventually (gt_mem_nhds hR),
    hratio.eventually (gt_mem_nhds hδ), hf.eventually (gt_mem_nhds (lt_add_one _))]
    with r hr h₁ h₂ h₃
  refine (hb _ (hx.separated hr.1 hr.2) (le_of_lt h₁) h₂).trans ?_
  have hl : 0 ≤ scale (frame x y r) := by unfold NeutralPair.scale; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show f (frame x y r) ≤ f q + 1 from
    le_of_lt h₃) (Real.rpow_nonneg hr.1.le _))
  have he : ratio (frame x y r) = r * (‖x-y‖ / scale (frame x y r)) := by
    unfold ratio
    change ‖(r : ℂ) * x - r * y‖ / _ = _
    rw [pair_distance x y hr.1, mul_div_assoc]
  rw [envelope, he, Real.mul_rpow hr.1.le (div_nonneg (norm_nonneg _) hl)]
  unfold f
  exact le_of_eq (by ring)

/-- A correlation identity valid before constructing the radial representation. -/
theorem centered_matrix {u v : ℂ} (hb : SpinBase F) (hx : Interior x y) (hu : Interior u v)
    (hr : 0 < r) :
    ↑(r ^ ((4 : ℝ) / 15)) *
      (↑(metric x y) * F 4 (fourWord 1) ![reflect y, reflect x, ↑r * u, ↑r * v] -
        ↑(vacuum x y * vacuum (r * u) (r * v))) = ↑(metric x y * vacuum u v) *
      centered F ![reflect y, reflect x, ↑r * u, ↑r * v] := by
  have hinj : Function.Injective ![reflect y, reflect x] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hx.reflect_ne, hx.reflect_ne.symm]
  have htwo : F 2 ![true, false] ![reflect y, reflect x] = ↑(vacuum (reflect y) (reflect x)) := by
    rw [hb.two _ _ hinj]
    rfl
  rw [centered, normalized]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, htwo]
  change _ = ↑(metric x y * vacuum u v) *
    (↑(‖(r : ℂ) * u - r * v‖ ^ ((4 : ℝ) / 15)) * F 4 (fourWord 1) _ -
      ↑(vacuum (reflect y) (reflect x)))
  have h₁ := congrArg Complex.ofReal (vacuum_scaled u v hr)
  have h₂ := congrArg Complex.ofReal (cancel_normalization hu.ne hr)
  have h₃ := congrArg Complex.ofReal hx.vacuum_reflect
  rw [Complex.ofReal_mul] at h₁ h₂ h₃
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  linear_combination
    -(↑(vacuum x y) : ℂ) * h₁ -
    ↑(metric x y) * F 4 (fourWord 1) ![reflect y, reflect x, ↑r * u, ↑r * v] * h₂ +
    ↑(vacuum u v) * h₃

namespace Model

variable (h : Model S F W)
include h

theorem dense :
    Dense (Submodule.span ℂ
      {w | ∃ x y : ℂ, ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ x ≠ y ∧ W x y = w} : Set H) := by
  apply Dense.mono _ h.span
  apply Submodule.span_mono
  rintro w ⟨x, y, hp, rfl⟩
  exact ⟨x, y, hp.left, hp.right, hp.ne, rfl⟩

/-- The reflected spectators, small pair and dilation contribute three distinct
powers. After centering, their product leaves a constant independent of radius. -/
theorem matrix_element {u v : ℂ} (hx : Interior x y) (hu : Interior u v)
    (hr : 0 < r) (hr' : r < 1) :
    ⟪W x y, S.D r (W u v)⟫_ℂ = ↑(metric x y * vacuum u v) *
      centered F ![reflect y, reflect x, ↑r * u, ↑r * v] := by
  rw [h.dilate u v hu.left hu.right hu.ne r hr hr', inner_smul_right,
    h.gram _ _ _ _ hx (hu.scaled hr hr')]
  exact centered_matrix h.base hx hu hr

theorem inner_dilate (hx : Interior x y) (hr : 0 < r) (hr' : r < 1) :
    (⟪W x y, S.D r (W x y)⟫_ℂ).re =
      metric x y * vacuum x y * (centered F (frame x y r)).re := by
  rw [h.matrix_element hx hx hr hr', Complex.re_ofReal_mul]
  rfl

omit h in
private theorem swap_centered (hF : SpinLaws F) (hb : SpinBase F)
    {a b c d : ℂ} (hi : Function.Injective ![a,b,c,d]) :
    centered F ![b,a,d,c] = centered F ![a,b,c,d] := by
  let e : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  have hw : fourWord 1 ∘ e = fun i ↦ !(fourWord 1 i) := by funext i; fin_cases i <;> rfl
  have hz : ![a,b,c,d] ∘ e = ![b,a,d,c] := by funext i; fin_cases i <;> rfl
  have hf := hF.permute (fourWord 1) hi e
  have hne : a ≠ b := hi.ne (by decide : (0 : Fin 4) ≠ 1)
  have hi' : Function.Injective ![a,b] := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]
  have hi'' : Function.Injective ![b,a] := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]
  rw [hw, hz, hF.reverse _ (hz ▸ hi.comp e.injective)] at hf
  change ↑(‖d-c‖ ^ ((4 : ℝ) / 15)) * F 4 (fourWord 1) ![b,a,d,c] -
      F 2 ![true,false] ![b,a] = ↑(‖c-d‖ ^ ((4 : ℝ) / 15)) * F 4 (fourWord 1) ![a,b,c,d] -
      F 2 ![true,false] ![a,b]
  rw [hf, norm_sub_rev d c, hb.two _ _ hi', hb.two _ _ hi'']
  simp [norm_sub_rev b a]

omit h in
private theorem flip (hx : Interior x y) : Interior y x :=
  ⟨hx.right, hx.left, hx.ne.symm, hx.snd, hx.fst⟩

theorem flip_matrix (hF : SpinLaws F) {u v : ℂ} (hx : Interior x y) (hu : Interior u v)
    (hr : 0 < r) (hr' : r < 1) :
    ⟪W y x, S.D r (W v u)⟫_ℂ = ⟪W x y, S.D r (W u v)⟫_ℂ := by
  rw [h.matrix_element (flip hx) (flip hu) hr hr', h.matrix_element hx hu hr hr',
    swap_centered hF h.base (matrix_injective hx (hu.scaled hr hr'))]
  simp only [metric, vacuum, norm_sub_rev v u, mul_comm (‖y‖ ^ ((-4 : ℝ) / 15))]

theorem cross_le (hF : SpinLaws F) (hr : 0 < r) (hr' : r < 1) :
    (centered F (cross r)).re ≤ (centered F (reflected r)).re := by
  let p : ℂ := 1 / 2
  have hp : Interior p (-p) := witness
  have hq := S.low r hr hr' 0 (W p (-p) - W (-p) p)
  have hzero : 0 ≤ (⟪W p (-p) - W (-p) p, S.D r (W p (-p) - W (-p) p)⟫_ℂ).re :=
    (mul_nonneg (Real.rpow_nonneg hr.le _) (sq_nonneg _)).trans hq
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h.flip_matrix hF hp hp hr hr',
    h.flip_matrix hF hp (flip hp) hr hr', Complex.sub_re, Complex.sub_re, Complex.sub_re] at hzero
  have hi : (⟪W p (-p), S.D r (W (-p) p)⟫_ℂ).re ≤
      (⟪W p (-p), S.D r (W p (-p))⟫_ℂ).re := by linarith
  have hcross : ![reflect (-p), reflect p, (r : ℂ) * -p, r * p] = cross r := by
    funext i; fin_cases i <;> norm_num [p, reflect, cross, map_ofNat] <;> ring
  have hd : vacuum (-p) p = vacuum p (-p) := by rw [vacuum, vacuum, norm_sub_rev]
  rw [h.matrix_element hp (flip hp) hr hr', h.inner_dilate hp hr hr', hcross, hd,
    Complex.re_ofReal_mul, frame_witness] at hi
  exact le_of_mul_le_mul_left hi (mul_pos hp.metric_pos hp.vacuum_pos)

/-- A lower bound on the sum of orientations suffices. Positivity of the dilated
Gram form on their difference bounds the cross term by the diagonal. -/
theorem lower_of_sum (hF : SpinLaws F) (hl : NeutralPairSumLower F) : NeutralPairLower F := by
  obtain ⟨c, hc, hlow⟩ := hl
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [small, hlow] with r hr hlow
  linarith [h.cross_le hF hr.1 hr.2]

theorem decay (hu : NeutralPairUpper F) (hx : Interior x y) :
    S.Decay (4 / 5) (W x y) := by
  obtain ⟨D, hb⟩ := hx.upper hu
  refine ⟨metric x y * vacuum x y * D, ?_⟩
  filter_upwards [small, hb] with r hr hD
  rw [h.inner_dilate hx hr.1 hr.2, mul_assoc (_ * _) D]
  exact mul_le_mul_of_nonneg_left hD (mul_pos hx.metric_pos hx.vacuum_pos).le

private theorem span_decay (hu : NeutralPairUpper F) :
    ∀ w ∈ {w | ∃ x y : ℂ, Interior x y ∧ W x y = w}, S.Decay (4 / 5) w := by
  rintro _ ⟨x, y, hp, rfl⟩
  exact h.decay hu hp

/-- Upper bounds on the nonzero interior pairs suffice to exclude all lower energies. -/
theorem above (hu : NeutralPairUpper F) (v : H) : S.Above (4 / 5) v :=
  S.dense_above h.span (h.span_decay hu) v

/-- At the reflected witness the power lower bound has a strictly positive
coefficient after restoration of the reflection metric. -/
theorem witness_lower (hl : NeutralPairLower F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), C * r ^ ((4 : ℝ) / 5) ≤
      (⟪W (1/2) (-(1/2)), S.D r (W (1/2) (-(1/2)))⟫_ℂ).re := by
  obtain ⟨c, hc, hb⟩ := hl
  have hp := mul_pos witness.metric_pos witness.vacuum_pos
  refine ⟨_, mul_pos hp hc, ?_⟩
  filter_upwards [small, hb] with r hr hD
  rw [h.inner_dilate witness hr.1 hr.2, frame_witness, mul_assoc (_ * _) c]
  exact mul_le_mul_of_nonneg_left hD hp.le

theorem nonzero (hu : NeutralPairUpper F) (hl : NeutralPairLower F) :
    S.P (4 / 5) (W (1/2) (-(1/2))) ≠ 0 := by
  obtain ⟨_, hc, hl⟩ := h.witness_lower hl
  exact (S.thermal h.span (h.span_decay hu) hc hl).1

/-- Positive normalized thermal eigenstate and the norm fusion limit at the
witness pair. The spectral cutoff laws allow continuous spectrum above 4/5. -/
theorem fusion (hu : NeutralPairUpper F) (hl : NeutralPairLower F) :
    ∃ (A : ℝ) (ε : H), 0 < A ∧ ‖ε‖ = 1 ∧
      (∀ r : ℝ, 0 < r → r < 1 → S.D r ε = (↑(r ^ (4 / 5 : ℝ) : ℝ) : ℂ) • ε) ∧
      Tendsto (fun r : ℝ ↦ (↑(r ^ (-8 / 15 : ℝ) : ℝ) : ℂ) • W (↑(r/2)) (-↑(r/2)))
        (𝓝[>] 0) (𝓝 ((A : ℂ) • ε)) := by
  obtain ⟨_, hc, hl⟩ := h.witness_lower hl
  apply S.thermal_fusion h.span (h.span_decay hu) hc hl
  filter_upwards [small] with r hr
  rw [h.dilate _ _ witness.left witness.right witness.ne r hr.1 hr.2]
  simp [div_eq_mul_inv]

end Model

end StatMech.ThreeState.ThermalPair
