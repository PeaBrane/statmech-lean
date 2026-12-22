module

public import StatMech.Potts.Cubic.Volume.Corner
public import StatMech.Potts.Cubic.Volume.Planar
public import Mathlib.Analysis.Calculus.Monotone

/-!
# Volume limits, the order parameter and the pressure

Free boxes, wired boxes and the torus are ordered, so the order parameter is monotone and
right continuous in the coupling and its threshold is positive. The free box pressures converge.
If free connections decay while wired order is present at some coupling, the free and wired
bond densities differ there, and the pressure has distinct one-sided derivatives.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

variable {d N : ℕ} [NeZero N] {q : ℕ} [NeZero q] {β : ℝ}

set_option linter.unusedVariables false in
/-- Free connection probabilities in a cube are at most those on a torus that contains it. -/
theorem freeArm_le_torus {l r : ℕ} (hN : 2 * l + 2 < N) (hβ : 0 ≤ β) :
    freeArm d q β l r ≤ torusArm d N q β r :=
  Volume.freeArm_le_torusArm (by omega)

theorem freeArm_continuous (d q l r : ℕ) [NeZero q] : Continuous fun β ↦ freeArm d q β l r :=
  Volume.expect_continuous _ q _

theorem order_nonneg (d q : ℕ) [NeZero q] (β : ℝ) : 0 ≤ order d q β :=
  Real.iInf_nonneg fun l ↦ Volume.wiredArm_nonneg d q l β

theorem order_mono (d q : ℕ) [NeZero q] : Monotone (order d q) := fun β _ h ↦
  ciInf_mono ⟨0, by rintro _ ⟨l, rfl⟩; exact Volume.wiredArm_nonneg d q l β⟩
    fun l ↦ Volume.wiredArm_mono d q l h

/-- Right continuity of the order parameter, as an infimum of continuous functions. -/
theorem order_right (d q : ℕ) [NeZero q] {β c : ℝ} (h : order d q β < c) :
    ∃ β' > β, order d q β' < c := by
  obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt h
  have hc := (Volume.wiredArm_continuous d q l).tendsto β |>.eventually_lt_const hl
  obtain ⟨β', hβ', hlt⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi β))).exists
  exact ⟨β', hlt, (Volume.order_le d q l β').trans_lt hβ'⟩

/-- The threshold is positive: there is order at large coupling and none at small coupling. -/
theorem threshold_pos (hd : 2 ≤ d) (q : ℕ) [NeZero q] : 0 < threshold d q := by
  have hd0 : (0 : ℝ) < 2 * d := by positivity
  have hpos : 0 < Real.log (1 + (2 * d : ℝ)⁻¹) := Real.log_pos (by linarith [inv_pos.mpr hd0])
  refine hpos.trans_le (le_csInf (Volume.exists_order_pos hd q) fun β hβ ↦ ?_)
  by_contra! hlt
  refine hβ.2.ne' (Volume.order_eq_zero_of_small ?_)
  have h := Real.exp_lt_exp.mpr hlt
  rw [Real.exp_log (by positivity)] at h
  rw [act_of_nonneg hβ.1, ← lt_div_iff₀' hd0, one_div]
  linarith

theorem order_pos_of_threshold_lt (hd : 2 ≤ d) (h : threshold d q < β) : 0 < order d q β := by
  obtain ⟨b, hb, hlt⟩ := exists_lt_of_csInf_lt (s := {β | 0 ≤ β ∧ 0 < order d q β})
    (Volume.exists_order_pos hd q) h
  exact hb.2.trans_le (order_mono d q hlt.le)

/-- Uniform decay of the free arm in the size of the cube. -/
def FreeDecay (d q : ℕ) [NeZero q] (β : ℝ) : Prop :=
  ∀ ε > 0, ∃ r, ∀ l, freeArm d q β l r ≤ ε

set_option linter.unusedVariables false in
/-- The free pressures converge, by comparison with disjoint translates of a smaller cube. -/
theorem boxPressure_tendsto (hd : 0 < d) (hβ : 0 ≤ β) :
    Tendsto (fun l ↦ boxPressure d q β l) atTop (𝓝 (pressure d q β)) :=
  Volume.pressure_tendsto d q β

/-- If free connections decay while there is wired order, the pressure has a corner. The free and
wired laws differ on connections to a fixed distance, hence in their bond densities. -/
theorem latent_of_order (hd : 2 ≤ d) (hβ : 0 < β) (hf : FreeDecay d q β) (ho : 0 < order d q β) :
    ∃ a b : ℝ, a < b ∧ HasDerivWithinAt (pressure d q) a (Set.Iic β) β ∧
      HasDerivWithinAt (pressure d q) b (Set.Ici β) β := by
  obtain ⟨r, hr⟩ := hf (order d q β / 2) (half_pos ho)
  have hK := Volume.box_pos d (r + 1)
  refine Volume.corner_of_gap (by omega) hβ (c := order d q β / 4 / #(box d (r + 1)))
    (by positivity) ?_
  filter_upwards [eventually_ge_atTop (r + 1),
    (Volume.box_ratio d (r + 1)).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)]
    with l hl hv
  have hb := Volume.box_pos d l
  have hgap := Volume.density_gap (q := q) (β := β) (Nat.succ_pos r) hl
    ((Volume.freeArm_antitone d q (2 * l) β (Nat.le_succ r)).trans (hr (2 * l)))
  rw [lt_div_iff₀ hb] at hv
  have h : order d q β / 4 * #(box d l) ≤
      #(box d (r + 1)) * (Volume.wiredOpen d q β l - Volume.freeOpen d q β l) := by
    refine le_trans ?_ hgap
    linarith [mul_le_mul_of_nonneg_right hv.le (half_pos ho).le]
  rw [← le_sub_iff_add_le', ← sub_div, div_le_div_iff₀ hK hb]
  linarith

/-- The pressure is nondecreasing, so it has no corner at almost every coupling. -/
theorem exists_order_eq_zero (hd : 2 ≤ d) (q : ℕ) [NeZero q] {β β' : ℝ} (hβ : 0 < β) (h : β < β') :
    ∃ γ ∈ Set.Ioo β β', FreeDecay d q γ → order d q γ = 0 := by
  obtain ⟨γ, hγ, hdiff⟩ := (MeasureTheory.Measure.dense_of_ae
    (Volume.pressure_mono d q).ae_differentiableAt).exists_mem_open isOpen_Ioo
      (Set.nonempty_Ioo.mpr h)
  refine ⟨γ, hdiff, fun hf ↦ ?_⟩
  by_contra hne
  obtain ⟨a, b, hab, ha, hb⟩ := latent_of_order hd (hβ.trans hdiff.1) hf
    ((order_nonneg d q γ).lt_of_ne' hne)
  have hd' := DifferentiableAt.hasDerivAt hγ
  have h₁ := (uniqueDiffWithinAt_Iic γ).eq_deriv _ ha hd'.hasDerivWithinAt
  have h₂ := (uniqueDiffWithinAt_Ici γ).eq_deriv _ hb hd'.hasDerivWithinAt
  exact hab.ne (h₁.trans h₂.symm)

end StatMech.Cubic
