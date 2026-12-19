module

public import StatMech.CFT.SpinNull
import StatMech.CFT.Endpoint
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rigidity of the three-state stress tensor

The reflected detector estimate and the thermal Gram inequality squeeze the central charge.
A negative direction at level four then rules out an independent primary of weight two.
`WardDetector` takes reflection positivity and the two analytic limits on a dense word span.
`ContourCore` takes the contour residues and graph approximation on an invariant domain.
`StressData.rigidity` combines these estimates with radial positivity and the vacuum line.
The construction of the spin and contour limits from the lattice remains an input.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.Virasoro

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {c : ℂ}
  {R : Virasoro K c} {u : K}

section Witness

/-- A level-four test descendant chosen to lie in the kernel of the first positive mode. -/
def weightTwoTest (R : Virasoro K c) (u : K) :=
  (-44 : ℂ) • R.word [4] u + (40 : ℂ) • R.word [3, 1] u + (20 : ℂ) • R.word [2, 2] u +
    (-28 : ℂ) • R.word [2, 1, 1] u + (3 : ℂ) • R.word [1, 1, 1, 1] u

private theorem test_one (hv : R.HighestWeight 2 u) : R.mode 1 (R.weightTwoTest u) = 0 := by
  norm_num [weightTwoTest, word_cons, map_add, map_smul, hv.energy, hv.positive 1 (by decide),
    R.comm 1 (-1), R.comm 1 (-2), R.comm 1 (-3), R.comm 1 (-4), R.comm 0 (-1),
    R.comm (-1) (-2)]
  module

private theorem test_two (hc : c = 4 / 5) (hv : R.HighestWeight 2 u) :
    R.mode 2 (R.weightTwoTest u) =
      (-104 : ℂ) • R.mode (-2) u + (144 / 5 : ℂ) • R.mode (-1) (R.mode (-1) u) := by
  norm_num [weightTwoTest, word_cons, map_add, map_smul, hv.energy, hv.positive 1 (by decide),
    hv.positive 2 (by decide), R.comm 2 (-1), R.comm 2 (-2), R.comm 2 (-3), R.comm 2 (-4),
    R.comm 1 (-1), R.comm 0 (-1), R.comm 0 (-2), hc]
  module

private theorem test_three (hc : c = 4 / 5) (hv : R.HighestWeight 2 u) :
    R.mode 3 (R.weightTwoTest u) = (24 : ℂ) • R.mode (-1) u := by
  have h := R.comm 2 1 (R.weightTwoTest u)
  norm_num [test_one hv, test_two hc hv, map_smul, hv.mode_one_two, hv.mode_one_sq] at h
  rw [← sub_eq_of_eq_add' h]
  module

private theorem test_four (hc : c = 4 / 5) (hv : R.HighestWeight 2 u) :
    R.mode 4 (R.weightTwoTest u) = (-48 : ℂ) • u := by
  have h := R.comm 3 1 (R.weightTwoTest u)
  norm_num [test_one hv, test_three hc hv, map_smul, hv.mode_one_one] at h
  calc
    _ = (1 / 2 : ℂ) • ((2 : ℂ) • R.mode 4 (R.weightTwoTest u)) := by module
    _ = _ := by rw [← sub_eq_of_eq_add' h]; module

theorem weightTwoTest_inner (hc : c = 4 / 5) (hu : R.IsUnitary) (hv : R.HighestWeight 2 u) :
    ⟪R.weightTwoTest u, R.weightTwoTest u⟫_ℂ = (-1920) * ⟪u, u⟫_ℂ := by
  conv_lhs =>
    lhs
    unfold weightTwoTest
  unfold IsUnitary at hu
  simp only [word_cons, word_nil, inner_add_left, inner_smul_left, hu, neg_neg]
  norm_num [hc, map_ofNat, test_one hv, test_two hc hv, test_three hc hv, test_four hc hv,
    map_zero, map_add, map_smul, hv.mode_one_one, hv.mode_one_two,
    hv.mode_one_sq, hv.mode_two_two, hv.mode_two_sq, inner_zero_right, inner_add_right,
    inner_smul_right]
  ring

/-- Positivity at c = 4/5 excludes a weight-two primary, without classification. -/
theorem weight_two_vanish (hc : c = 4 / 5) (hu : R.IsUnitary) (hv : R.HighestWeight 2 u) :
    u = 0 := by
  have h := weightTwoTest_inner hc hu hv
  have hn : ‖R.weightTwoTest u‖ ^ 2 = -1920 * ‖u‖ ^ 2 := by
    apply Complex.ofReal_injective
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat] using h
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖R.weightTwoTest u‖, norm_nonneg u])

end Witness

/-- A sequence of reflected probes. Positivity tests the difference between a spin word
and any scalar multiple of the probe. All limits are taken on fixed words. -/
structure WardDetector (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  words : Submodule ℂ H
  dense : Dense (words : Set H)
  ward : words →ₗ[ℂ] ℂ
  square : ℕ → ℝ
  signal : ℕ → words → ℂ
  reflection : ∀ x : words, ∀ a : ℂ, ∀ᶠ n in atTop,
    2 * (conj a * signal n x).re ≤ square n * ‖a‖ ^ 2 + ‖x‖ ^ 2
  calibration : Tendsto square atTop (𝓝 (2 / 5))
  extraction : ∀ x : words, Tendsto (fun n ↦ signal n x) atTop (𝓝 (ward x))

namespace WardDetector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (D : WardDetector H)

def Represents (t : H) : Prop := ∀ x : D.words, ⟪t, (x : H)⟫_ℂ = D.ward x

/-- Pass reflection positivity to the limit, then optimize the probe coefficient. -/
theorem ward_bound (x : D.words) : ‖D.ward x‖ ^ 2 ≤ 2 / 5 * ‖x‖ ^ 2 := by
  have h (a : ℂ) : 2 * (conj a * D.ward x).re ≤ 2 / 5 * ‖a‖ ^ 2 + ‖x‖ ^ 2 := by
    have hs := (Complex.continuous_re.tendsto _).comp ((D.extraction x).const_mul (conj a))
    exact le_of_tendsto_of_tendsto (hs.const_mul 2)
      ((D.calibration.mul_const _).add_const _) (D.reflection x a)
  specialize h (↑(5 / 2 : ℝ) * D.ward x)
  rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul', norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  linarith

theorem norm_bound {t : H} (ht : D.Represents t) : ‖t‖ ^ 2 ≤ 2 / 5 := by
  have h : ∀ x : H, ‖⟪t, x⟫_ℂ‖ ^ 2 ≤ 2 / 5 * ‖x‖ ^ 2 := by
    intro y
    refine D.dense.induction (P := fun x ↦ ‖⟪t, x⟫_ℂ‖ ^ 2 ≤ 2 / 5 * ‖x‖ ^ 2) ?_ ?_ y
    · intro x hx
      rw [ht ⟨x, hx⟩]
      exact D.ward_bound ⟨x, hx⟩
    · exact isClosed_le ((continuous_const.inner continuous_id).norm.pow 2)
        (continuous_const.mul (continuous_id.norm.pow 2))
  specialize h t
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq] at h
  nlinarith

theorem coupling {t v : H} (ht : D.Represents t) (p : ℕ → D.words)
    (hp : Tendsto (fun n ↦ (p n : H)) atTop (𝓝 v))
    (hw : Tendsto (fun n ↦ D.ward (p n)) atTop (𝓝 (1 / 15))) : ⟪t, v⟫_ℂ = 1 / 15 := by
  have hs : Tendsto (fun n ↦ ⟪t, (p n : H)⟫_ℂ) atTop (𝓝 ⟪t, v⟫_ℂ) :=
    tendsto_const_nhds.inner hp
  unfold Represents at ht
  simp_rw [ht] at hs
  exact tendsto_nhds_unique hs hw

/-- On a Hilbert space the detector produces a unique Ward vector. -/
theorem exists_unique [CompleteSpace H] : ∃! t : H, D.Represents t := by
  let f := D.ward.mkContinuous 1 (by
    intro x
    nlinarith [D.ward_bound x, norm_nonneg x, sq_nonneg ‖x‖])
  let t := (InnerProductSpace.toDual ℂ H).symm (f.extend D.words.subtypeL)
  have ht : D.Represents t := by
    intro x
    dsimp only [t]
    rw [InnerProductSpace.toDual_symm_apply]
    exact f.extend_eq (e := D.words.subtypeL) (denseRange_subtype_val.mpr D.dense)
      isUniformEmbedding_subtype_val.isUniformInducing x
  refine ⟨t, ht, fun v hv ↦ ?_⟩
  have h : ∀ y : H, ⟪v - t, y⟫_ℂ = 0 := by
    intro y
    refine D.dense.induction (P := fun x ↦ ⟪v - t, x⟫_ℂ = 0) ?_ ?_ y
    · intro x hx
      rw [inner_sub_left, hv ⟨x, hx⟩, ht ⟨x, hx⟩, sub_self]
    · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (h _))

end WardDetector

universe uK

/-- The invariant domain may be smaller than the Hilbert space containing the spin words.
The second harmonic of normalized pairs converges to U, with Ward value tending to 1/15. -/
def WardExtraction {V : Type uK} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (t U : V) : Prop :=
  ∃ (H : Type uK) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (ι : V →ₗᵢ[ℂ] H) (D : WardDetector H) (p : ℕ → D.words),
    D.Represents (ι t) ∧ Tendsto (fun n ↦ (p n : H)) atTop (𝓝 (ι U)) ∧
      Tendsto (fun n ↦ D.ward (p n)) atTop (𝓝 (1 / 15))

theorem WardExtraction.bounds {t U : K} (h : WardExtraction t U) :
    ‖t‖ ^ 2 ≤ 2 / 5 ∧ ⟪t, U⟫_ℂ = 1 / 15 := by
  obtain ⟨H, _, _, ι, D, p, ht, hp, hw⟩ := h
  have hn := D.norm_bound ht
  have he := D.coupling ht p hp hw
  rw [ι.norm_map] at hn
  rw [ι.inner_map_map] at he
  exact ⟨hn, he⟩

/-- Radial data before central charge and stress normalization have been fixed. -/
structure StressData (R : Virasoro K c) (Ω ε U : K) where
  unitary : R.IsUnitary
  radial : Module.End ℂ K
  positive : ∀ x, 0 ≤ (⟪x, radial x⟫_ℂ).re
  shift : ∀ n x, radial (R.mode n x) = R.mode n (radial x) - (n : ℂ) • R.mode n x
  vacuum_line : ∀ x, radial x = 0 → ∃ z : ℂ, x = z • Ω
  vacuum_norm : ⟪Ω, Ω⟫_ℂ = 1
  vacuum_radial : radial Ω = 0
  vacuum_weight : R.mode 0 Ω = 0
  thermal_ne : ε ≠ 0
  thermal_radial : radial ε = (4 / 5 : ℂ) • ε
  thermal_weight : R.mode 0 ε = (2 / 5 : ℂ) • ε
  pair_radial : radial U = (2 : ℂ) • U
  pair_weight : R.mode 0 U = (2 : ℂ) • U
  pair_global : R.mode 1 U = 0
  extraction : WardExtraction (R.mode (-2) Ω) U

namespace StressData

variable {Ω ε U : K} (d : StressData R Ω ε U)
include d

/-- The positive modes annihilate states of radial energy strictly below one. -/
theorem primary {x : K} {a : ℝ} {h : ℂ} (ha : a < 1)
    (he : d.radial x = (a : ℂ) • x) (hw : R.mode 0 x = h • x) : R.HighestWeight h x := by
  refine ⟨hw, fun n hn ↦ ?_⟩
  have hp := d.positive (R.mode n x)
  rw [d.shift, he, map_smul, ← sub_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_intCast,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re] at hp
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  by_contra hne
  exact (not_lt.mpr hp) (mul_neg_of_neg_of_pos (by linarith) (pow_pos (norm_pos_iff.mpr hne) _))

theorem vacuum : R.HighestWeight 0 Ω := by
  apply d.primary (a := 0) (by norm_num)
  · simp [d.vacuum_radial]
  · simp [d.vacuum_weight]

theorem thermal : R.HighestWeight (2 / 5) ε := by
  apply d.primary (a := 4 / 5) (by norm_num) _ d.thermal_weight
  simpa using d.thermal_radial

theorem stress_inner : ⟪R.mode (-2) Ω, R.mode (-2) Ω⟫_ℂ = c / 2 := by
  rw [(level_two_gram d.unitary d.vacuum).1, d.vacuum_norm]
  simp

private theorem lower {r : ℝ} (hc : c = ↑r) : 4 / 5 ≤ r := by
  subst c
  exact thermal_charge_bound d.unitary d.thermal d.thermal_ne

/-- The vacuum Gram identity determines the real charge. The detector and the nonzero
thermal primary bound it from opposite sides. -/
theorem saturation : c = 4 / 5 ∧ ‖R.mode (-2) Ω‖ ^ 2 = 2 / 5 := by
  have hc : c = (↑(2 * ‖R.mode (-2) Ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
      ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K, d.stress_inner]
    ring
  have he : ‖R.mode (-2) Ω‖ ^ 2 = 2 / 5 := by
    linarith [d.lower hc, d.extraction.bounds.1]
  rw [he] at hc
  exact ⟨hc.trans (by norm_num), he⟩

theorem null : R.thermalVector ε = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [thermal_inner d.unitary d.thermal, d.saturation.1, sub_self, zero_div, zero_mul]

theorem pair_two : R.mode 2 U = (1 / 15 : ℂ) • Ω := by
  have he : d.radial (R.mode 2 U) = 0 := by
    rw [d.shift, d.pair_radial, map_smul]
    norm_num
  obtain ⟨z, hz⟩ := d.vacuum_line _ he
  have hc := d.extraction.bounds.2
  rw [d.unitary, neg_neg, hz, inner_smul_right, d.vacuum_norm, mul_one] at hc
  rw [hz, hc]

theorem stress_eq : R.mode (-2) Ω = (6 : ℂ) • U := by
  apply sub_eq_zero.mp
  apply weight_two_vanish d.saturation.1 d.unitary
  refine ⟨?_, positive_of_one_two ?_ ?_⟩
  · rw [map_sub, map_smul, energy_shift d.vacuum.energy, d.pair_weight]
    norm_num
    module
  · rw [map_sub, map_smul, d.vacuum.mode_one_two, d.pair_global, vacuum_null d.unitary d.vacuum]
    simp
  · rw [map_sub, map_smul, d.vacuum.mode_two_two, d.pair_two, d.saturation.1]
    module

theorem pair_norm : ‖U‖ ^ 2 = 1 / 90 := by
  have hn := d.saturation.2
  rw [d.stress_eq, norm_smul, Complex.norm_ofNat] at hn
  linarith

theorem rigidity : c = 4 / 5 ∧ ‖R.mode (-2) Ω‖ ^ 2 = 2 / 5 ∧
    R.mode (-2) Ω = (6 : ℂ) • U ∧ ‖U‖ ^ 2 = 1 / 90 ∧ R.thermalVector ε = 0 :=
  ⟨d.saturation.1, d.saturation.2, d.stress_eq, d.pair_norm, d.null⟩

/-- Equality in the Ward bound forces a lift to the larger reflection space to have
no component orthogonal to the spin space. -/
theorem no_loss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : K →ₗᵢ[ℂ] H) (w : H) (hw : ‖w‖ ^ 2 ≤ 2 / 5)
    (hp : ∀ x : K, ⟪w, ι x⟫_ℂ = ⟪R.mode (-2) Ω, x⟫_ℂ) :
    w = ι (R.mode (-2) Ω) := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he := norm_sub_sq (𝕜 := ℂ) w (ι (R.mode (-2) Ω))
  rw [hp, inner_self_eq_norm_sq, ι.norm_map, d.saturation.2] at he
  nlinarith [norm_nonneg (w - ι (R.mode (-2) Ω))]

end StressData

namespace WardDetector

/-- The simple outer boundary parameter is dual to the dense parameter 24/5. -/
def loopCharge : ℝ :=
  let κ : ℝ := 16 / (24 / 5)
  1 - 6 * (2 / Real.sqrt κ - Real.sqrt κ / 2) ^ 2

theorem loopCharge_eq : loopCharge = 4 / 5 := by
  let x : ℝ := Real.sqrt (16 / (24 / 5))
  have hx : x ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hx₂ : x ^ 2 = 10 / 3 := by
    unfold x
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  change 1 - 6 * (2 / x - x / 2) ^ 2 = 4 / 5
  field_simp
  nlinarith [congrArg (fun y : ℝ ↦ y ^ 2) hx₂]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normalize a probe after dividing out the two powers of its radius. The amplitude M
may be arbitrary positive. The raw response has the opposite sign to the Ward functional. -/
def of_raw (W : Submodule ℂ H) (hW : Dense (W : Set H)) (ward : W →ₗ[ℂ] ℂ)
    (M : ℝ) (hM : 0 < M) (A : ℕ → ℝ) (B : ℕ → W → ℂ)
    (hpos : ∀ x : W, ∀ a : ℂ, ∀ᶠ n in atTop,
      2 * (conj a * B n x).re ≤ A n * ‖a‖ ^ 2 + ‖x‖ ^ 2)
    (hA : Tendsto A atTop (𝓝 (loopCharge / 2 * M ^ 2)))
    (hB : ∀ x : W, Tendsto (fun n ↦ B n x) atTop (𝓝 (-↑M * ward x))) :
    WardDetector H where
  words := W
  dense := hW
  ward := ward
  square n := A n / M ^ 2
  signal n x := -(B n x) / ↑M
  reflection x a := by
    filter_upwards [hpos x (-a / ↑M)] with n hn
    rw [map_div₀, map_neg, Complex.conj_ofReal, norm_div, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hM] at hn
    rw [show conj a * (-B n x / ↑M) = -conj a / ↑M * B n x by ring,
      show A n / M ^ 2 * ‖a‖ ^ 2 = A n * (‖a‖ / M) ^ 2 by ring]
    exact hn
  calibration := by
    have h := hA.div_const (M ^ 2)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hM.ne'), loopCharge_eq] at h
    simpa only [show (4 : ℝ) / 5 / 2 = 2 / 5 by norm_num] using h
  extraction x := by
    have h := (hB x).neg.div_const (↑M : ℂ)
    have hm : (↑M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [neg_mul, neg_neg, mul_div_cancel_left₀ _ hm] at h
    exact h

/-- Cubic Ward operator on a pair after dividing by its two-point function.
The two logarithmic derivatives are opposite and the spin weight is 1/15. -/
def pairWard (x y : ℂ) : ℂ :=
  x ^ 3 * (-(2 / 15) / (x - y)) + y ^ 3 * (2 / 15 / (x - y)) +
    3 * (1 / 15) * (x ^ 2 + y ^ 2)

theorem pairWard_eq {x y : ℂ} (hne : x ≠ y) :
    pairWard x y = 1 / 15 * (x - y) ^ 2 := by
  have hd := sub_ne_zero.mpr hne
  unfold pairWard
  field_simp
  ring

variable {I : Type*} (D : WardDetector H)

/-- Angular projection by a finite quadrature. Dividing by the squared separation
combines the negative second character with radial normalization. -/
def harmonic (s : Finset I) (w x y : I → ℂ) (p : I → D.words) : D.words :=
  ∑ i ∈ s, (w i / (x i - y i) ^ 2) • p i

theorem harmonic_ward (s : Finset I) (w x y : I → ℂ) (p : I → D.words)
    (hw : ∑ i ∈ s, w i = 1) (hne : ∀ i ∈ s, x i ≠ y i)
    (hp : ∀ i ∈ s, D.ward (p i) = pairWard (x i) (y i)) :
    D.ward (D.harmonic s w x y p) = 1 / 15 := by
  unfold harmonic
  rw [map_sum]
  calc
    _ = ∑ i ∈ s, w i * (1 / 15) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hd := sub_ne_zero.mpr (hne i hi)
      rw [map_smul, smul_eq_mul, hp i hi, pairWard_eq (hne i hi)]
      field_simp
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

end WardDetector

/-- Construct the extraction hypothesis from normalized two-spin data at separated
points and convergence of finite angular sums. -/
theorem WardExtraction.of_pairs {V H : Type uK} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {I : Type*} {t U : V} (ι : V →ₗᵢ[ℂ] H)
    (D : WardDetector H) (ht : D.Represents (ι t)) (s : ℕ → Finset I)
    (w x y : ℕ → I → ℂ) (p : ℕ → I → D.words)
    (hw : ∀ n, ∑ i ∈ s n, w n i = 1) (hne : ∀ n, ∀ i ∈ s n, x n i ≠ y n i)
    (hp : ∀ n, ∀ i ∈ s n, D.ward (p n i) = WardDetector.pairWard (x n i) (y n i))
    (hv : Tendsto (fun n ↦ (D.harmonic (s n) (w n) (x n) (y n) (p n) : H))
      atTop (𝓝 (ι U))) : WardExtraction t U := by
  refine ⟨H, inferInstance, inferInstance, ι, D,
    fun n ↦ D.harmonic (s n) (w n) (x n) (y n) (p n), ht, hv, ?_⟩
  have he := fun n ↦ D.harmonic_ward _ _ _ _ _ (hw n) (hne n) (hp n)
  simp_rw [he]
  exact tendsto_const_nhds

/-- The fourth-order pole tested on the two contour powers. -/
def stressResidue (C : ℂ) (m n : ℤ) : ℂ :=
  if m + n = 0 then C * ((m : ℂ) + 1) * m * (m - 1) / 6 else 0

/-- Contour data on words in H, with graph limits in the invariant domain K. The
residue identity tests one contour on each word, so no product of unbounded operators
on words is assumed. The contributions from the double and simple pole are separate. -/
structure ContourCore (K H : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : ℂ) where
  embed : K →ₗᵢ[ℂ] H
  mode : ℤ → Module.End ℂ K
  words : Set H
  contour : ℤ → words → H
  graph : ∀ x : K, ∃ p : ℕ → words, Tendsto (fun i ↦ (p i : H)) atTop (𝓝 (embed x)) ∧
    ∀ n, Tendsto (fun i ↦ contour n (p i)) atTop (𝓝 (embed (mode n x)))
  adjoint : ∀ n (x y : words), ⟪contour n x, (y : H)⟫_ℂ = ⟪(x : H), contour (-n) y⟫_ℂ
  residues : ∀ m n (x y : words),
    ⟪contour (-m) x, contour n y⟫_ℂ - ⟪contour (-n) x, contour m y⟫_ℂ =
      (2 * ((m : ℂ) + 1) - (m + n + 2 : ℂ)) * ⟪(x : H), contour (m + n) y⟫_ℂ +
      stressResidue C m n * ⟪(x : H), (y : H)⟫_ℂ

namespace ContourCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : ℂ}
  (D : ContourCore K H C)

theorem mode_adjoint (n : ℤ) (x y : K) :
    ⟪D.mode n x, y⟫_ℂ = ⟪x, D.mode (-n) y⟫_ℂ := by
  obtain ⟨p, hp, h⟩ := D.graph x
  obtain ⟨q, hq, k⟩ := D.graph y
  have he := tendsto_nhds_unique_of_forall ((h n).inner (𝕜 := ℂ) hq)
    (hp.inner (𝕜 := ℂ) (k (-n))) (fun i ↦ D.adjoint n (p i) (q i))
  simpa only [D.embed.inner_map_map] using he

theorem mode_form (m n : ℤ) (x y : K) :
    ⟪D.mode (-m) x, D.mode n y⟫_ℂ - ⟪D.mode (-n) x, D.mode m y⟫_ℂ =
      ((m : ℂ) - n) * ⟪x, D.mode (m + n) y⟫_ℂ + stressResidue C m n * ⟪x, y⟫_ℂ := by
  obtain ⟨p, hp, h⟩ := D.graph x
  obtain ⟨q, hq, k⟩ := D.graph y
  have hl := ((h (-m)).inner (𝕜 := ℂ) (k n)).sub ((h (-n)).inner (𝕜 := ℂ) (k m))
  have hr := ((hp.inner (𝕜 := ℂ) (k (m + n))).const_mul
    (2 * ((m : ℂ) + 1) - (m + n + 2 : ℂ))).add
    ((hp.inner (𝕜 := ℂ) hq).const_mul (stressResidue C m n))
  have he := tendsto_nhds_unique_of_forall hl hr (fun i ↦ D.residues m n (p i) (q i))
  simpa only [D.embed.inner_map_map,
    show 2 * ((m : ℂ) + 1) - (m + n + 2 : ℂ) = (m : ℂ) - n by ring] using he

/-- The fourth pole gives central charge twice its coefficient. -/
def toVirasoro : Virasoro K (2 * C) where
  mode := D.mode
  comm m n y := by
    apply ext_inner_left ℂ
    intro x
    have he := D.mode_form m n x y
    rw [D.mode_adjoint, neg_neg, D.mode_adjoint, neg_neg] at he
    rw [inner_add_right, inner_add_right, inner_smul_right, eq_add_of_sub_eq he]
    unfold stressResidue
    split
    · rw [inner_smul_right]
      ring
    · rw [inner_zero_right]
      ring

theorem unitary : D.toVirasoro.IsUnitary := D.mode_adjoint

theorem word_adjoint (n : ℤ) (x : K) (y : D.words) :
    ⟪D.embed (D.mode n x), (y : H)⟫_ℂ = ⟪D.embed x, D.contour (-n) y⟫_ℂ := by
  obtain ⟨p, hp, h⟩ := D.graph x
  exact tendsto_nhds_unique_of_forall ((h n).inner tendsto_const_nhds)
    (hp.inner tendsto_const_nhds) (fun i ↦ D.adjoint n (p i) y)

/-- The residue of the second mode against the vacuum identifies the Ward vector
on the detector word span, even when the words have unbounded energy. -/
theorem represents (A : WardDetector H) (Ω : K) (i : A.words → D.words)
    (hi : ∀ x, (i x : H) = (x : H))
    (h : ∀ x, ⟪D.embed Ω, D.contour 2 (i x)⟫_ℂ = A.ward x) :
    A.Represents (D.embed (D.mode (-2) Ω)) := by
  intro x
  rw [← hi x, D.word_adjoint, neg_neg, h]

/-- Translation invariance of the overlap on words gives global primarity. -/
theorem global_primary {U : K} (h : ∀ w, ⟪D.embed U, D.contour (-1) w⟫_ℂ = 0) :
    D.mode 1 U = 0 := by
  obtain ⟨p, hp, _⟩ := D.graph (D.mode 1 U)
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← D.embed.inner_map_map]
  refine tendsto_nhds_unique_of_forall (tendsto_const_nhds.inner hp) tendsto_const_nhds ?_
  intro i
  rw [D.word_adjoint, h]

end ContourCore

namespace StressData

variable {Ω ε U : K} (d : StressData R Ω ε U)

/-- The same modes at the charge used by the spin and thermal null relations. -/
def normalized : Virasoro K (4 / 5) where
  mode := R.mode
  comm m n x := by
    rw [R.comm]
    have hc := d.saturation.1
    congr 1
    split
    · rw [show (((m : ℂ) ^ 3 - m) * c / 12) = ((m : ℂ) ^ 3 - m) * (4 / 5) / 12 by
        rw [hc]]
    · rfl

theorem normalized_unitary : d.normalized.IsUnitary := d.unitary

theorem normalized_thermal : d.normalized.HighestWeight (2 / 5) ε :=
  ⟨d.thermal.energy, d.thermal.positive⟩

/-- A scalar spin of dimension 2/15 is primary and obeys the sixth-level null relation. -/
theorem spin {s : K} (he : d.radial s = (2 / 15 : ℂ) • s)
    (hw : R.mode 0 s = (1 / 15 : ℂ) • s) :
    d.normalized.HighestWeight (1 / 15) s ∧ d.normalized.spinNull s = 0 := by
  have hp := d.primary (a := 2 / 15) (by norm_num) (by simpa using he) hw
  have hs : d.normalized.HighestWeight (1 / 15) s := ⟨hp.energy, hp.positive⟩
  exact ⟨hs, spin_null d.normalized_unitary hs⟩

include d in
/-- The mode norm identity on the common domain after fixing the charge. -/
theorem mode_norm_sq (n : ℤ) (v : K) :
    ‖R.mode (-n) v‖ ^ 2 = ‖R.mode n v‖ ^ 2 + 2 * n * (⟪v, R.mode 0 v⟫_ℂ).re +
      ((n : ℝ) ^ 3 - n) / 15 * ‖v‖ ^ 2 := by
  have h : ⟪R.mode (-n) v, R.mode (-n) v⟫_ℂ =
      ⟪R.mode n v, R.mode n v⟫_ℂ + (↑(2 * n : ℝ) : ℂ) * ⟪v, R.mode 0 v⟫_ℂ +
      (↑(((n : ℝ) ^ 3 - n) / 15 : ℝ) : ℂ) * ⟪v, v⟫_ℂ := by
    rw [d.unitary, neg_neg, d.unitary n, R.comm, add_neg_cancel, ite_eq_left rfl,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    have hc := d.saturation.1
    rw [show ((n : ℂ) ^ 3 - n) * c / 12 = ((n : ℂ) ^ 3 - n) / 15 by rw [hc]; ring]
    push_cast
    ring
  have he := congrArg Complex.re h
  rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq, ← RCLike.re_to_complex (x := ⟪v, v⟫_ℂ), inner_self_eq_norm_sq] at he
  exact he

end StressData
end StatMech.Virasoro
