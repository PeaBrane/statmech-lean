module

public import StatMech.CFT.ThermalPair.Boost
public import StatMech.CFT.ThermalPair.Reflection
public import StatMech.CFT.ThermalAction.Primary

/-!
# Thermal fusion of the three-state Potts spin pair

The finite inputs are increment bounds and successful FK explorations for
the sum of the two charge orientations. The analytic inputs describe the
point-spin limit and the reflected pair space with its disk action.
The positive coefficient, simplicity, rotation weight and fusion limits
are conclusions.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.ThreeState.ThermalPair
open RadialGap SquareBox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : Spectrum H} {W : ℂ → ℂ → H} {A : S.DiskAction}

def scaledPair (W : ℂ → ℂ → H) (p x y : ℂ) (t : ℝ) : H :=
  (↑(t ^ (-8 / 15 : ℝ) : ℝ) : ℂ) • W (p + t * x) (p + t * y)

/-- The same normalized scalar and amplitude work at every center and for
every separated pair shape. The field is fixed by the positive choice at
the reference pair. -/
structure ThermalField (A : S.DiskAction) (W : ℂ → ℂ → H) (c : ℝ) (ε : H) : Prop where
  positive : 0 < c
  unit : ‖ε‖ = 1
  witness : S.P (4/5) (W (1/2) (-(1/2))) = (c : ℂ) • ε
  energy : ∀ r : ℝ, 0 < r → r < 1 → S.D r ε = (↑(r ^ (4/5 : ℝ) : ℝ) : ℂ) • ε
  invariant : ∀ θ, A.R θ ε = ε
  fusion : ∀ p x y : ℂ, ‖p‖ < 1 → x ≠ y →
    Tendsto (scaledPair W p x y) (𝓝[>] 0)
      (𝓝 ((↑(c * ‖x-y‖ ^ (8/15 : ℝ) : ℝ) : ℂ) • A.center p ε))
  kernel : ∀ p q : ℂ, ‖p‖ < 1 → ‖q‖ < 1 →
    ⟪A.center p ε, A.center q ε⟫_ℂ = (↑(‖1 - conj p * q‖ ^ (-8/5 : ℝ) : ℝ) : ℂ)
  mixed : A.FixPairLaw W → ∀ p x y : ℂ, ‖p‖ < 1 → ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
    ⟪A.center p ε, W x y⟫_ℂ = (↑(c * ‖x-y‖ ^ (8/15 : ℝ) *
      ‖(1-conj p*x)*(1-conj p*y)‖ ^ (-(4/5 : ℝ)) : ℝ) : ℂ)
  compact : ContinuousOn (fun z : ℂ × ℂ => W z.1 z.2)
      {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 ∧ z.1 ≠ z.2} →
    (∀ (p : ℂ) (s : ℝ), 0 < s → ‖p‖ + s < 1 → ∀ v, ‖A.T p s v‖ ≤ ‖v‖) →
    ∀ K : Set (ℂ × ℂ × ℂ), IsCompact K → (∀ z ∈ K, ‖z.1‖ < 1 ∧ z.2.1 ≠ z.2.2) →
    TendstoUniformlyOn (fun t z => scaledPair W z.1 z.2.1 z.2.2 t)
      (fun z => (↑(c * ‖z.2.1-z.2.2‖ ^ (8/15 : ℝ) : ℝ) : ℂ) • A.center z.1 ε) (𝓝[>] 0) K
  primary : ContinuousOn (fun z : ℂ × ℂ => W z.1 z.2)
      {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 ∧ z.1 ≠ z.2} →
    (∀ (p : ℂ) (s : ℝ), 0 < s → ‖p‖ + s < 1 → ∀ v, ‖A.T p s v‖ ≤ ‖v‖) →
    ∀ (K : H →L[ℂ] H) (f : ℂ → ℂ), Spectrum.DiskAction.CovariantPair W K f →
    ∀ p b : ℂ, ‖p‖ < 1 → ‖f p‖ < 1 → b ≠ 0 → HasDerivAt f b p →
      K (A.center p ε) = (↑(‖b‖ ^ (4/5 : ℝ) : ℝ) : ℂ) • A.center (f p) ε
  normalization : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
    Tendsto (fun t : ℝ => ‖x-y‖ ^ (-16/15 : ℝ) *
      (t ^ (-(4/5 : ℝ)) * (⟪W x y, S.D t (W x y)⟫_ℂ).re)) (𝓝[>] 0) (𝓝 (c ^ 2))

/-- From the finite two-orientation estimates to the unique thermal line.
No disjoint-arm error hypothesis is used in the lower estimate. -/
theorem Model.thermal_field [CompleteSpace H] (I : ArmInput) (M : Model S I.F W)
    (B : PairScale) (hu : I.MixingData) (hl : I.SumData B)
    (A : S.DiskAction) (hc : A.Coherent) (hr : A.Circle) (hw : A.PairLaw W) :
    (∀ v, S.Above (4/5) v) ∧ Module.finrank ℂ (LinearMap.range (S.P (4/5)).toLinearMap) = 1 ∧
      ∃ c ε, ThermalField A W c ε := by
  obtain ⟨h, hn⟩ := M.thermal_of_boost I B hu hl
  have rot := A.scalar h hc hr
  obtain ⟨hrank, c, ε, hpos, hunit, he, hd, hf⟩ := A.thermal_scalar h rot hw M.dense hn
  have hε := Spectrum.fixed_of_normalized hpos he
  refine ⟨h, hrank, c, ε, hpos, hunit, he, hd, ?_, hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    simpa only [hε] using rot θ ε
  · exact fun _ _ hp hq => A.center_inner h hc rot hε hunit hp hq
  · exact fun hg _ _ _ hp hx hy hxy => A.center_pair h rot hw hg hε hunit he hp hx hy hxy
  · exact fun hcont ht _ hk hk' => A.thermal_scalar_compact h rot hw he hcont ht hk hk'
  · exact fun hcont ht _ _ hk _ _ hp hq hb hf' =>
      A.primary h rot hw hcont ht hpos he hk hp hq hb hf'
  · exact fun _ _ hx hy hxy => A.overlap_normalization h rot hw hpos hunit he hx hy hxy

namespace ThermalField

variable {c c' : ℝ} {ε ε' : H}

/-- Fixing the norm and the positive coefficient removes all phase ambiguity. -/
theorem unique (h : ThermalField A W c ε) (h' : ThermalField A W c' ε') :
    c = c' ∧ ε = ε' := by
  have he := h.witness.symm.trans h'.witness
  have heq := congrArg norm he
  simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg h.positive.le,
    Real.norm_of_nonneg h'.positive.le, h.unit, h'.unit, mul_one] at heq
  subst c'
  exact ⟨rfl, smul_right_injective H (Complex.ofReal_ne_zero.mpr h.positive.ne') he⟩

/-- Both pairs can contract at independent rates. The centers may coincide
because one of the two factors is reflected in the radial inner product. -/
theorem two_pair_limit (h : ThermalField A W c ε) {p q x y u v : ℂ}
    (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hxy : x ≠ y) (huv : u ≠ v)
    {ι : Type*} {l : Filter ι} {r s : ι → ℝ}
    (hr : Tendsto r l (𝓝[>] 0)) (hs : Tendsto s l (𝓝[>] 0)) :
    Tendsto (fun i => ⟪scaledPair W p x y (r i), scaledPair W q u v (s i)⟫_ℂ) l
      (𝓝 (↑(c ^ 2 * ‖x-y‖ ^ (8/15 : ℝ) * ‖u-v‖ ^ (8/15 : ℝ) *
        ‖1 - conj p * q‖ ^ (-8/5 : ℝ) : ℝ) : ℂ)) := by
  have ht := ((h.fusion p x y hp hxy).comp hr).inner (𝕜 := ℂ) ((h.fusion q u v hq huv).comp hs)
  rw [inner_smul_left, inner_smul_right, h.kernel p q hp hq, Complex.conj_ofReal] at ht
  have he : (↑(c * ‖x-y‖ ^ (8/15 : ℝ) : ℝ) : ℂ) *
      ((↑(c * ‖u-v‖ ^ (8/15 : ℝ) : ℝ) : ℂ) * (↑(‖1 - conj p * q‖ ^ (-8/5 : ℝ) : ℝ) : ℂ)) =
      (↑(c ^ 2 * ‖x-y‖ ^ (8/15 : ℝ) * ‖u-v‖ ^ (8/15 : ℝ) *
        ‖1 - conj p * q‖ ^ (-8/5 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    ring
  rw [he] at ht
  exact ht

private theorem reflected_inside {p : ℂ} (hp : 1 < ‖p‖) : ‖reflect p‖ < 1 := by
  rw [reflect, norm_inv, Complex.norm_conj]
  exact inv_lt_one_of_one_lt₀ hp

private theorem reflected_distance {p : ℂ} (hp : 1 < ‖p‖) (x : ℂ) :
    ‖p‖ * ‖1 - conj (reflect p) * x‖ = ‖p - x‖ := by
  have hp' : p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hp)
  rw [← norm_mul, reflect, map_inv₀, starRingEnd_self_apply, mul_sub, mul_one,
    ← mul_assoc, mul_inv_cancel₀ hp', one_mul]

/-- Reflecting the exterior insertion gives the normalized plane two-point law. -/
theorem reflected_two (h : ThermalField A W c ε) {p q : ℂ} (hp : 1 < ‖p‖) (hq : ‖q‖ < 1) :
    (↑(‖p‖ ^ (-8/5 : ℝ) : ℝ) : ℂ) * ⟪A.center (reflect p) ε, A.center q ε⟫_ℂ =
      (↑(‖p-q‖ ^ (-8/5 : ℝ) : ℝ) : ℂ) := by
  rw [h.kernel _ _ (reflected_inside hp) hq, ← Complex.ofReal_mul,
    ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), reflected_distance hp]

/-- The same amplitude appears in the separated scalar-spin-spin function. -/
theorem reflected_three (h : ThermalField A W c ε) (hg : A.FixPairLaw W) {p x y : ℂ}
    (hp : 1 < ‖p‖) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    (↑(‖p‖ ^ (-8/5 : ℝ) : ℝ) : ℂ) * ⟪A.center (reflect p) ε, W x y⟫_ℂ =
      (↑(c * ‖x-y‖ ^ (8/15 : ℝ) * ‖(p-x)*(p-y)‖ ^ (-(4/5 : ℝ)) : ℝ) : ℂ) := by
  rw [h.mixed hg _ _ _ (reflected_inside hp) hx hy hxy, ← Complex.ofReal_mul,
    norm_mul, norm_mul, ← reflected_distance hp x, ← reflected_distance hp y,
    show (-8/5 : ℝ) = -(4/5) + -(4/5) by norm_num, Real.rpow_add (zero_lt_one.trans hp)]
  rw [Real.mul_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  congr 1
  ring

end ThermalField
end StatMech.ThreeState.ThermalPair
