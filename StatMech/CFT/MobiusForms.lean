module

public import StatMech.CFT.SpinIdentification
import StatMech.Potts.Exhaustion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FinCases

/-!
# Möbius covariance and primary spin forms

Interpolate between separated triples in the finite plane. The same map transports
a fourth point exactly when the two cross ratios agree. This reduces the three-point
function to one real coefficient and the four-point functions to functions of one
complex variable. One value at unit distance fixes the two-point normalization.
Covariance can be checked by passing differences of discrete spin moments to the
limit. Continuity of the separated four-point functions is a separate input.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState

/-- A fractional linear transformation, used only off its pole. -/
structure Mobius where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  det_ne : a * d - b * c ≠ 0

namespace Mobius
variable (m : Mobius) {n : ℕ} {x : Fin n → ℂ} {z w : ℂ}

def denom (z : ℂ) : ℂ := m.c * z + m.d

def apply (z : ℂ) : ℂ := (m.a * z + m.b) / m.denom z

/-- Local length scale of the transformation. -/
def jac (z : ℂ) : ℝ := ‖m.a * m.d - m.b * m.c‖ / ‖m.denom z‖ ^ 2

theorem jac_eq_norm_deriv (hz : m.denom z ≠ 0) : m.jac z = ‖deriv m.apply z‖ := by
  have ha : HasDerivAt (fun u ↦ m.a * u + m.b) m.a z := by
    simpa using ((hasDerivAt_id' z).const_mul m.a).add_const m.b
  have hc : HasDerivAt (fun u ↦ m.c * u + m.d) m.c z := by
    simpa using ((hasDerivAt_id' z).const_mul m.c).add_const m.d
  have h : HasDerivAt m.apply ((m.a * m.d - m.b * m.c) / m.denom z ^ 2) z := by
    rw [show m.a * m.d - m.b * m.c = m.a * m.denom z - (m.a * z + m.b) * m.c by
      unfold denom
      ring]
    exact ha.fun_div hc hz
  rw [h.deriv, norm_div, norm_pow, jac]

theorem jac_pos (hz : m.denom z ≠ 0) : 0 < m.jac z :=
  div_pos (norm_pos_iff.mpr m.det_ne) (pow_pos (norm_pos_iff.mpr hz) _)

theorem sub_apply (hz : m.denom z ≠ 0) (hw : m.denom w ≠ 0) :
    m.apply z - m.apply w =
      (m.a * m.d - m.b * m.c) * (z - w) / (m.denom z * m.denom w) := by
  rw [apply, apply, div_sub_div _ _ hz hw]
  unfold denom
  ring

theorem injective (hx : Function.Injective x) (hd : ∀ i, m.denom (x i) ≠ 0) :
    Function.Injective (m.apply ∘ x) := by
  intro i j he
  by_contra hn
  have h := sub_eq_zero.mpr he
  rw [Function.comp_apply, Function.comp_apply, m.sub_apply (hd i) (hd j)] at h
  exact div_ne_zero (mul_ne_zero m.det_ne (sub_ne_zero.mpr (hx.ne hn)))
    (mul_ne_zero (hd i) (hd j)) h

theorem norm_sub_sq (hz : m.denom z ≠ 0) (hw : m.denom w ≠ 0) :
    ‖m.apply z - m.apply w‖ ^ 2 = ‖z - w‖ ^ 2 * m.jac z * m.jac w := by
  rw [m.sub_apply hz hw, norm_div, norm_mul, norm_mul, div_pow, mul_pow, mul_pow, jac, jac]
  ring

/- With p and q nonzero, interpolate u ↦ v by equating homogeneous coordinates.
The two coordinates cannot vanish together. -/
private theorem interpolate {a b c d p q : ℂ} (hab : a ≠ b) (hcd : c ≠ d)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ m : Mobius, ∀ u v : ℂ, (a - u) * q * (v - d) = (u - b) * p * (c - v) →
      m.denom u ≠ 0 ∧ m.apply u = v := by
  let m : Mobius := {
    a := c * p - d * q
    b := d * q * a - c * p * b
    c := p - q
    d := q * a - p * b
    det_ne := by
      convert mul_ne_zero (mul_ne_zero hp hq)
        (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd)) using 1
      ring }
  refine ⟨m, ?_⟩
  intro u v he
  have hd : m.denom u ≠ 0 := by
    intro h
    simp only [denom, m] at h
    have hu : (u - b) * (p * (c - d)) = 0 := by
      linear_combination (v - d) * h - he
    have hub := sub_eq_zero.mp
      ((mul_eq_zero.mp hu).resolve_right (mul_ne_zero hp (sub_ne_zero.mpr hcd)))
    subst u
    apply mul_ne_zero (sub_ne_zero.mpr hab) hq
    linear_combination h
  refine ⟨hd, (div_eq_iff hd).mpr ?_⟩
  simp only [denom, m]
  linear_combination -he

/-- Match three marked points, with a homogeneous cross multiplication condition
on any further marked points. This condition holds even at the three anchors. -/
theorem transport {y : Fin n → ℂ} (hx : Function.Injective x) (hy : Function.Injective y)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : ∀ t, (x i - x t) * (x j - x k) * ((y i - y j) * (y t - y k)) =
      (y i - y t) * (y j - y k) * ((x i - x j) * (x t - x k))) :
    ∃ m : Mobius, (∀ t, m.denom (x t) ≠ 0) ∧ m.apply ∘ x = y := by
  obtain ⟨m, hm⟩ := interpolate (hx.ne hik) (hy.ne hik)
    (mul_ne_zero (sub_ne_zero.mpr (hy.ne hjk)) (sub_ne_zero.mpr (hx.ne hij)))
    (mul_ne_zero (sub_ne_zero.mpr (hy.ne hij)) (sub_ne_zero.mpr (hx.ne hjk)))
  have ht (t) : m.denom (x t) ≠ 0 ∧ m.apply (x t) = y t := by
    apply hm
    linear_combination he t
  exact ⟨m, fun t ↦ (ht t).1, funext fun t ↦ (ht t).2⟩

theorem transit_three {x y : Fin 3 → ℂ} (hx : Function.Injective x)
    (hy : Function.Injective y) :
    ∃ m : Mobius, (∀ i, m.denom (x i) ≠ 0) ∧ m.apply ∘ x = y := by
  apply transport hx hy (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  intro t
  fin_cases t <;> simp
  ring

theorem transit_four {x y : Fin 4 → ℂ} (hx : Function.Injective x)
    (hy : Function.Injective y) (he : spinRatio x = spinRatio y) :
    ∃ m : Mobius, (∀ i, m.denom (x i) ≠ 0) ∧ m.apply ∘ x = y := by
  apply transport hx hy (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide)
  intro t
  fin_cases t
  · simp
  · exact (div_eq_div_iff
      (mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide))) (sub_ne_zero.mpr (hx.ne (by decide))))
      (mul_ne_zero (sub_ne_zero.mpr (hy.ne (by decide)))
        (sub_ne_zero.mpr (hy.ne (by decide))))).mp he
  · simp
    ring
  · simp

theorem spinRatio_invariant {x : Fin 4 → ℂ} (hx : Function.Injective x)
    (hd : ∀ i, m.denom (x i) ≠ 0) : spinRatio (m.apply ∘ x) = spinRatio x := by
  have hy := m.injective hx hd
  apply (div_eq_div_iff
    (mul_ne_zero (sub_ne_zero.mpr (hy.ne (by decide))) (sub_ne_zero.mpr (hy.ne (by decide))))
    (mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide))) (sub_ne_zero.mpr (hx.ne (by decide))))).mpr
  simp only [Function.comp_apply, m.sub_apply (hd _) (hd _), div_mul_div_comm]
  ring

theorem threeFactor_apply {x : Fin 3 → ℂ} (hd : ∀ i, m.denom (x i) ≠ 0) :
    threeFactor (m.apply ∘ x) =
      (∏ i, m.jac (x i) ^ ((-2 : ℝ) / 15)) * threeFactor x := by
  have hj (i) (_ : i ∈ Finset.univ) : 0 ≤ m.jac (x i) := (m.jac_pos (hd i)).le
  unfold threeFactor
  rw [Real.finsetProd_rpow _ _ hj, ← Real.mul_rpow (Finset.prod_nonneg hj) (by positivity)]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (mul_nonneg (Finset.prod_nonneg hj) (by positivity))).mp
  simp only [Function.comp_apply, Fin.prod_univ_three, mul_pow, m.norm_sub_sq (hd _) (hd _)]
  ring

theorem fourFactor_apply {x : Fin 4 → ℂ} (hd : ∀ i, m.denom (x i) ≠ 0) :
    FourCharts.primary.factor (m.apply ∘ x) =
      ↑(∏ i, m.jac (x i) ^ ((-2 : ℝ) / 15)) * FourCharts.primary.factor x := by
  have hj (i) (_ : i ∈ Finset.univ) : 0 ≤ m.jac (x i) := (m.jac_pos (hd i)).le
  have hexp : (-4 : ℝ) / 15 = (↑(2 : ℕ) : ℝ) * ((-2 : ℝ) / 15) := by norm_num
  simp only [FourCharts.primary, Function.comp_apply, ← Complex.ofReal_mul, hexp,
    Real.rpow_natCast_mul (norm_nonneg _), Real.finsetProd_rpow _ _ hj]
  rw [← Real.mul_rpow (Finset.prod_nonneg hj) (sq_nonneg _)]
  congr 2
  rw [norm_mul, norm_mul, mul_pow, m.norm_sub_sq (hd 0) (hd 2), m.norm_sub_sq (hd 1) (hd 3),
    Fin.prod_univ_four]
  ring

end Mobius

/-- Spin primary covariance on finite, separated configurations, with dimension 2/15. -/
def MobiusCovariant (F : Correlations) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x → ∀ m : Mobius,
    (∀ i, m.denom (x i) ≠ 0) →
    F n s (m.apply ∘ x) = ↑(∏ i, m.jac (x i) ^ ((-2 : ℝ) / 15)) * F n s x

/-- Vanishing covariance error for the actual normalized discrete moments.
The two sets of marked points are evaluated on the same mesh. -/
def AsymptoticMobiusCovariant (M : ℕ → SpinMesh) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x → ∀ m : Mobius,
    (∀ i, m.denom (x i) ≠ 0) →
    Tendsto (fun k ↦ (M k).moment n s (m.apply ∘ x) -
      ↑(∏ i, m.jac (x i) ^ ((-2 : ℝ) / 15)) * (M k).moment n s x) atTop (𝓝 0)

variable {F : Correlations} {M : ℕ → SpinMesh}

/-- The discrete error criterion implies exact covariance for any pointwise limit. -/
theorem SpinLimit.mobiusCovariant (h : SpinLimit M F) (ha : AsymptoticMobiusCovariant M) :
    MobiusCovariant F := by
  intro n s x hx m hd
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique
    ((h s _ (m.injective hx hd)).sub ((h s x hx).const_mul _)) (ha s x hx m hd)

theorem SpinLimit.mobiusCovariant_iff (h : SpinLimit M F) :
    MobiusCovariant F ↔ AsymptoticMobiusCovariant M := by
  refine ⟨?_, h.mobiusCovariant⟩
  intro hc n s x hx m hd
  rw [← sub_eq_zero.mpr (hc s x hx m hd)]
  exact (h s _ (m.injective hx hd)).sub ((h s x hx).const_mul _)

/-- An affine transformation transports the reference pair to any distinct pair. -/
theorem MobiusCovariant.two (hc : MobiusCovariant F) (s : Fin 2 → Bool) (x y : ℂ)
    (hxy : x ≠ y) :
    F 2 s ![x,y] = ↑(‖x - y‖ ^ ((-4 : ℝ) / 15)) * F 2 s ![0,1] := by
  let m : Mobius := ⟨y - x, x, 0, 1, by simpa using sub_ne_zero.mpr hxy.symm⟩
  have hm : m.apply ∘ ![0,1] = ![x,y] := by
    funext i
    fin_cases i <;> simp [Mobius.apply, Mobius.denom, m]
  have hj (z : ℂ) : m.jac z = ‖x - y‖ := by
    simp [Mobius.jac, Mobius.denom, m, norm_sub_rev y x]
  have hd (i : Fin 2) : m.denom (![0,1] i) ≠ 0 := by simp [Mobius.denom, m]
  rw [← hm, hc s _ (Matrix.injective_pair_iff_ne.mpr zero_ne_one) m hd, Fin.prod_univ_two,
    hj, hj, ← Real.rpow_add (norm_sub_pos_iff.mpr hxy),
    show (-2 : ℝ) / 15 + -2 / 15 = -4 / 15 by norm_num]

/-- For a covariant spin limit, a single unit-separation moment fixes all orders ≤ 2. -/
theorem SpinLimit.mobius_base (h : SpinLimit M F) (hc : MobiusCovariant F)
    (hunit : F 2 ![true,false] ![0,1] = 1) : SpinBase F := by
  apply h.base
  apply h.pairScaling_of_two
  intro x y hxy
  rw [hc.two _ x y hxy, hunit, mul_one]

/-- Reality at a single separated triple suffices to determine the real coupling. -/
theorem MobiusCovariant.threeForm (hc : MobiusCovariant F) {x : Fin 3 → ℂ}
    (hx : Function.Injective x) (hr : ↑(F 3 (fun _ ↦ true) x).re = F 3 (fun _ ↦ true) x) :
    ThreeForm F ((F 3 (fun _ ↦ true) x).re / threeFactor x) := by
  intro y hy
  obtain ⟨m, hd, rfl⟩ := Mobius.transit_three hx hy
  rw [hc _ x hx m hd, m.threeFactor_apply hd, mul_left_comm,
    div_mul_cancel₀ _ (threeFactor_pos hx).ne', Complex.ofReal_mul, hr]

/-- The reduced value is independent of the representative, for any four charges. -/
theorem MobiusCovariant.four_eq (hc : MobiusCovariant F) (s : Fin 4 → Bool)
    {x y : Fin 4 → ℂ} (hx : Function.Injective x) (hy : Function.Injective y)
    (he : spinRatio x = spinRatio y) :
    F 4 s x / FourCharts.primary.factor x = F 4 s y / FourCharts.primary.factor y := by
  obtain ⟨m, hd, rfl⟩ := Mobius.transit_four hx hy he
  apply (div_eq_div_iff (FourCharts.primary.nonzero x hx)
    (FourCharts.primary.nonzero _ hy)).mpr
  rw [hc s x hx m hd, m.fourFactor_apply hd]
  ring

/-- Reduction on every realizable cross ratio, before restriction to the lens. -/
theorem MobiusCovariant.reduced (hc : MobiusCovariant F) :
    ∃ U : Fin 3 → ℂ → ℂ, ∀ i x, Function.Injective x →
      F 4 (fourWord i) x = FourCharts.primary.factor x * U i (spinRatio x) := by
  have h (i : Fin 3) (z : ℂ) : ∃ w : ℂ, ∀ x, Function.Injective x → spinRatio x = z →
      F 4 (fourWord i) x = FourCharts.primary.factor x * w := by
    by_cases hz : ∃ y, Function.Injective y ∧ spinRatio y = z
    · obtain ⟨y, hy, rfl⟩ := hz
      refine ⟨F 4 (fourWord i) y / FourCharts.primary.factor y, ?_⟩
      intro x hx he
      rw [← hc.four_eq _ hx hy he, mul_div_cancel₀ _ (FourCharts.primary.nonzero x hx)]
    exact ⟨0, fun x hx he ↦ (hz ⟨x, hx, he⟩).elim⟩
  choose U hu using h
  exact ⟨U, fun i x hx ↦ hu i _ x hx rfl⟩

theorem MobiusCovariant.fourForm (hc : MobiusCovariant F)
    (hcont : ∀ i, ContinuousOn (F 4 (fourWord i)) {x | Function.Injective x}) :
    ∃ U, FourForm FourCharts.primary F U := by
  obtain ⟨U, hu⟩ := hc.reduced
  exact ⟨U, hcont, fun i x hx _ ↦ hu i x hx⟩

/-- Möbius covariance reduces a separated spin limit to the primary forms. -/
theorem SpinLimit.mobius_forms (h : SpinLimit M F) (hc : MobiusCovariant F)
    (hcont : ∀ i, ContinuousOn (F 4 (fourWord i)) {x | Function.Injective x}) :
    ∃ (g : ℝ) (U : Fin 3 → ℂ → ℂ), ThreeForm F g ∧ FourForm FourCharts.primary F U := by
  let x := fun i : Fin 3 ↦ (i.val : ℂ)
  have hx : Function.Injective x := fun _ _ he ↦ Fin.ext (Nat.cast_injective (R := ℂ) he)
  obtain ⟨U, hu⟩ := hc.fourForm hcont
  exact ⟨_, U, hc.threeForm hx (h.real _ hx), hu⟩

end StatMech.ThreeState
