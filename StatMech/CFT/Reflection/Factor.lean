module

public import StatMech.CFT.Reflection.Turn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Centering an affine image disk

In §3 of the three-state paper, a strict disk map factors through a concentric
dilation. For an affine map, the hyperbolic center lies on the ray through
its Euclidean center. A scalar intermediate value argument finds it.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace StatMech.ThreeState.OS

private theorem center_scale {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x + y < 1) :
    ∃ t : ℝ, 1 ≤ t ∧ t * x < 1 ∧ (t - 1) * (1 - t * x ^ 2) = t * y ^ 2 := by
  let u := 1 / (1 - y)
  have h : 0 < 1 - y := by linarith
  have hu : 0 < u := one_div_pos.mpr h
  have he : u * (1 - y) = 1 := one_div_mul_cancel h.ne'
  have hx' : u * x < 1 := (mul_lt_mul_of_pos_left (by linarith : x < 1 - y) hu).trans_eq he
  have h1 : 1 ≤ u := by linarith [mul_pos hu hy]
  let f (t : ℝ) := (t - 1) * (1 - t * x ^ 2) - t * y ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have hleft : f 1 ≤ 0 := by simp [f, sq_nonneg]
  have hright : 0 ≤ f u := by
    have hx2 : u * x ^ 2 ≤ x := by nlinarith [mul_le_mul_of_nonneg_right hx'.le hx]
    unfold f
    rw [show u - 1 = u * y by linarith, sq y, ← mul_assoc u y y]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by linarith) (mul_pos hu hy).le)
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc h1 hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f u) from ⟨hleft, hright⟩)
  exact ⟨t, ht.1, (mul_le_mul_of_nonneg_right ht.2 hx).trans_lt hx', sub_eq_zero.mp ht'⟩

private theorem factor_eq {a b c p s δ z : ℂ}
    (ha : ‖a‖ < 1) (hs : ‖s‖ < 1) (hc : ‖c‖ < 1)
    (hd : 1 - conj a * p = δ) (hb : b = δ * s) (hp : p - a = b * c)
    (he : conj c = -conj a * s) (hz : ‖z‖ < 1) :
    p + b * z = turn a (s * turn c z) := by
  have hz' : ‖s * turn c z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (turn_mem hc hz).le).trans_lt hs
  have hden : 1 - conj a * (p + b * z) = δ * (1 + conj c * z) := by
    rw [he, hb, ← hd]
    ring
  have hnum : p + b * z - a = δ * s * (c + z) := by
    rw [← hb, mul_add, ← hp]
    ring
  rw [turn, eq_div_iff (turn_den ha hz')]
  have hprod : p + b * z - a = (1 - conj a * (p + b * z)) * (s * turn c z) := by
    rw [hden, hnum, turn, mul_mul_mul_comm δ _ s _, mul_div_cancel₀ _ (turn_den hc hz)]
  linear_combination hprod

private theorem factor_adjoint {a b c p s z : ℂ}
    (ha : ‖a‖ < 1) (hs : ‖s‖ < 1) (hc : ‖c‖ < 1) (hp : ‖p‖ < 1)
    (hb : b = (1 - conj a * p) * s) (he : p - a = b * c) (hcs : c = -a * conj s)
    (hz : ‖z‖ < 1) :
    conj b * z / (1 - conj p * z) = turn (-c) (conj s * turn (-a) z) := by
  have ha' : ‖-a‖ < 1 := by simpa
  have hc' : ‖-c‖ < 1 := by simpa
  have hz' : ‖conj s * turn (-a) z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (turn_mem ha' hz).le).trans_lt hs
  have hn : 1 - conj p * z ≠ 0 := by
    simpa [sub_eq_add_neg] using turn_den (show ‖-p‖ < 1 by simpa) hz
  have hprod : conj b * z + (1 - conj p * z) * c =
      (1 + conj (-a) * z) * (conj s * turn (-a) z) := by
    rw [turn, mul_left_comm (1 + _) (conj s), mul_div_cancel₀ _ (turn_den ha' hz),
      hb, hcs, map_mul, map_sub, map_one, map_mul, show conj (conj a) = a by simp]
    ring
  have he' := congrArg (starRingEnd ℂ) he
  rw [map_sub, map_mul] at he'
  rw [map_neg] at hprod
  rw [turn, div_eq_div_iff hn (turn_den hc' hz'), map_neg]
  linear_combination hprod + z * (conj s * turn (-a) z) * he'

/-- Factor a strict affine disk map and its reflected adjoint using the same two
automorphisms and a nonzero complex dilation. -/
theorem affine_factor (p b : ℂ) (hb : b ≠ 0) (hpb : ‖p‖ + ‖b‖ < 1) :
    ∃ a s c : ℂ, ‖a‖ < 1 ∧ s ≠ 0 ∧ ‖s‖ < 1 ∧ ‖c‖ < 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → p + b * z = turn a (s * turn c z)) ∧
      (∀ z : ℂ, ‖z‖ < 1 →
        conj b * z / (1 - conj p * z) = turn (-c) (conj s * turn (-a) z)) := by
  obtain ⟨t, ht, htp, he⟩ := center_scale (norm_nonneg p) (norm_pos_iff.mpr hb) hpb
  let a := (t : ℂ) * p
  let δ := 1 - t * ‖p‖ ^ 2
  let s := b / (δ : ℂ)
  let c := -a * conj s
  have ha : ‖a‖ < 1 := by
    unfold a
    rw [norm_mul, Complex.norm_of_nonneg (zero_le_one.trans ht)]
    exact htp
  have hδ : ‖b‖ < δ := by
    unfold δ
    nlinarith [mul_le_mul_of_nonneg_right htp.le (norm_nonneg p)]
  have hδ' := (norm_nonneg b).trans_lt hδ
  have hne := Complex.ofReal_ne_zero.mpr hδ'.ne'
  have hs : ‖s‖ < 1 := by
    unfold s
    rw [norm_div, Complex.norm_of_nonneg hδ'.le, div_lt_one hδ']
    exact hδ
  have hc : ‖c‖ < 1 := by
    unfold c
    rw [norm_mul, norm_neg, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hs.le).trans_lt ha
  have hbs : b = (δ : ℂ) * s := (mul_div_cancel₀ b hne).symm
  have hd : 1 - conj a * p = (δ : ℂ) := by
    simp only [a, δ, map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul',
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
  have hp : p - a = b * c := by
    have he' : ((t : ℂ) - 1) * δ = t * (b * conj b) := by
      rw [Complex.mul_conj']
      exact_mod_cast he
    have hbc := congrArg (starRingEnd ℂ) hbs
    rw [map_mul, Complex.conj_ofReal] at hbc
    apply mul_right_cancel₀ hne
    calc
      (p - a) * δ = -(((t : ℂ) - 1) * δ) * p := by unfold a; ring
      _ = b * c * δ := by rw [he', hbc]; unfold c a; ring
  exact ⟨a, s, c, ha, div_ne_zero hb hne, hs, hc,
    fun _ ↦ factor_eq ha hs hc hd hbs hp (by simp [c]),
    fun _ ↦ factor_adjoint ha hs hc (by linarith [norm_nonneg b]) (by rw [hd, hbs]) hp rfl⟩

end StatMech.ThreeState.OS
