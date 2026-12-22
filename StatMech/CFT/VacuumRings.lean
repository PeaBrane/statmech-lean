module

public import StatMech.CFT.VacuumPair
public import StatMech.Potts.ArmNormalization
public import StatMech.Potts.RingRatios
import StatMech.Potts.PairDecoupling
import Mathlib.Tactic.FinCases

/-!
# The vacuum coefficient from uniform rings

Uniform open circuits in square shells give the unit vacuum coefficient of the
three-state spin limit. The number of shells between the close pair and the
spectators is fixed first. The box then grows to the whole plane, the mesh is
refined, and only then does the pair contract. No exponent or rate is needed.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState

namespace VacuumRings

/-- A neutral configuration of two opposite pairs realizes a perfect matching. -/
theorem matching_of_balanced (M : SpinMesh) {x y z w : ℂ} {A : Finset M.E}
    (h : M.balanced (withPair true false ![true,false]) (withPair x y ![z,w]) A) :
    (M.linked x y A ∧ M.linked z w A) ∨ (M.linked x z A ∧ M.linked y w A) ∨
      (M.linked x w A ∧ M.linked y z A) := by
  by_cases ha : M.linked x y A
  · have hb := (M.balanced_withPair true ![true,false] x y ![z,w] ha).mp h
    rw [M.pair ![true,false] ![z,w] (by decide)] at hb
    exact .inl ⟨ha, hb⟩
  obtain ⟨i, j, hij, h₁, h₂, _⟩ := M.remainder_reaches true ![true,false] x y ![z,w] ⟨h, ha⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact .inr (.inl ⟨h₁, h₂⟩)
  · exact .inr (.inr ⟨h₁, h₂⟩)
  exact (hij rfl).elim

open SquareBox SpinExhaustion Increasing Reveal

/-- Lattice distance from the origin in terms of the rescaled position. -/
theorem cell_norm (k : ℕ) (z : ℂ) :
    ‖squarePoint 0 (cell k z)‖ = (k + 1 : ℝ) * ‖squareSnap k z‖ := by
  have hk : 0 < (k + 1 : ℝ) := by positivity
  have h : squarePoint 0 (cell k z) = (k + 1 : ℝ) • squareSnap k z := by
    apply Complex.ext <;>
      simp only [squareSnap, cell, squarePoint, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, add_zero, zero_add, Nat.cast_zero, div_one,
        mul_div_cancel₀ _ hk.ne']
  rw [h, norm_smul, Real.norm_of_nonneg hk.le]

theorem site_disc {k r : ℕ} {z : ℂ} (h : cell k z ∈ box r) (u : ℝ) :
    site k r z ∈ disc u r ↔ (k + 1 : ℝ) * ‖squareSnap k z‖ < u := by
  change ‖squarePoint 0 (site k r z).val‖ < u ↔ _
  rw [site_val h, cell_norm]

variable {δ ρ : ℝ} {N : ℕ} {x y z w : ℂ}

open Classical in
/-- The finite estimate at fixed mesh in all large boxes. The lattice radius around
the pair is the least integer above the rescaled radius `ρ`. -/
theorem finite_upper (h : ∀ᶠ m in atTop, FreeRings δ N m) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (j : ℕ) (hρ : 0 < ρ) (hx : ‖x‖ < ρ) (hy : ‖y‖ < ρ)
    (hz : 4^(j+2) * ρ < ‖z‖) (hw : 4^(j+2) * ρ < ‖w‖) (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) :
    ∀ᶠ k in atTop, ∀ᶠ r in atTop,
      (1 - (1 - δ)^j)^2 * ((mesh a ha k r).moment 4 (withPair true false ![true,false])
          (withPair x y ![z,w])).re ≤
        ((mesh a ha k r).moment 2 ![true,false] ![x,y]).re *
          ((mesh a ha k r).moment 2 ![true,false] ![z,w]).re := by
  have hs (t : ℂ) := (squareSnap_tendsto t).norm
  have hK : Tendsto (fun k : ℕ ↦ ρ * (k + 1 : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hρ
  filter_upwards [(hs x).eventually (gt_mem_nhds hx), (hs y).eventually (gt_mem_nhds hy),
    (hs z).eventually (lt_mem_nhds hz), (hs w).eventually (lt_mem_nhds hw),
    hK.eventually_ge_atTop (N : ℝ), hK.eventually_ge_atTop 1] with k kx ky kz kw kN k1
  have hk : 0 < (k + 1 : ℝ) := by positivity
  let n := ⌈ρ * (k + 1 : ℝ)⌉₊
  have hn : ρ * (k + 1 : ℝ) ≤ n := Nat.le_ceil _
  have hn' : (n : ℝ) ≤ 2 * (ρ * (k + 1 : ℝ)) := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans k1)
    linarith
  have near {t : ℂ} (ht : ‖squareSnap k t‖ < ρ) : (k + 1 : ℝ) * ‖squareSnap k t‖ < n :=
    lt_of_lt_of_le (by rw [mul_comm ρ]; exact mul_lt_mul_of_pos_left ht hk) hn
  have far {t : ℂ} (ht : 4^(j+2) * ρ < ‖squareSnap k t‖) :
      ((4^(j+1) * n : ℕ) : ℝ) ≤ (k + 1 : ℝ) * ‖squareSnap k t‖ := by
    have hp : (0 : ℝ) < 4^(j+1) := by positivity
    have h₁ := mul_le_mul_of_nonneg_left hn' hp.le
    have h₂ := mul_lt_mul_of_pos_left ht hk
    have h₃ : 0 < (4 : ℝ)^(j+1) * (ρ * (k + 1 : ℝ)) := by positivity
    push_cast
    rw [pow_succ (4 : ℝ) (j + 1)] at h₂
    linarith
  filter_upwards [h, eventually_ge_atTop (4^(j+1) * n), eventually_mem (cell k x),
    eventually_mem (cell k y), eventually_mem (cell k z), eventually_mem (cell k w)]
    with r hr hm bx hby bz bw
  have hf := hr.matched_le (j := j) (n := n) (x := site k r x) (y := site k r y)
    (z := site k r z) (w := site k r w) hd hd1 (by exact_mod_cast kN.trans hn)
    (by exact_mod_cast zero_lt_one.trans_le (k1.trans hn)) hm
    ((site_disc bx _).mpr (near kx)) ((site_disc hby _).mpr (near ky))
    (fun h ↦ (far kz).not_gt ((site_disc bz _).mp h))
    (fun h ↦ (far kw).not_gt ((site_disc bw _).mp h))
  let M := mesh a ha k r
  have scale (i : ℕ) (P : Finset M.E → Prop) : M.event i P = a k ^ i * event (squareFK r) P := rfl
  have hb : event (squareFK r) (M.balanced (withPair true false ![true,false])
      (withPair x y ![z,w])) ≤
        event (squareFK r) (Matched (site k r x) (site k r y) (site k r z) (site k r w)) :=
    PairDecoupling.event_le fun _ ↦ matching_of_balanced M
  change _ * (M.moment _ _ _).re ≤ (M.moment _ _ _).re * (M.moment _ _ _).re
  rw [M.moment_eq, M.moment_eq, M.moment_eq, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_re, M.pair ![true,false] ![x,y] (by decide),
    M.pair ![true,false] ![z,w] (by decide), scale, scale, scale]
  have hc := (mul_le_mul_of_nonneg_left hb (sq_nonneg (1 - (1 - δ)^j))).trans hf
  have hp := mul_le_mul_of_nonneg_left hc (pow_nonneg (ha k).le 4)
  refine le_trans (le_of_eq (by ring)) (hp.trans (le_of_eq ?_))
  change _ * (event (squareFK r) (M.linked x y) * event (squareFK r) (M.linked z w)) =
    a k ^ 2 * event (squareFK r) (M.linked x y) * (a k ^ 2 * event (squareFK r) (M.linked z w))
  ring

/-- The two limits preserve the estimate, and the pair functions are explicit. -/
theorem upper (A : ArmInput) (h : ∀ᶠ m in atTop, FreeRings δ N m) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (j : ℕ) (hρ : 0 < ρ) (hx : ‖x‖ < ρ) (hy : ‖y‖ < ρ)
    (hz : 4^(j+2) * ρ < ‖z‖) (hw : 4^(j+2) * ρ < ‖w‖)
    (hi : Function.Injective (withPair x y ![z,w])) :
    (1 - (1 - δ)^j)^2 * (A.F 4 (withPair true false ![true,false]) (withPair x y ![z,w])).re ≤
      ‖x - y‖ ^ ((-4 : ℝ) / 15) * ‖z - w‖ ^ ((-4 : ℝ) / 15) := by
  obtain ⟨hxy, hzw⟩ := withPair_separated hi
  have hxy' : Function.Injective ![x,y] := Matrix.injective_pair_iff_ne.mpr hxy
  have L := A.paper_limit
  have re {f : ℕ → ℂ} {b : ℂ} (hf : Tendsto f atTop (𝓝 b)) :
      Tendsto (fun i ↦ (f i).re) atTop (𝓝 b.re) := (Complex.continuous_re.tendsto _).comp hf
  have hlim := le_of_tendsto_of_tendsto
    ((re (L.mesh (withPair true false ![true,false]) _ hi)).const_mul ((1 - (1 - δ)^j)^2))
    ((re (L.mesh ![true,false] _ hxy')).mul (re (L.mesh ![true,false] _ hzw))) ?_
  · rw [A.base.two _ _ hxy', A.base.two _ _ hzw] at hlim
    simpa using hlim
  filter_upwards [finite_upper h hd hd1 j hρ hx hy hz hw A.paperScale A.paperScale_pos,
    L.volume (withPair true false ![true,false]) _ hi, L.volume ![true,false] _ hxy',
    L.volume ![true,false] _ hzw] with k hk h₁ h₂ h₃
  exact le_of_tendsto_of_tendsto ((re h₁).const_mul _) ((re h₂).mul (re h₃)) hk

open ReferenceGauge NeutralPair

/-- Move the collision point 2 of the slice to the origin and list the close pair first. -/
theorem slice_value (A : ArmInput) {u : ℂ} (h₀ : u ≠ 0) (h₁ : u ≠ 1) (h₂ : u ≠ 2) :
    Function.Injective (withPair (-u) (u / (1 - u)) ![-2,-1]) ∧
      A.F 4 (fourWord 1) (fourSlice u) =
        A.F 4 (withPair true false ![true,false]) (withPair (-u) (u / (1 - u)) ![-2,-1]) := by
  let q : Config := ![-2, -1, -u, u / (1 - u)]
  let m : Mobius := ⟨1, 2, 0, 1, by simp⟩
  let e : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have hd : 1 - u ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hm : m.apply ∘ q = fourSlice u := by
    funext i
    fin_cases i <;> simp [m, q, Mobius.apply, Mobius.denom, fourSlice]
    · norm_num
    · ring
    field_simp
    ring
  have hq : Function.Injective q :=
    Function.Injective.of_comp (f := m.apply) (hm ▸ fourSlice_injective h₀ h₁ h₂)
  have hw : withPair true false ![true,false] = fourWord 1 ∘ e := by
    funext i; fin_cases i <;> rfl
  have he : withPair (-u) (u / (1 - u)) ![-2,-1] = q ∘ e := by
    funext i; fin_cases i <;> rfl
  have hc := A.covariant (fourWord 1) q hq m (fun i ↦ by simp [m, Mobius.denom])
  have hj (i : Fin 4) : m.jac (q i) = 1 := by simp [m, Mobius.jac, Mobius.denom]
  simp only [hj, Real.one_rpow, Finset.prod_const_one, Complex.ofReal_one, one_mul] at hc
  rw [he, hw]
  exact ⟨hq.comp e.injective, by rw [A.laws.permute (fourWord 1) hq e, ← hc, hm]⟩

/-- For a fixed number of shells the normalized slice is bounded by its cost near zero. -/
theorem slice_upper (A : ArmInput) (h : ∀ᶠ m in atTop, FreeRings δ N m) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (j : ℕ) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      (1 - (1 - δ)^j)^2 * (NeutralPair.normalized A.F (fourSlice u)).re ≤ 1 := by
  let ρ : ℝ := (2 * 4^(j+2))⁻¹
  have hρ : 0 < ρ := by positivity
  have hs : 4^(j+2) * ρ = 1 / 2 := by simp only [ρ]; field_simp
  have small : ∀ᶠ u in 𝓝 (0 : ℂ), u ≠ 1 ∧ u ≠ 2 ∧ ‖-u‖ < ρ ∧ ‖u / (1 - u)‖ < ρ := by
    have c₁ : ContinuousAt (fun u : ℂ ↦ ‖-u‖) 0 := by fun_prop
    have c₂ : ContinuousAt (fun u : ℂ ↦ ‖u / (1 - u)‖) 0 := by fun_prop (disch := norm_num)
    exact (eventually_ne_nhds zero_ne_one).and ((eventually_ne_nhds (by norm_num)).and
      ((c₁.eventually_lt_const (by simpa using hρ)).and
        (c₂.eventually_lt_const (by simpa using hρ))))
  filter_upwards [self_mem_nhdsWithin, small.filter_mono nhdsWithin_le_nhds]
    with u h₀ ⟨h₁, h₂, hx, hy⟩
  obtain ⟨hi, hF⟩ := slice_value A h₀ h₁ h₂
  have hu := upper A h hd hd1 j hρ hx hy (z := -2) (w := -1) (by rw [hs]; norm_num)
    (by rw [hs]; norm_num) hi
  have hdist : ‖fourSlice u 2 - fourSlice u 3‖ = ‖-u - u / (1 - u)‖ := by
    have hn : 1 - u ≠ 0 := sub_ne_zero.mpr h₁.symm
    change ‖(2 - u) - (2 - u) / (1 - u)‖ = _
    congr 1
    field_simp
    ring
  have hp : 0 < ‖-u - u / (1 - u)‖ := norm_sub_pos_iff.mpr (withPair_separated hi).1
  have hone : ‖(-2 : ℂ) - -1‖ = 1 := by norm_num
  rw [hone, Real.one_rpow, mul_one, ← hF] at hu
  rw [NeutralPair.normalized, hdist, Complex.re_ofReal_mul]
  have hc := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hp.le ((4 : ℝ) / 15))
  rw [← Real.rpow_add hp, show (4 : ℝ) / 15 + -4 / 15 = 0 by norm_num, Real.rpow_zero] at hc
  linarith

/-- Positive association gives the lower bound, so the normalized slice tends to one. -/
theorem slice_limit (A : ArmInput) (h : UniformRings) :
    Tendsto (fun u ↦ NeutralPair.normalized A.F (fourSlice u)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  obtain ⟨N, δ, hδ, hr⟩ := h
  let d := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hr' : ∀ᶠ m in atTop, FreeRings d N m :=
    hr.mono fun _ hf n hn hm ↦ (min_le_left _ _).trans (hf n hn hm)
  obtain ⟨M, hM⟩ := A.finite
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hj : Tendsto (fun j : ℕ ↦ (1 - (1 - d)^j)^2 * (1 + ε)) atTop (𝓝 (1 + ε)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hd1) (sub_lt_self 1 hd)
    simpa using ((hp.const_sub 1).pow 2).mul_const (1 + ε)
  obtain ⟨j, hj⟩ := (hj.eventually (lt_mem_nhds (lt_add_of_pos_right 1 hε))).exists
  have ne (t : ℂ) (ht : (0 : ℂ) ≠ t) : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ t :=
    (eventually_ne_nhds ht).filter_mono nhdsWithin_le_nhds
  filter_upwards [slice_upper A hr' hd hd1 j, self_mem_nhdsWithin, ne 1 zero_ne_one,
    ne 2 (by norm_num)] with u hu h₀ h₁ h₂
  have hx := fourSlice_injective h₀ h₁ h₂
  have hc : centered A.F (fourSlice u) = NeutralPair.normalized A.F (fourSlice u) - 1 := by
    have h₂ := A.base.two ![true,false] ![fourSlice u 0, fourSlice u 1]
      (Matrix.injective_pair_iff_ne.mpr (hx.ne (by decide)))
    rw [centered, h₂]
    simp [fourSlice]
  have hn := hM.centered_alternating (hM.pairScaling A.base) hx
  rw [hc, Complex.sub_re, Complex.one_re] at hn
  rw [dist_eq_norm, hn]
  linarith [lt_of_mul_lt_mul_left (hu.trans_lt hj) (sq_nonneg _)]

end VacuumRings

open VacuumRings ReferenceGauge NeutralPair in
/-- Uniform rings determine the vacuum coefficient of the spin limit. -/
theorem SquareBox.ArmInput.unitVacuum_of_rings (A : ArmInput) (h : UniformRings) :
    ReferenceGauge.UnitVacuum A.F := by
  have hr : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 15) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 0).pow 15).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
  have ne (t : ℂ) (ht : (0 : ℂ) ≠ t) : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ t :=
    (eventually_ne_nhds ht).filter_mono nhdsWithin_le_nhds
  refine ((slice_limit A h).comp hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hr.eventually (ne 1 zero_ne_one),
    hr.eventually (ne 2 (by norm_num))] with t ht h₁ h₂
  have hp : 0 < t := ht
  rw [Function.comp_apply, normalized_fourSlice h₁ h₂]
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    ← Real.rpow_natCast_mul hp.le]
  rw [show ((15 : ℕ) : ℝ) * (4 / 15) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Complex.ofReal_pow]

end StatMech.ThreeState
