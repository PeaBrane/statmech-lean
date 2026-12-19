module

public import StatMech.CFT.SpinReconstruction
public import StatMech.CFT.FourSymmetry
import Mathlib.Tactic.FinCases

/-!
# Matching spin normalizations with a complex reference theory

This is the normalization lemma in §12 of the revised three-state Potts paper
(`identification.tex`, `match:triple`), used before the primary couplings of §13.

Only the lattice spins have prescribed charge reversal. For arbitrary reference
triple constants the scaled four-point difference cancels the spin channel
at both equal pairs. The generic-line bound and one opposite-pair vacuum limit
then determine their product. A reciprocal change of basis matches both triples.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace StatMech.ThreeState
open FourSpin

/-- Rescale the two spin tops by reciprocal factors, preserving the cross pairing. -/
def rephase (G : Correlations) (u : ℂ) : Correlations :=
  fun n s x ↦ (∏ i, if s i then u else u⁻¹) * G n s x

namespace ReferenceGauge

abbrev Config := Fin 4 → ℂ
abbrev Pair := Fin 4 × Fin 4

def difference (F G : Correlations) (g : ℝ) (b : Bool → ℂ) (x : Config) : ℂ :=
  (g : ℂ) ^ 2 * G 4 (fourWord 0) x - b true * b false * F 4 (fourWord 0) x

/-- The last two spins of the alternating word annihilate on the positive ray. -/
def UnitVacuum (F : Correlations) : Prop :=
  Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 4 * fourReduced F 1 ((t : ℂ) ^ 15)) (𝓝[>] 0) (𝓝 1)

/-- The two Ward series have the same linear operators. Their couplings and
the lower correlations on which they act are allowed to differ. -/
def Projection (F G : Correlations) (g : ℝ) (b : Bool → ℂ) (p : Pair) (y : Config)
    {d : ℕ} (L : Config → Column d) : Prop :=
  ∃ (W : WardData p) (B : Fin d → Config → ℂ),
    (∀ i, AnalyticAt ℂ (fun z ↦ L z i) y) ∧
    (∀ i, AnalyticAt ℂ (B i) (star y)) ∧ IndependentAt B (star y) ∧
    ∀ᶠ z in 𝓝 y, HasSum (fun k ↦
      level W ((g : ℂ) ^ 2 * b (fourWord 0 p.1)) G (fourWord 0) z k -
      level W (b true * b false * g) F (fourWord 0) z k) (∑ i, L z i * B i (star z))

/-- The uncontracted spin term has order −1 on the cover. The residual has
order 8 at equal charges and order −2 at opposite charges. -/
def Collision (F G : Correlations) (g : ℝ) (b : Bool → ℂ) (u : Config → ℝ)
    (p : Pair) (y : Config) : Prop :=
  ∃ (d : ℕ) (L : Config → Column d) (R : Config × ℂ → Column d),
    (if fourWord 0 p.1 = fourWord 0 p.2 then Projection F G g b p y L else L = 0) ∧
    ContinuousAt R (y, 0) ∧ ∀ᶠ w in 𝓝 (y, (0 : ℂ)), Function.Injective w.1 →
      w.2 ^ 15 = w.1 p.1 - w.1 p.2 →
      u w.1 = ‖w.2 ^ (-1 : ℤ) • L (lifted p w) + w.2 ^ (-order (fourWord 0) p) • R w‖

end ReferenceGauge

open ReferenceGauge

/-- Comparison data before any choice of relative normalization. Neither reference
triple is assumed real or nonzero, and no reference reversal law is imposed. -/
structure ReferenceGauge (F G : Correlations) (g : ℝ) (b : Bool → ℂ) : Prop where
  base : SpinBase G
  selection : ∀ {n} (s : Fin n → Bool) {x}, Function.Injective x →
    ∑ i, clock (s i) ≠ 0 → G n s x = 0
  permute : ∀ (s : Fin 4 → Bool) {x}, Function.Injective x →
    ∀ e : Equiv.Perm (Fin 4), G 4 (s ∘ e) (x ∘ e) = G 4 s x
  three : ∀ a x, Function.Injective x → G 3 (fun _ ↦ a) x = b a * threeFactor x
  vacuum : UnitVacuum G
  charts : ∃ A : ChiralAtlas (difference F G g b), A.Dilation (-4 / 15) ∧
    ∀ p ∈ pairs 4, ∀ y, y p.1 = y p.2 → (∀ q ∈ pairs 4, y q.1 = y q.2 → q = p) →
      Collision F G g b A.length p y

namespace ReferenceGauge

variable {F G : Correlations} {g : ℝ} {b : Bool → ℂ} {p : Pair} {y : Config}

private theorem level_scale (W : WardData p) (a c : ℂ) (H : Correlations) (z : Config)
    (k : ℕ × ℕ) : level W (a * c) H (fourWord 0) z k =
      a * level W c H (fourWord 0) z k := by
  simp only [level, mul_smul, map_smul, smul_eq_mul, mul_assoc]

/-- In a shared right frame, separate Ward expansions give the weighted projection.
The two leading columns need not be proportional in the input. -/
theorem Projection.of_series {d : ℕ} {L R : Config → Column d}
    (W : WardData p) (B : Fin d → Config → ℂ)
    (hL : ∀ i, AnalyticAt ℂ (fun z ↦ L z i) y) (hR : ∀ i, AnalyticAt ℂ (fun z ↦ R z i) y)
    (hB : ∀ i, AnalyticAt ℂ (B i) (star y)) (hi : IndependentAt B (star y))
    (hF : ∀ᶠ z in 𝓝 y, HasSum (level W g F (fourWord 0) z) (∑ i, L z i * B i (star z)))
    (hG : ∀ᶠ z in 𝓝 y, HasSum (level W (b (fourWord 0 p.1)) G (fourWord 0) z)
      (∑ i, R z i * B i (star z))) :
    Projection F G g b p y (fun z ↦ (g : ℂ) ^ 2 • R z - (b true * b false) • L z) := by
  refine ⟨W, B, ?_, hB, hi, ?_⟩
  · intro i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    exact (analyticAt_const.fun_mul (hR i)).fun_sub (analyticAt_const.fun_mul (hL i))
  filter_upwards [hF, hG] with z hf hg
  simpa only [level_scale, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_mul,
    sum_sub_distrib, mul_sum, mul_assoc] using
    (hg.mul_left ((g : ℂ) ^ 2)).sub (hf.mul_left (b true * b false))

private theorem triple (hf : SpinLaws F) (ht : ThreeForm F g) (a : Bool)
    (x : Fin 3 → ℂ) (hx : Function.Injective x) :
    F 3 (fun _ ↦ a) x = (g : ℂ) * threeFactor x := by
  rw [← Complex.ofReal_mul, ← ht _ hx]
  cases a
  · exact hf.reverse (fun _ : Fin 3 ↦ true) hx
  · rfl

private theorem fused_word (hp : p ∈ pairs 4) (he : fourWord 0 p.1 = fourWord 0 p.2) :
    fused (fourWord 0) p = fun _ ↦ !(fourWord 0 p.1) := by
  have h : ∀ i j : Fin 4, i < j → fourWord 0 i = fourWord 0 j →
      ∀ k : Fin 3, fused (fourWord 0) (i, j) k = !(fourWord 0 i) := by decide
  exact funext (h _ _ (mem_filter.mp hp).2 he)

private theorem weighted_lower (h : ReferenceGauge F G g b) (hf : SpinLaws F)
    (ht : ThreeForm F g) (hp : p ∈ pairs 4) (he : fourWord 0 p.1 = fourWord 0 p.2) :
    ((g : ℂ) ^ 2 * b (fourWord 0 p.1)) • lower G (fourWord 0) p =
      (b true * b false * (g : ℂ)) • lower F (fourWord 0) p := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, lower, fused_word hp he, h.three _ _ x.property,
    triple hf ht _ _ x.property]
  cases fourWord 0 p.1 <;> simp only [Bool.not_true, Bool.not_false] <;> ring

private theorem cancel (h : ReferenceGauge F G g b) (hf : SpinLaws F)
    (ht : ThreeForm F g) (hp : p ∈ pairs 4) (he : fourWord 0 p.1 = fourWord 0 p.2)
    {d : ℕ} {L : Config → Column d} (hl : Projection F G g b p y L) :
    ∀ᶠ z in 𝓝 y, L z = 0 := by
  obtain ⟨W, B, hL, hB, hi, hs⟩ := hl
  have hz : ∀ᶠ z in 𝓝 y, ∑ i, L z i * B i (star z) = 0 := by
    filter_upwards [hs] with z hsum
    simp only [level, h.weighted_lower hf ht hp he, sub_self] at hsum
    exact hsum.unique hasSum_zero
  filter_upwards [extract_real (L := fun z i ↦ L z i) hL hB hi hz] with z hzero
  exact PiLp.ext fun i ↦ hzero i

/-- The degree argument is valid even if one or both reference triples vanish. -/
theorem difference_zero (h : ReferenceGauge F G g b) (hf : SpinLaws F) (ht : ThreeForm F g)
    (x : Config) (hx : Function.Injective x) : difference F G g b x = 0 := by
  obtain ⟨A, hd, hc⟩ := h.charts
  have hr : RamifiedPairs (fourWord 0) A.length := by
    intro p hp y hy hu
    obtain ⟨d, L, R, hl, hR, hw⟩ := hc p hp y hy hu
    have hz : ∀ᶠ z in 𝓝 y, L z = 0 := by
      split at hl
      · exact h.cancel hf ht hp ‹_› hl
      · exact Eventually.of_forall fun z ↦ by simp [hl]
    refine ⟨d, 0, R, analyticAt_const, Eventually.of_forall fun _ _ ↦ rfl, hR, ?_⟩
    filter_upwards [hw, (lifted_tendsto hy).eventually hz] with w he hzero
    intro hinj hpow
    rw [he hinj hpow, hzero]
    rfl
  obtain ⟨v, hv, ha⟩ := generic_line x hx
  exact vanish_on_line (by decide) hx hv ha (A.branches x hv)
    (A.bounds (by simpa using hd.homogeneous) hr.pairBounds hv ha)

private theorem positive_ray :
    Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht using Complex.ofReal_ne_zero.mpr (ne_of_gt ht)

private theorem ray_limit :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 15) (𝓝[>] 0) (𝓝 0) := by
  simpa using (positive_ray.mono_right nhdsWithin_le_nhds).pow 15

private theorem vacuum_slice :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Function.Injective (fourSlice ((t : ℂ) ^ 15)) ∧
      spinRatio (fourSlice ((t : ℂ) ^ 15)) = (t : ℂ) ^ 15 := by
  filter_upwards [self_mem_nhdsWithin, ray_limit.eventually_ne zero_ne_one,
    ray_limit.eventually_ne (by norm_num : (0 : ℂ) ≠ 2)] with t ht h₁ h₂
  have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  exact ⟨fourSlice_injective (pow_ne_zero _ hn) h₁ h₂, spinRatio_fourSlice h₁ h₂⟩

/-- Only the positive ray is needed, so the lattice lens expansion suffices. -/
theorem lattice_vacuum (forms : SpinForms F g) : UnitVacuum F := by
  have hv := forms.data.vacuum 1
  rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 0)] at hv
  refine (hv.comp positive_ray).congr' ?_
  filter_upwards [vacuum_slice, self_mem_nhdsWithin, ray_limit.eventually forms.N.overlap,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with t ⟨hx,hr⟩ ht ho hu
  have hl := real_in_lens (show 0 < t from ht) hu
  rw [fourReduced, forms.four.value _ _ hx (hr.symm ▸ hl), hr,
    mul_div_cancel_left₀ _ (FourCharts.primary.nonzero _ hx), forms.data.expand _ _ hl,
    ho hl, root15_real (show 0 < t from ht)]
  simp only [Function.comp_apply, star_pow, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Comparing the vacuum coefficients recovers a product without taking a square root. -/
theorem product_eq (h : ReferenceGauge F G g b) (hf : SpinLaws F)
    (ht : ThreeForm F g) (hF : UnitVacuum F) :
    b true * b false = (g : ℂ) ^ 2 := by
  have hG := h.vacuum
  unfold UnitVacuum at hF hG
  have h₁ := hF.const_mul (b true * b false)
  have h₂ := hG.const_mul ((g : ℂ) ^ 2)
  rw [mul_one] at h₁ h₂
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
  filter_upwards [vacuum_slice] with t hx
  let e := Equiv.swap (1 : Fin 4) 2
  have he : fourWord 1 ∘ e = fourWord 0 := by funext i; fin_cases i <;> rfl
  have hz := sub_eq_zero.mp (h.difference_zero hf ht _ (hx.1.comp e.injective))
  rw [← he, hf.permute _ hx.1, h.permute _ hx.1] at hz
  rw [fourReduced, fourReduced, mul_left_comm, mul_left_comm ((g : ℂ) ^ 2),
    ← mul_div_assoc (b true * b false), ← mul_div_assoc ((g : ℂ) ^ 2), hz]

/-- Any cube root fixing the positive triple also fixes its negative counterpart. -/
theorem inverse_triple (hp : b true * b false = (g : ℂ) ^ 2) (hg : 0 < g)
    {u : ℂ} (hu : u ^ 3 * b true = (g : ℂ)) : (u⁻¹) ^ 3 * b false = (g : ℂ) := by
  have hg' := Complex.ofReal_ne_zero.mpr hg.ne'
  have h₀ : u ^ 3 ≠ 0 := left_ne_zero_of_mul (hu.symm ▸ hg' : u ^ 3 * b true ≠ 0)
  have hb : b true ≠ 0 := left_ne_zero_of_mul (hp.symm ▸ pow_ne_zero 2 hg')
  apply mul_left_cancel₀ hb
  rw [← mul_assoc, mul_comm (b true), mul_assoc, hp, pow_two, ← mul_assoc, inv_pow,
    ← hu, inv_mul_cancel_left₀ h₀]

/-- A definite choice among the three color rotations. -/
def scale (g : ℝ) (b : Bool → ℂ) : ℂ := ((g : ℂ) / b true) ^ (((3 : ℕ) : ℂ)⁻¹)

/-- No reality or sign convention for the two reference fields is needed. -/
theorem scale_spec (hp : b true * b false = (g : ℂ) ^ 2) (hg : 0 < g) :
    scale g b ≠ 0 ∧ scale g b ^ 3 * b true = (g : ℂ) ∧
      (scale g b)⁻¹ ^ 3 * b false = (g : ℂ) := by
  have hg' := Complex.ofReal_ne_zero.mpr hg.ne'
  have hb : b true ≠ 0 := left_ne_zero_of_mul (hp.symm ▸ pow_ne_zero 2 hg')
  have hu : scale g b ^ 3 * b true = (g : ℂ) := by
    rw [show scale g b ^ 3 = (g : ℂ) / b true from Complex.cpow_nat_inv_pow _ (by decide),
      div_mul_cancel₀ _ hb]
  refine ⟨?_, hu, inverse_triple hp hg hu⟩
  intro hz
  exact hg' (by rw [← hu, hz]; simp)

/-- The ambiguity in the choice of reciprocal bases is a color rotation. -/
theorem scale_ratio {u v : ℂ} (hg : 0 < g) (hu : u ^ 3 * b true = (g : ℂ))
    (hv : v ^ 3 * b true = (g : ℂ)) : (u / v) ^ 3 = 1 := by
  have hg' := Complex.ofReal_ne_zero.mpr hg.ne'
  have hn : v ^ 3 * b true ≠ 0 := by rwa [hv]
  rw [div_pow, mul_right_cancel₀ (right_ne_zero_of_mul hn) (hu.trans hv.symm),
    div_self (left_ne_zero_of_mul hn)]

private theorem rotation_product {n : ℕ} (s : Fin n → Bool) (hz : ∑ i, clock (s i) = 0)
    {r : ℂ} (hr : r ^ 3 = 1) : (∏ i, if s i then r else r⁻¹) = 1 := by
  have hn : r ≠ 0 := by rintro rfl; norm_num at hr
  let w : Fin n → ℤ := fun i ↦ if s i then 1 else -1
  have he (A : Finset (Fin n)) : (∏ i ∈ A, if s i then r else r⁻¹) = r ^ (∑ i ∈ A, w i) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ hn]
      cases hs : s i <;> simp [w, hs]
  have hc : ((∑ i, w i : ℤ) : ZMod 3) = 0 := by
    simpa [w, clock, Int.cast_ite] using hz
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  rw [he, hm, zpow_mul, zpow_natCast, hr, one_zpow]

/-- Charge selection makes the residual color rotation invisible at every order. -/
theorem scale_independent (h : ReferenceGauge F G g b) (hg : 0 < g) {u v : ℂ}
    (hu : u ^ 3 * b true = (g : ℂ)) (hv : v ^ 3 * b true = (g : ℂ)) :
    ∀ n, Agree (rephase G u) (rephase G v) n := by
  have hn : v ≠ 0 := by
    intro he
    exact Complex.ofReal_ne_zero.mpr hg.ne' (by rw [← hv, he]; simp)
  intro n s x hx
  by_cases hz : ∑ i, clock (s i) = 0
  · have he (i : Fin n) : (if s i then u else u⁻¹) =
        (if s i then u / v else (u / v)⁻¹) * (if s i then v else v⁻¹) := by
      cases s i
      · exact (by rw [← mul_inv, div_mul_cancel₀ _ hn] : u⁻¹ = (u / v)⁻¹ * v⁻¹)
      · exact (div_mul_cancel₀ _ hn).symm
    simp only [rephase, he, prod_mul_distrib, rotation_product s hz (scale_ratio hg hu hv), one_mul]
  · simp only [rephase, h.selection s hx hz, mul_zero]

private theorem rephase_base (hb : SpinBase G) {u : ℂ} (hu : u ≠ 0) :
    SpinBase (rephase G u) where
  vacuum s x := by simp [rephase, hb.vacuum]
  one s x hx := by simp [rephase, hb.one s x hx]
  two s x hx := by
    rw [rephase, Fin.prod_univ_two, hb.two s x hx]
    cases s 0 <;> cases s 1 <;> simp [hu]

private theorem neutral_four (s : Fin 4 → Bool) (hz : ∑ i, clock (s i) = 0) :
    ∃ e : Equiv.Perm (Fin 4), s ∘ e = fourWord 0 := by
  have hc : ∀ a b c d : Bool, clock a + clock b + clock c + clock d = 0 →
      (a = true ∧ b = true ∧ c = false ∧ d = false) ∨
      (a = true ∧ b = false ∧ c = true ∧ d = false) ∨
      (a = true ∧ b = false ∧ c = false ∧ d = true) ∨
      (a = false ∧ b = true ∧ c = true ∧ d = false) ∨
      (a = false ∧ b = true ∧ c = false ∧ d = true) ∨
      (a = false ∧ b = false ∧ c = true ∧ d = true) := by decide
  rw [Fin.sum_univ_four] at hz
  rcases hc _ _ _ _ hz with ⟨ha,hb,hc',hd⟩ | ⟨ha,hb,hc',hd⟩ | ⟨ha,hb,hc',hd⟩ |
    ⟨ha,hb,hc',hd⟩ | ⟨ha,hb,hc',hd⟩ | ⟨ha,hb,hc',hd⟩
  · refine ⟨Equiv.refl _, ?_⟩
    funext i
    fin_cases i <;> assumption
  · refine ⟨Equiv.swap 1 2, ?_⟩
    funext i
    fin_cases i <;> assumption
  · refine ⟨Equiv.swap 1 3, ?_⟩
    funext i
    fin_cases i <;> assumption
  · refine ⟨Equiv.swap 0 2, ?_⟩
    funext i
    fin_cases i <;> assumption
  · refine ⟨Equiv.swap 0 3, ?_⟩
    funext i
    fin_cases i <;> assumption
  · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), ?_⟩
    funext i
    fin_cases i <;> assumption

private theorem neutral_three (s : Fin 3 → Bool) (hz : ∑ i, clock (s i) = 0) :
    ∃ a, s = fun _ ↦ a := by
  have hc : ∀ a b c : Bool, clock a + clock b + clock c = 0 → b = a ∧ c = a := by decide
  rw [Fin.sum_univ_three] at hz
  obtain ⟨hb,hc'⟩ := hc _ _ _ hz
  refine ⟨s 0, ?_⟩
  funext i
  fin_cases i
  · rfl
  · exact hb
  · exact hc'

theorem agree_low (h : ReferenceGauge F G g b) (hf : SpinLaws F) (hb : SpinBase F)
    (ht : ThreeForm F g) (hg : 0 < g) {u : ℂ} (hu : u ≠ 0)
    (huPlus : u ^ 3 * b true = (g : ℂ)) (huMinus : (u⁻¹) ^ 3 * b false = (g : ℂ)) :
    ∀ k ≤ 4, Agree F (rephase G u) k := by
  intro k hk
  by_cases hk₂ : k ≤ 2
  · exact hb.agree (rephase_base h.base hu) k hk₂
  intro s x hx
  by_cases hz : ∑ i, clock (s i) = 0
  · have h34 : k = 3 ∨ k = 4 := by omega
    rcases h34 with rfl | rfl
    · obtain ⟨a, rfl⟩ := neutral_three s hz
      rw [triple hf ht a x hx, rephase, h.three a _ hx, Fin.prod_univ_three,
        ← pow_two, ← pow_succ, ← mul_assoc]
      cases a <;> simp [huPlus, huMinus, -inv_pow]
    obtain ⟨e, he⟩ := neutral_four s hz
    have hperm : rephase G u 4 (s ∘ e) (x ∘ e) = rephase G u 4 s x := by
      unfold rephase
      rw [h.permute s hx e]
      exact congrArg (· * G 4 s x) (Equiv.prod_comp e (fun i ↦ if s i then u else u⁻¹))
    rw [← hf.permute s hx e, ← hperm, he, rephase, Fin.prod_univ_four]
    have heq := sub_eq_zero.mp (h.difference_zero hf ht _ (hx.comp e.injective))
    have hp : b true * b false = (g : ℂ) ^ 2 := by
      calc
        _ = (u ^ 3 * b true) * ((u⁻¹) ^ 3 * b false) := by
          rw [mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ hu, one_pow, one_mul]
        _ = _ := by rw [huPlus, huMinus, pow_two]
    rw [hp] at heq
    have hn := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hg.ne')
    rw [mul_left_cancel₀ hn heq]
    change _ = u * u * u⁻¹ * u⁻¹ * _
    rw [mul_assoc u u, mul_inv_cancel₀ hu, mul_one, mul_inv_cancel₀ hu, one_mul]
  · rw [hf.selection s hx hz, rephase, h.selection s hx hz, mul_zero]

/-- Matching through four spins with no preassigned reference triple normalization. -/
theorem normalize (h : ReferenceGauge F G g b) (hf : SpinLaws F) (hb : SpinBase F)
    (ht : ThreeForm F g) (hv : UnitVacuum F) (hg : 0 < g) :
    b true * b false = (g : ℂ) ^ 2 ∧ ∃ u : ℂ, u ≠ 0 ∧
      u ^ 3 * b true = (g : ℂ) ∧ (u⁻¹) ^ 3 * b false = (g : ℂ) ∧
      ∀ k ≤ 4, Agree F (rephase G u) k := by
  have hp := h.product_eq hf ht hv
  obtain ⟨hu, hPlus, hMinus⟩ := scale_spec hp hg
  exact ⟨hp, scale g b, hu, hPlus, hMinus, h.agree_low hf hb ht hg hu hPlus hMinus⟩

/-- Above order four we use charts for both signs of the first spin, since
charge reversal in the newly chosen reference basis has yet to be proved. -/
def NeutralFusion (F G : Correlations) (g : ℝ) : Prop :=
  ∀ n : ℕ, 4 < n + 1 → ∀ s : Fin (n + 1) → Bool, ∑ i, clock (s i) = 0 →
    ∃ A : ChiralAtlas (fun z ↦ F (n + 1) s z - G (n + 1) s z),
      A.Dilation (-((n + 1 : ℕ) : ℝ) / 15) ∧
      ∀ p ∈ pairs (n + 1), ∀ y, y p.1 = y p.2 →
        (∀ q ∈ pairs (n + 1), y q.1 = y q.2 → q = p) →
        PairExpansion F G (g : ℂ) s A.length p y

/-- Full scalar comparison with complex reference triples. The analytic charts
are needed only for the weighted four-spin difference and the higher neutral words. -/
theorem reconstruct (h : ReferenceGauge F G g b) (hf : SpinLaws F) (hb : SpinBase F)
    (ht : ThreeForm F g) (hvac : UnitVacuum F) (hg : 0 < g)
    (charts : NeutralFusion F (rephase G (scale g b)) g) :
    ∀ k, Agree F (rephase G (scale g b)) k := by
  obtain ⟨hu, hPlus, hMinus⟩ := scale_spec (h.product_eq hf ht hvac) hg
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ 4
    · exact h.agree_low hf hb ht hg hu hPlus hMinus k hk
    obtain _ | n := k
    · omega
    intro s x hx
    by_cases hz : ∑ i, clock (s i) = 0
    · obtain ⟨A, hd, hp⟩ := charts n (by omega) s hz
      have hr : RamifiedPairs s A.length :=
        fun p h y hy he ↦ (hp p h y hy he).ramified (ih n (Nat.lt_succ_self _)) hy
      obtain ⟨v, hv, ha⟩ := generic_line x hx
      exact sub_eq_zero.mp (vanish_on_line (by omega) hx hv ha (A.branches x hv)
        (A.bounds hd.homogeneous hr.pairBounds hv ha))
    · rw [hf.selection s hx hz, rephase, h.selection s hx hz, mul_zero]

end ReferenceGauge
end StatMech.ThreeState
