module

public import StatMech.CFT.ReferenceGauge
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases

/-!
# Vacuum coefficient from the centered neutral pair estimate

Use the two-spectator case of Proposition 2.1 of the revised three-state paper.
The pair in slots 2 and 3 contracts while the opposite-charge spectators stay
separated. The bound is an input. It gives the vacuum coefficient used in the
reference comparison without a conformal block expansion or a braiding law.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState
open ReferenceGauge

namespace NeutralPair

/-- Distance from the first contracting spin to the nearer spectator. -/
def scale (x : Config) : ℝ := min ‖x 0 - x 2‖ ‖x 1 - x 2‖

def ratio (x : Config) : ℝ := ‖x 2 - x 3‖ / scale x

/-- Bounding this quantity confines the rescaled spectators to a compact
set away from the origin and the spectator diagonal. -/
def shape (x : Config) : ℝ :=
  max (max ‖x 0 - x 2‖ ‖x 1 - x 2‖ / scale x) (scale x / ‖x 0 - x 1‖)

def envelope (x : Config) : ℝ :=
  scale x ^ ((-4 : ℝ) / 15) * ratio x ^ ((4 : ℝ) / 5)

def normalized (F : Correlations) (x : Config) : ℂ :=
  ↑(‖x 2 - x 3‖ ^ ((4 : ℝ) / 15)) * F 4 (fourWord 1) x

def centered (F : Correlations) (x : Config) : ℂ :=
  normalized F x - F 2 ![true, false] ![x 0, x 1]

theorem envelope_nonneg (x : Config) : 0 ≤ envelope x := by
  unfold envelope ratio scale
  positivity

end NeutralPair

open NeutralPair

/-- The upper estimate in norm for the alternating order. The constants may
depend on the compact range of rescaled spectator configurations. -/
def NeutralPairBound (F : Correlations) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ x : Config, Function.Injective x → shape x ≤ R → ratio x < δ →
      ‖centered F x‖ ≤ C * envelope x

/-- The one-sided real estimate is enough on the lattice side. -/
def NeutralPairUpper (F : Correlations) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ x : Config, Function.Injective x → shape x ≤ R → ratio x < δ →
      (centered F x).re ≤ C * envelope x

variable {F : Correlations}

/-- The matching positive lower estimate is stronger than needed to remove
the absolute value. Nonnegativity alone suffices. -/
theorem NeutralPairBound.of_two_sided
    (h : ∀ R : ℝ, 0 < R → ∃ c C δ : ℝ, 0 ≤ c ∧ 0 < C ∧ 0 < δ ∧
      ∀ x : Config, Function.Injective x → shape x ≤ R → ratio x < δ →
        ∃ e : ℝ, centered F x = ↑e ∧ c * envelope x ≤ e ∧ e ≤ C * envelope x) :
    NeutralPairBound F := by
  intro R hR
  obtain ⟨c, C, δ, hc, hC, hδ, he⟩ := h R hR
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro x hx hs ht
  obtain ⟨e, h₀, h₁, h₂⟩ := he x hx hs ht
  have hp := (mul_nonneg hc (envelope_nonneg x)).trans h₁
  rwa [h₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]

private theorem spectator_value (hb : SpinBase F) {x : Config} (hx : Function.Injective x) :
    F 2 ![true, false] ![x 0, x 1] = ↑(‖x 0 - x 1‖ ^ ((-4 : ℝ) / 15)) := by
  have he : x 0 ≠ x 1 := hx.ne (by decide)
  have hj : Function.Injective ![x 0, x 1] := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [he, he.symm]
  rw [hb.two _ _ hj]
  simp

/-- Positive association supplies the sign after exchanging positions 1 and 2. -/
theorem SpinLimit.centered_alternating {M : ℕ → SpinMesh} (hs : SpinLimit M F)
    (hp : PairScaling M) {x : Config} (hx : Function.Injective x) :
    ‖centered F x‖ = (centered F x).re := by
  let e : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hw : fourWord 1 ∘ e = fourWord 0 := by funext i; fin_cases i <;> rfl
  have he := hs.laws.permute (fourWord 1) hx e
  rw [hw] at he
  have hl : ‖x 0 - x 1‖ ^ ((-4 : ℝ) / 15) * ‖x 2 - x 3‖ ^ ((-4 : ℝ) / 15) ≤
      (F 4 (fourWord 0) (x ∘ e)).re := hs.pair_lower hp (hx.comp e.injective)
  rw [he] at hl
  have hpos := norm_sub_pos_iff.mpr (hx.ne (by decide : (2 : Fin 4) ≠ 3))
  have hn := mul_le_mul_of_nonneg_left hl
    (Real.rpow_nonneg hpos.le ((4 : ℝ) / 15))
  rw [mul_left_comm, ← Real.rpow_add hpos, show (4 : ℝ)/15 + -4/15 = 0 by norm_num,
    Real.rpow_zero, mul_one] at hn
  rw [centered, normalized, spectator_value (hs.base hp) hx, ← hs.real (fourWord 1) hx,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hn), Complex.ofReal_re]

theorem NeutralPairUpper.bound {M : ℕ → SpinMesh} (h : NeutralPairUpper F)
    (hs : SpinLimit M F) (hp : PairScaling M) : NeutralPairBound F := by
  intro R hR
  obtain ⟨C, hC, δ, hδ, hu⟩ := h R hR
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro x hx hr ht
  rw [hs.centered_alternating hp hx]
  exact hu x hx hr ht

namespace NeutralPairBound

variable {α : Type*} {l : Filter α} {x : α → Config} {q : Config}

/-- The centered estimate vanishes along any approach to a simple pair
collision. The spectators and the pair center may all move. -/
theorem centered_limit (h : NeutralPairBound F) (hx : Tendsto x l (𝓝 q))
    (hinj : ∀ᶠ i in l, Function.Injective (x i)) (h₀ : q 0 ≠ q 2) (h₁ : q 1 ≠ q 2)
    (hs : q 0 ≠ q 1) (hp : q 2 = q 3) :
    Tendsto (fun i ↦ centered F (x i)) l (𝓝 0) := by
  have hn (j k : Fin 4) := ((tendsto_pi_nhds.mp hx j).sub (tendsto_pi_nhds.mp hx k)).norm
  have hd : 0 < scale q := lt_min (norm_sub_pos_iff.mpr h₀) (norm_sub_pos_iff.mpr h₁)
  have hD : Tendsto (fun i ↦ scale (x i)) l (𝓝 (scale q)) := (hn 0 2).min (hn 1 2)
  have hshape : Tendsto (fun i ↦ shape (x i)) l (𝓝 (shape q)) :=
    (((hn 0 2).max (hn 1 2)).div hD hd.ne').max (hD.div (hn 0 1) (norm_sub_pos_iff.mpr hs).ne')
  have hratio : Tendsto (fun i ↦ ratio (x i)) l (𝓝 0) := by
    have ht := (hn 2 3).div hD hd.ne'
    rw [hp, sub_self, norm_zero, zero_div] at ht
    exact ht
  let R := |shape q| + 1
  obtain ⟨C, _, δ, hδ, hb⟩ := h R (by unfold R; positivity)
  have hr : shape q < R := (le_abs_self _).trans_lt (lt_add_one _)
  have hv := ((hD.rpow_const (p := -4/15) (.inl hd.ne')).mul
    (hratio.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 4/5))).const_mul C
  rw [mul_zero, mul_zero] at hv
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hinj, hshape.eventually (gt_mem_nhds hr),
    hratio.eventually (gt_mem_nhds hδ)] with i hi hr hδ
  exact hb _ hi (le_of_lt hr) hδ

/-- The spectator factor is fixed by the two-point normalization. -/
theorem normalized_limit (h : NeutralPairBound F) (hb : SpinBase F)
    (hx : Tendsto x l (𝓝 q)) (hinj : ∀ᶠ i in l, Function.Injective (x i))
    (h₀ : q 0 ≠ q 2) (h₁ : q 1 ≠ q 2) (hs : q 0 ≠ q 1) (hp : q 2 = q 3) :
    Tendsto (fun i ↦ normalized F (x i)) l (𝓝 (↑(‖q 0 - q 1‖ ^ ((-4 : ℝ) / 15)) : ℂ)) := by
  have hc := h.centered_limit hx hinj h₀ h₁ hs hp
  have ht := ((tendsto_pi_nhds.mp hx 0).sub (tendsto_pi_nhds.mp hx 1)).norm
  have hu := hc.add (ht.rpow_const (p := -4/15)
    (.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs)))).ofReal
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [hinj] with i hi
  rw [centered, spectator_value hb hi, sub_add_cancel]

end NeutralPairBound

namespace NeutralPair

/-- The natural short-distance factor on the physical slice agrees exactly
with the cross-ratio normalization. The two spectators are one unit apart. -/
theorem normalized_fourSlice {z : ℂ} (ho : z ≠ 1) (ht : z ≠ 2) (F : Correlations) :
    normalized F (fourSlice z) = ↑(‖z‖ ^ ((4 : ℝ) / 15)) * fourReduced F 1 z := by
  let x := fourSlice z
  let d := (x 0 - x 2) * (x 1 - x 3)
  have h₁ : 1 - z ≠ 0 := sub_ne_zero.mpr ho.symm
  have h₂ : 2 - z ≠ 0 := sub_ne_zero.mpr ht.symm
  have hd : d ≠ 0 := by
    change (0 - (2 - z)) * (1 - (2 - z) / (1 - z)) ≠ 0
    rw [show 1 - (2 - z) / (1 - z) = -(1 - z)⁻¹ by field_simp; ring]
    exact mul_ne_zero (sub_ne_zero.mpr h₂.symm) (neg_ne_zero.mpr (inv_ne_zero h₁))
  have he : (x 0 - x 1) * (x 2 - x 3) = z * d :=
    (div_eq_iff hd).mp (spinRatio_fourSlice ho ht)
  have hnorm : ‖x 2 - x 3‖ = ‖z‖ * ‖d‖ := by
    have h : ‖x 0 - x 1‖ = 1 := by simp [x, fourSlice]
    rw [← norm_mul, ← he, norm_mul, h, one_mul]
  change (↑(‖x 2 - x 3‖ ^ ((4 : ℝ) / 15)) : ℂ) * F 4 (fourWord 1) x =
    _ * (F 4 (fourWord 1) x / ↑(‖d‖ ^ ((-4 : ℝ) / 15)))
  rw [hnorm, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), neg_div,
    Real.rpow_neg (norm_nonneg _), Complex.ofReal_inv, div_inv_eq_mul, Complex.ofReal_mul]
  ring

private theorem slice_limit :
    Tendsto fourSlice (𝓝[≠] (0 : ℂ)) (𝓝 (fourSlice 0)) := by
  have hc : ContinuousAt fourSlice 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [fourSlice] <;> fun_prop (disch := norm_num)
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

end NeutralPair

/-- The normalized vacuum limit holds along every complex direction. -/
theorem NeutralPairBound.reduced_limit (h : NeutralPairBound F) (hb : SpinBase F) :
    Tendsto (fun z : ℂ ↦ (↑(‖z‖ ^ ((4 : ℝ) / 15)) : ℂ) * fourReduced F 1 z)
      (𝓝[≠] 0) (𝓝 1) := by
  have h₁ := (eventually_ne_nhds (zero_ne_one : (0 : ℂ) ≠ 1)).filter_mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  have h₂ := (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ 2)).filter_mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  have hi : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Function.Injective (fourSlice z) := by
    filter_upwards [self_mem_nhdsWithin, h₁, h₂] with z hn ho ht using fourSlice_injective hn ho ht
  have hv := h.normalized_limit hb slice_limit hi (by norm_num [fourSlice])
    (by norm_num [fourSlice]) (by norm_num [fourSlice]) (by norm_num [fourSlice])
  have hw : ‖fourSlice 0 0 - fourSlice 0 1‖ = 1 := by simp [fourSlice]
  rw [hw, Real.one_rpow, Complex.ofReal_one] at hv
  refine hv.congr' ?_
  filter_upwards [h₁, h₂] with z ho ht using normalized_fourSlice ho ht F

/-- The order-four pole on the root cover has unit coefficient. -/
theorem NeutralPairBound.unitVacuum (h : NeutralPairBound F) (hb : SpinBase F) :
    ReferenceGauge.UnitVacuum F := by
  have hr : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 15) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 0).pow 15).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
  refine ((h.reduced_limit hb).comp hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [Function.comp_apply, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, ← Real.rpow_natCast_mul hp.le]
  rw [show ((15 : ℕ) : ℝ) * (4 / 15) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Complex.ofReal_pow]

/-- On a normalized spin limit, only the real upper estimate remains. -/
theorem NeutralPairUpper.unitVacuum {M : ℕ → SpinMesh} (h : NeutralPairUpper F)
    (hs : SpinLimit M F) (hp : PairScaling M) : ReferenceGauge.UnitVacuum F :=
  (h.bound hs hp).unitVacuum (hs.base hp)

end StatMech.ThreeState
