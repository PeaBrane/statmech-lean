module

public import StatMech.Percolation.CriticalDensity.Defs
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Tools for internal clusters of long intervals

Independence of bits in disjoint sets of pairs, a second-moment bound for the number of events that
occur, and Markov's inequality for finitely many bits.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Config Pair)
namespace StatMech.Excess.Interface

/-- Events that depend on finitely many bits in two disjoint sets of pairs are independent. -/
theorem lineLaw_inter {E₁ E₂ : Type*} [Finite E₁] [Finite E₂] (K : ℕ → ℝ≥0) {ι₁ : E₁ → Pair 1}
    {ι₂ : E₂ → Pair 1} (h : ∀ a b, ι₁ a ≠ ι₂ b) (P : (E₁ → Bool) → Prop) (Q : (E₂ → Bool) → Prop) :
    (lineLaw K).real {ω | P (fun e ↦ ω (ι₁ e)) ∧ Q fun e ↦ ω (ι₂ e)} =
      (lineLaw K).real {ω | P fun e ↦ ω (ι₁ e)} * (lineLaw K).real {ω | Q fun e ↦ ω (ι₂ e)} := by
  have hi : iIndepFun (fun (e : Pair 1) (ω : Config 1) ↦ ω e) (lineLaw K) := by
    unfold lineLaw OAI.ProductCylinder.law
    exact iIndepFun_infinitePi (X := fun _ b ↦ b) fun _ ↦ measurable_id
  have hd : Disjoint (Set.range ι₁) (Set.range ι₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact h a b hb.symm
  have h₁ : Measurable fun (η : Set.range ι₁ → Bool) (e : E₁) ↦ η ⟨ι₁ e, Set.mem_range_self e⟩ := by
    fun_prop
  have h₂ : Measurable fun (η : Set.range ι₂ → Bool) (e : E₂) ↦ η ⟨ι₂ e, Set.mem_range_self e⟩ := by
    fun_prop
  have hf := (hi.indepFun_set _ _ hd fun e ↦ measurable_pi_apply e).comp h₁ h₂
  have := hf.measure_inter_preimage_eq_mul {η | P η} {η | Q η} (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal this

theorem measurableSet_bits {E : Type*} [Finite E] (ι : E → Pair 1) (P : (E → Bool) → Prop) :
    MeasurableSet {ω : Config 1 | P fun e ↦ ω (ι e)} := by
  have h : Measurable fun (ω : Config 1) (e : E) ↦ ω (ι e) := by fun_prop
  exact h (Set.toFinite {η | P η}).measurableSet

theorem measurableSet_see (a : ℤ) (N : ℕ) (P : (IntervalEdge N → Bool) → Prop) :
    MeasurableSet {ω : Config 1 | P (see a N ω)} := measurableSet_bits (linePair a N) P

/-- Pairs in disjoint intervals are different. -/
theorem linePair_ne {a a' : ℤ} {n n' : ℕ} (h : a + n ≤ a' ∨ a' + n' ≤ a) (e : IntervalEdge n)
    (e' : IntervalEdge n') : linePair a n e ≠ linePair a' n' e' := by
  intro he
  have h₁ := e.1.1.2
  have h₂ := e.1.2.2
  have h₃ := e'.1.1.2
  have h₄ := e'.1.2.2
  rcases Sym2.eq_iff.mp he with ⟨h₅, -⟩ | ⟨h₅, -⟩
  · have := point_injective h₅
    omega
  · have := point_injective h₅
    omega

/-- The law seen in an interval does not depend on its position. -/
theorem lineLaw_see_eq (K : ℕ → ℝ≥0) (a a' : ℤ) (N : ℕ) (P : (IntervalEdge N → Bool) → Prop) :
    (lineLaw K).real {ω | P (see a N ω)} = (lineLaw K).real {ω | P (see a' N ω)} := by
  rw [lineLaw_see, lineLaw_see]

/-- The mean of an indicator over the bits of an interval, for any choice of decidability. -/
theorem bitMean_ite (K : ℕ → ℝ≥0) (a : ℤ) (N : ℕ) (P : (IntervalEdge N → Bool) → Prop)
    [∀ ξ, Decidable (P ξ)] : bitMean (fun e ↦ rate K N e) (fun ξ ↦ if P ξ then 1 else 0) =
      (lineLaw K).real {ω | P (see a N ω)} := by
  rw [lineLaw_see]
  congr 1
  funext ξ
  split_ifs <;> rfl

/-- Chebyshev's inequality for the number of events that occur, when the events have equal
probability and each of them is uncorrelated with all but `C` of the others. -/
theorem card_events_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (I : Finset ι) {Y : ι → Set Ω} (hY : ∀ x, MeasurableSet (Y x)) {p : ℝ}
    (hp : ∀ x ∈ I, μ.real (Y x) = p) {C : ℕ}
    (hC : ∀ x ∈ I, (I.filter fun y ↦ μ.real (Y x ∩ Y y) ≠ p ^ 2).card ≤ C) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | p * I.card + t ≤ (I.filter fun x ↦ ω ∈ Y x).card} ≤ C * I.card / t ^ 2 := by
  let g : ι → Ω → ℝ := fun x ↦ (Y x).indicator 1
  have hg (x : ι) : Integrable (g x) μ :=
    (integrable_const (1 : ℝ)).indicator (hY x)
  have hgg (x y : ι) : (fun ω ↦ g x ω * g y ω) = (Y x ∩ Y y).indicator 1 := by
    funext ω
    by_cases h₁ : ω ∈ Y x <;> by_cases h₂ : ω ∈ Y y <;> simp [g, h₁, h₂]
  have hggi (x y : ι) : Integrable (fun ω ↦ g x ω * g y ω) μ := by
    rw [hgg]
    exact (integrable_const (1 : ℝ)).indicator ((hY x).inter (hY y))
  have hm (x y : ι) (ω : Ω) : (g x ω - p) * (g y ω - p) =
      g x ω * g y ω - p * g x ω - p * g y ω + p ^ 2 := by ring
  have hmi (x y : ι) : Integrable (fun ω ↦ (g x ω - p) * (g y ω - p)) μ := by
    simp only [hm]
    exact (((hggi x y).sub ((hg x).const_mul p)).sub ((hg y).const_mul p)).add
      (integrable_const _)
  have hcov (x) (hx : x ∈ I) (y) (hy : y ∈ I) :
      ∫ ω, (g x ω - p) * (g y ω - p) ∂μ = μ.real (Y x ∩ Y y) - p ^ 2 := by
    have h₁ (z) (hz : z ∈ I) : ∫ ω, g z ω ∂μ = p := by
      rw [← hp z hz]
      exact integral_indicator_one (hY z)
    have i₁ : Integrable (fun ω ↦ p * g x ω) μ := (hg x).const_mul p
    have i₂ : Integrable (fun ω ↦ p * g y ω) μ := (hg y).const_mul p
    have i₃ : Integrable (fun ω ↦ g x ω * g y ω - p * g x ω) μ := (hggi x y).sub i₁
    have i₄ : Integrable (fun ω ↦ g x ω * g y ω - p * g x ω - p * g y ω) μ := i₃.sub i₂
    simp only [hm]
    rw [integral_add i₄ (integrable_const _), integral_sub i₃ i₂, integral_sub (hggi x y) i₁,
      integral_const_mul, integral_const_mul, h₁ x hx, h₁ y hy, hgg,
      integral_indicator_one ((hY x).inter (hY y))]
    simp
    ring
  let f : Ω → ℝ := fun ω ↦ ∑ x ∈ I, (g x ω - p)
  have hf (ω : Ω) : f ω = (I.filter fun x ↦ ω ∈ Y x).card - p * I.card := by
    simp only [f, g, sum_sub_distrib, sum_const, nsmul_eq_mul, Set.indicator_apply, Pi.one_apply,
      sum_boole, mul_comm]
  have hsq (ω : Ω) : f ω ^ 2 = ∑ x ∈ I, ∑ y ∈ I, (g x ω - p) * (g y ω - p) := by
    rw [sq, sum_mul_sum]
  have hint : Integrable (fun ω ↦ f ω ^ 2) μ := by
    simp only [hsq]
    exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hmi x y
  have hE : ∫ ω, f ω ^ 2 ∂μ ≤ C * I.card := by
    simp only [hsq]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hmi x y]
    have : ∀ x ∈ I, ∫ ω, ∑ y ∈ I, (g x ω - p) * (g y ω - p) ∂μ ≤ C := by
      intro x hx
      rw [integral_finsetSum _ fun y _ ↦ hmi x y, sum_congr rfl fun y hy ↦ hcov x hx y hy]
      have h₁ : ∀ y ∈ I, μ.real (Y x ∩ Y y) - p ^ 2 ≤
          if μ.real (Y x ∩ Y y) ≠ p ^ 2 then 1 else 0 := by
        intro y _
        split_ifs with h
        · have := measureReal_le_one (μ := μ) (s := Y x ∩ Y y)
          nlinarith [sq_nonneg p]
        · rw [not_not.mp h, sub_self]
      refine (sum_le_sum h₁).trans ?_
      rw [sum_boole]
      exact_mod_cast hC x hx
    refine (sum_le_sum this).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω ↦ f ω ^ 2)
    (.of_forall fun ω ↦ sq_nonneg _) hint (t ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ ?_) (sq_nonneg t))
    (hM.trans hE)
  have h₁ : t ≤ f ω := by
    rw [hf]
    have : p * I.card + t ≤ (I.filter fun x ↦ ω ∈ Y x).card := hω
    linarith
  exact pow_le_pow_left₀ ht.le h₁ 2

/-- Markov's inequality for the number of events that occur. -/
theorem card_events_markov {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (I : Finset ι) {Y : ι → Set Ω} (hY : ∀ x, MeasurableSet (Y x)) {p : ℝ}
    (hp : ∀ x ∈ I, μ.real (Y x) ≤ p) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ (I.filter fun x ↦ ω ∈ Y x).card} ≤ I.card * p / t := by
  let g : ι → Ω → ℝ := fun x ↦ (Y x).indicator 1
  have hg (x : ι) : Integrable (g x) μ := (integrable_const (1 : ℝ)).indicator (hY x)
  have hf (ω : Ω) : ((I.filter fun x ↦ ω ∈ Y x).card : ℝ) = ∑ x ∈ I, g x ω := by
    simp only [g, Set.indicator_apply, Pi.one_apply, sum_boole]
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω ↦ ∑ x ∈ I, g x ω)
    (.of_forall fun ω ↦ sum_nonneg fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrable_finsetSum _ fun x _ ↦ hg x) t
  rw [integral_finsetSum _ fun x _ ↦ hg x] at hM
  rw [le_div_iff₀ ht, mul_comm]
  simp only [hf]
  refine hM.trans ((sum_le_sum fun x hx ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul]))
  rw [integral_indicator_one (hY x)]
  exact hp x hx

end StatMech.Excess.Interface
