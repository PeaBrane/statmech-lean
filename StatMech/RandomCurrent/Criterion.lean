module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The random-current criterion of Aizenman, Duminil-Copin and Sidoravicius,
arXiv:1311.1937, equations (3.3)–(3.5) and (3.11)–(3.12). -/
@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
namespace StatMech.RandomCurrent

variable {V : Type*}

/-- Vanishing of the infimum of finite-set averages in ADS (1.12), for nonnegative
correlations. No shape or nesting condition is imposed on the witnessing sets. -/
def Vanishing (C : V → V → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : Finset V, B.Nonempty ∧
    ∑ x ∈ B, ∑ y ∈ B, C x y < ε * (B.card : ℝ) ^ 2

/-- Any number whose square bounds all finite averages from below must vanish. -/
theorem Vanishing.eq_zero {C : V → V → ℝ} (hv : Vanishing C) {a : ℝ}
    (h : ∀ B : Finset V, (B.card * a : ℝ) ^ 2 ≤ ∑ x ∈ B, ∑ y ∈ B, C x y) :
    a = 0 := by
  by_contra ha
  obtain ⟨B, _, hB⟩ := hv _ (sq_pos_of_ne_zero ha)
  rw [mul_comm (a ^ 2), ← mul_pow] at hB
  exact (h B).not_gt hB

theorem Vanishing.eq_zero_of_lower_bound {C : V → V → ℝ} (hv : Vanishing C) {a : ℝ}
    (h : ∀ x y, a ^ 2 ≤ C x y) : a = 0 := by
  apply hv.eq_zero
  intro B
  calc
    _ = ∑ _x ∈ B, ∑ _y ∈ B, a ^ 2 := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ h x y

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Transfer the finite switching bound to a union of increasing connection events.
The inner limit is at fixed cutoff. Full connections need not be cylinder events. -/
theorem link_le_of_cylinders (A : ℕ → Set Ω) (a : ℕ → ℕ → ℝ) (f : ℕ → ℝ) {F : ℝ}
    (hm : Monotone A) (ha : ∀ n, Tendsto (a n) atTop (𝓝 (μ.real (A n))))
    (hf : Tendsto f atTop (𝓝 F)) (hle : ∀ n, ∀ᶠ L in atTop, a n L ≤ f L) :
    μ.real (⋃ n, A n) ≤ F := by
  have ht : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real (⋃ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hm)
  exact le_of_tendsto ht (Eventually.of_forall fun n ↦
    le_of_tendsto_of_tendsto (ha n) hf (hle n))

/-- A ghost connection forces escape to each fixed distance once the box is large.
Passing to the decreasing intersection gives the gap bound in ADS (3.11). -/
theorem gap_le_of_cylinders (A : ℕ → Set Ω) (a : ℕ → ℕ → ℝ) (p f : ℕ → ℝ)
    {P F K : ℝ} (hA : ∀ n, MeasurableSet (A n)) (hm : Antitone A)
    (ha : ∀ n, Tendsto (a n) atTop (𝓝 (μ.real (A n))))
    (hp : Tendsto p atTop (𝓝 P)) (hf : Tendsto f atTop (𝓝 F))
    (hle : ∀ n, ∀ᶠ L in atTop, p L - f L ≤ K * a n L) :
    P - F ≤ K * μ.real (⋂ n, A n) := by
  have ht : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real (⋂ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun n ↦ (hA n).nullMeasurableSet) hm
        ⟨0, measure_ne_top μ _⟩)
  exact ge_of_tendsto (ht.const_mul K) (Eventually.of_forall fun n ↦
    le_of_tendsto_of_tendsto (hp.sub hf) ((ha n).const_mul K) (hle n))

/-- The second-moment bound for the number of events in a finite family that occur.
No independence, invariance, or correlation inequality is needed. -/
theorem sum_prob_sq_le_inter (A : V → Set Ω) (hm : ∀ x, MeasurableSet (A x))
    (B : Finset V) :
    (∑ x ∈ B, μ.real (A x)) ^ 2 ≤ ∑ x ∈ B, ∑ y ∈ B, μ.real (A x ∩ A y) := by
  let X : Ω → ℝ := fun ω ↦ ∑ x ∈ B, (A x).indicator 1 ω
  let Y : Ω → ℝ := fun ω ↦ ∑ x ∈ B, ∑ y ∈ B, (A x ∩ A y).indicator 1 ω
  let a := ∑ x ∈ B, μ.real (A x)
  have h₁ (x : V) : Integrable ((A x).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hm x)
  have h₂ (x y : V) : Integrable ((A x ∩ A y).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator ((hm x).inter (hm y))
  have hX : Integrable X μ := integrable_finsetSum B fun x _ ↦ h₁ x
  have hY : Integrable Y μ :=
    integrable_finsetSum B fun x _ ↦ integrable_finsetSum B fun y _ ↦ h₂ x y
  have hEX : ∫ ω, X ω ∂μ = a := by
    unfold X a
    rw [integral_finsetSum B fun x _ ↦ h₁ x]
    exact sum_congr rfl fun x _ ↦ integral_indicator_one (hm x)
  have hsq (ω : Ω) : X ω ^ 2 = Y ω := by
    simp only [X, Y, sq, sum_mul_sum, Set.inter_indicator_one, Pi.mul_apply]
  calc
    a ^ 2 = ∫ ω, 2 * a * X ω - a ^ 2 ∂μ := by
      rw [integral_sub (hX.const_mul _) (integrable_const _), integral_const_mul,
        hEX, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      ring
    _ ≤ ∫ ω, Y ω ∂μ := by
      apply integral_mono ((hX.const_mul _).sub (integrable_const _)) hY
      intro ω
      change 2 * a * X ω - a ^ 2 ≤ Y ω
      rw [← hsq ω]
      linarith only [sq_nonneg (X ω - a)]
    _ = _ := by
      unfold Y
      rw [integral_finsetSum B fun x _ ↦ integrable_finsetSum B fun y _ ↦ h₂ x y]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [integral_finsetSum B fun y _ ↦ h₂ x y]
      exact sum_congr rfl fun y _ ↦ integral_indicator_one ((hm x).inter (hm y))

variable (escape : V → Set Ω) (link : V → V → Set Ω) {C plus : V → V → ℝ} {m θ : ℝ}
  (hmeas : ∀ x, MeasurableSet (escape x))
  (hinv : ∀ x, μ.real (escape x) = θ)
  (huniq : ∀ x y, escape x ∩ escape y ≤ᵐ[μ] link x y)
  (hswitch : ∀ x y, μ.real (link x y) ≤ C x y)

include hmeas hinv huniq hswitch

/-- ADS (3.4). Uniqueness is only needed almost surely for each specified pair.
The law can live on any sample space, including a product of two current spaces. -/
theorem percolation_sq_le (B : Finset V) :
    (B.card * θ : ℝ) ^ 2 ≤ ∑ x ∈ B, ∑ y ∈ B, C x y := by
  have h := sum_prob_sq_le_inter μ escape hmeas B
  simp only [hinv, sum_const, nsmul_eq_mul] at h
  refine h.trans (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_)
  exact le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae (huniq x y)))
    (hswitch x y)

/-- ADS Theorem 3.1. A vanishing infimum rules out an infinite cluster at each vertex. -/
theorem percolation_eq_zero (hv : Vanishing C) : θ = 0 :=
  hv.eq_zero (percolation_sq_le μ escape link hmeas hinv huniq hswitch)

/-- The magnetic conclusion of ADS Theorem 1.2. A different path cost is allowed for
each pair. No bound on its growth with the separation is required. -/
theorem magnetization_eq_zero
    (hgap : ∀ x y, ∃ K : ℝ, plus x y - C x y ≤ K * μ.real (escape x))
    (hfkg : ∀ x y, m ^ 2 ≤ plus x y) (hv : Vanishing C) : m = 0 := by
  have hθ := percolation_eq_zero μ escape link hmeas hinv huniq hswitch hv
  apply hv.eq_zero_of_lower_bound
  intro x y
  obtain ⟨K, hk⟩ := hgap x y
  rw [hinv, hθ, mul_zero] at hk
  exact (hfkg x y).trans (sub_nonpos.mp hk)

end StatMech.RandomCurrent
