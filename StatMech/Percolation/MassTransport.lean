module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Mass transport for stationary random configurations

The kernel `m x y ω` is the nonnegative mass sent from `x` to `y` in configuration `ω`.
Shifting the configuration by `g` corresponds to adding `g` on the left to both vertices.
The balance identity allows infinite mass, arbitrary roots and noncommutative groups.

The exclusion results use a single exceptional null set for all receiving vertices.
In particular an equivariant marking of an infinite cluster has either no marks
or infinitely many marks.
-/

public section
open MeasureTheory
open scoped ENNReal
namespace StatMech.MassTransport

variable {G Ω : Type*} [AddGroup G] [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : G → Ω → Ω} {m : G → G → Ω → ℝ≥0∞}

/-- The deterministic identity for a translation-invariant matrix of expected masses.
The change of variables takes the directed pair `(o, y)` to `(i - y + o, i)`. -/
theorem tsum_balance {a : G → G → ℝ≥0∞} (ha : ∀ g x y, a (g + x) (g + y) = a x y)
    (o i : G) : ∑' y, a o y = ∑' x, a x i := by
  let e := (Equiv.subLeft i).trans (Equiv.addRight o)
  refine Eq.trans (tsum_congr fun y ↦ ?_) (e.tsum_eq (fun x ↦ a x i))
  change a o y = a (i - y + o) i
  simpa only [sub_add_cancel] using (ha (i - y) o y).symm

variable [Countable G]

/-- Balance with measurability and covariance required only almost everywhere. -/
theorem balance_ae (hμ : ∀ g, MeasurePreserving (τ g) μ μ)
    (hm : ∀ x y, AEMeasurable (m x y) μ)
    (heq : ∀ g x y, m (g + x) (g + y) =ᵐ[μ] m x y ∘ τ g) (o i : G) :
    (∫⁻ ω, ∑' y, m o y ω ∂μ) = ∫⁻ ω, ∑' x, m x i ω ∂μ := by
  rw [lintegral_tsum (hm o), lintegral_tsum (fun x ↦ hm x i)]
  refine tsum_balance (a := fun x y ↦ ∫⁻ ω, m x y ω ∂μ) (fun g x y ↦ ?_) o i
  exact (lintegral_congr_ae (heq g x y)).trans ((hμ g).lintegral_comp' (hm x y))

/-- Expected mass sent from `o` equals expected mass received at `i`. -/
theorem balance (hμ : ∀ g, MeasurePreserving (τ g) μ μ) (hm : ∀ x y, Measurable (m x y))
    (heq : ∀ g x y, m (g + x) (g + y) = m x y ∘ τ g) (o i : G) :
    (∫⁻ ω, ∑' y, m o y ω ∂μ) = ∫⁻ ω, ∑' x, m x i ω ∂μ :=
  balance_ae hμ (fun x y ↦ (hm x y).aemeasurable) (fun g x y ↦ (heq g x y).eventuallyEq) o i

/-- Finite expected mass sent from one root rules out infinite arrivals anywhere. -/
theorem ae_finite_incoming (hμ : ∀ g, MeasurePreserving (τ g) μ μ)
    (hm : ∀ x y, Measurable (m x y)) (heq : ∀ g x y, m (g + x) (g + y) = m x y ∘ τ g)
    {o : G} (hout : (∫⁻ ω, ∑' y, m o y ω ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ i, ∑' x, m x i ω < ∞ := by
  refine ae_all_iff.mpr fun i ↦ ae_lt_top ?_ ?_
  · simp only [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s ↦ s.measurable_fun_sum fun x _ ↦ hm x i
  · rwa [← balance hμ hm heq o i]

variable [IsFiniteMeasure μ]

/-- A deterministic finite bound on the outgoing mass at one root suffices. -/
theorem ae_finite_incoming_of_bound (hμ : ∀ g, MeasurePreserving (τ g) μ μ)
    (hm : ∀ x y, Measurable (m x y)) (heq : ∀ g x y, m (g + x) (g + y) = m x y ∘ τ g)
    {o : G} {c : ℝ≥0∞} (hc : c ≠ ∞) (hout : ∀ᵐ ω ∂μ, ∑' y, m o y ω ≤ c) :
    ∀ᵐ ω ∂μ, ∀ i, ∑' x, m x i ω < ∞ := by
  refine ae_finite_incoming hμ hm heq (o := o) (ne_top_of_le_ne_top ?_ (lintegral_mono_ae hout))
  rw [lintegral_const]
  exact ENNReal.mul_ne_top hc (measure_ne_top _ _)

omit [AddGroup G] [IsFiniteMeasure μ] in
/-- A random vertex set with measurable membership tests has measurable extended cardinality. -/
theorem measurable_encard {S : Ω → Set G} (hs : ∀ y, MeasurableSet {ω | y ∈ S ω}) :
    Measurable fun ω ↦ ((S ω).encard : ℝ≥0∞) := by
  have h (ω) : ((S ω).encard : ℝ≥0∞) = ∑' y, (S ω).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
    rw [← tsum_subtype, ENNReal.tsum_set_one]
  simp only [h, tsum_eq_iSup_sum]
  apply Measurable.iSup
  intro s
  refine Finset.measurable_fun_sum s fun y _ ↦ ?_
  exact measurable_const.indicator (hs y)

/-- Only finitely many senders can have the same finite nonempty target set.
Each sender divides one unit equally among its targets, sending zero mass if
its target set is empty or infinite. -/
theorem ae_finite_common_targets (hμ : ∀ g, MeasurePreserving (τ g) μ μ)
    {T : G → Ω → Set G} (hm : ∀ x y, MeasurableSet {ω | y ∈ T x ω})
    (heq : ∀ g x y ω, g + y ∈ T (g + x) ω ↔ y ∈ T x (τ g ω)) :
    ∀ᵐ ω ∂μ, ∀ S : Set G, S.Finite → S.Nonempty → {x | T x ω = S}.Finite := by
  classical
  let m : G → G → Ω → ℝ≥0∞ := fun x y ω ↦
    (T x ω).indicator (fun _ ↦ ((T x ω).encard : ℝ≥0∞)⁻¹) y
  have hmeas (x y) : Measurable (m x y) := by
    simp only [m, Set.indicator_apply]
    exact Measurable.ite (hm x y) (measurable_encard (hm x)).inv measurable_const
  have hcov (g x y) : m (g + x) (g + y) = m x y ∘ τ g := by
    funext ω
    have hp : (Equiv.addLeft g) ⁻¹' T (g + x) ω = T x (τ g ω) :=
      Set.ext fun z ↦ heq g x z ω
    have hc := Set.encard_preimage_of_bijective (Equiv.addLeft g).bijective (T (g + x) ω)
    rw [hp] at hc
    simp only [m, Function.comp_apply, Set.indicator_apply, heq, hc]
  have hout : ∀ᵐ ω ∂μ, ∑' y, m 0 y ω ≤ 1 := by
    refine .of_forall fun ω ↦ ?_
    simp only [m, ← tsum_subtype, ENNReal.tsum_set_const]
    exact ENNReal.mul_inv_le_one _
  filter_upwards [ae_finite_incoming_of_bound hμ hmeas hcov ENNReal.one_ne_top hout] with ω hω
  rintro S hS ⟨y, hy⟩
  have hp : ((S.encard : ℝ≥0∞)⁻¹) ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENat.toENNReal_lt_top.mpr hS.encard_lt_top).ne
  refine (ENNReal.finite_const_le_of_tsum_ne_top (hω y).ne hp).subset ?_
  intro x hx
  change T x ω = S at hx
  change _ ≤ m x y ω
  simp only [m, hx, Set.indicator_of_mem hy, le_refl]

/-- Almost surely, each infinite cluster containing a mark contains infinitely many.
The cluster map need only be constant along each of its clusters. -/
theorem ae_no_finite_marks (hμ : ∀ g, MeasurePreserving (τ g) μ μ)
    {C : G → Ω → Set G} {M : Ω → Set G}
    (hC : ∀ x y, MeasurableSet {ω | y ∈ C x ω}) (hM : ∀ y, MeasurableSet {ω | y ∈ M ω})
    (hc : ∀ g x y ω, g + y ∈ C (g + x) ω ↔ y ∈ C x (τ g ω))
    (hm : ∀ g y ω, g + y ∈ M ω ↔ y ∈ M (τ g ω))
    (hclass : ∀ᵐ ω ∂μ, ∀ x, ∀ y ∈ C x ω, C y ω = C x ω) :
    ∀ᵐ ω ∂μ, ∀ x, (C x ω).Infinite → (C x ω ∩ M ω).Nonempty → (C x ω ∩ M ω).Infinite := by
  have hh := ae_finite_common_targets hμ (T := fun x ω ↦ C x ω ∩ M ω)
    (fun x y ↦ (hC x y).inter (hM y)) (fun g x y ω ↦ and_congr (hc g x y ω) (hm g y ω))
  filter_upwards [hh, hclass] with ω hω hconst
  intro x hinf hne hfin
  exact hinf ((hω _ hfin hne).subset fun y hy ↦ congrArg (· ∩ M ω) (hconst x y hy))

end StatMech.MassTransport
