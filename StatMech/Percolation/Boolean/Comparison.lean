module

public import StatMech.Percolation.Boolean.Geometry
public import StatMech.Percolation.Boolean.Sites
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-!
# Failure comparison from finite cell laws

Section 3 of the Boolean percolation paper. A coarse edge joins two cells whenever
some pair of occupants could be adjacent. Every path therefore survives projection.
The lower bounds from the starting sites transfer without an error term, even for
an infinite set of starting sites. Only the two events from the origin need to stabilize.
-/
@[expose] public section
noncomputable section
open Classical Filter MeasureTheory OAI.HyperedgeComparison
open scoped Topology

namespace StatMech.Boolean

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem eventProb_of_map {V : Type*} [Fintype V] {p : V → Set.Icc (0 : ℝ) 1}
    {f : Ω → V → Bool} (hm : Measurable f) (hlaw : μ.map f = law p)
    (P : (V → Bool) → Prop) :
    eventProb p P = μ.real {ω | P (f ω)} := by
  rw [eventProb_eq_real, ← hlaw, Measure.real_def, Measure.map_apply hm
    (Set.toFinite _).measurableSet]
  rfl

/-- The limit event need only agree almost surely with the eventual answers. -/
theorem tendsto_eventProb_of_stabilizes [IsFiniteMeasure μ] {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {p : ∀ n, V n → Set.Icc (0 : ℝ) 1} {f : ∀ n, Ω → V n → Bool}
    (hm : ∀ n, Measurable (f n)) (hlaw : ∀ n, μ.map (f n) = law (p n))
    (P : ∀ n, (V n → Bool) → Prop) (B : Set Ω)
    (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, P n (f n ω) ↔ ω ∈ B) :
    Tendsto (fun n => eventProb (p n) (P n)) atTop (𝓝 (μ.real B)) := by
  let D : ℕ → Set Ω := fun n => {ω | P n (f n ω)}
  have hD (n) : MeasurableSet (D n) :=
    (Set.toFinite {u | P n u}).measurableSet.preimage (hm n)
  have he : liminf D atTop =ᵐ[μ] B := by
    filter_upwards [h] with ω hω
    rw [mem_liminf_iff_eventually_mem]
    exact (eventually_congr hω).trans eventually_const
  have ht : Tendsto (fun n => μ (D n)) atTop (𝓝 (μ (liminf D atTop))) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
      (MeasurableSet.measurableSet_liminf hD) hD
    filter_upwards [h, he] with ω hω heω
    exact hω.mono fun _ h' => h'.trans heω.symm
  rw [measure_congr he] at ht
  have hprob (n) : eventProb (p n) (P n) = μ.real (D n) :=
    eventProb_of_map (hm n) (hlaw n) (P n)
  simp_rw [hprob]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ B)).comp ht

variable [IsProbabilityMeasure μ] {R : X → X → Prop} (hs : ∀ x y, R x y → R y x)
  (S : Ω → Set X) {V : ℕ → Type*} [∀ n, Fintype (V n)] (q : ∀ n, X → V n)
  (p : ∀ n, V n → Set.Icc (0 : ℝ) 1)
  (hm : ∀ n, Measurable (fun ω => occupied (q n) (S ω)))
  (hlaw : ∀ n, μ.map (fun ω => occupied (q n) (S ω)) = law (p n))
  (o : X) (A T : Set X)

include hs hm hlaw

/-- Multiplicative failure comparison, allowing exceptional configurations of measure zero.
Independence is used within each partition. Different resolutions may be coupled arbitrarily. -/
theorem failure_comparison_mul_ae
    (hA : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, coarse (q n) R (S ω) o A ↔ hits R (S ω) o A)
    (hT : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, coarse (q n) R (S ω) o T ↔ hits R (S ω) o T)
    (b : ℝ) (hb : ∀ a ∈ A, 1 - b ≤ μ.real {ω | hits R (S ω) a T}) :
    μ.real {ω | hits R (S ω) o A ∧ ¬hits R (S ω) o T} ≤ b * μ.real {ω | hits R (S ω) o A} := by
  let H (U : Set X) (n) (u : V n → Bool) := site (near (q n) R) u (q n o) (q n '' U)
  have hfail := tendsto_eventProb_of_stabilizes hm hlaw
    (fun n u => H A n u ∧ ¬H T n u) {ω | hits R (S ω) o A ∧ ¬hits R (S ω) o T} (by
      filter_upwards [hA, hT] with ω ha ht
      filter_upwards [ha, ht] with n ha' ht'
      exact and_congr ha' (not_congr ht'))
  have hhit := tendsto_eventProb_of_stabilizes hm hlaw (H A) {ω | hits R (S ω) o A} hA
  refine le_of_tendsto_of_tendsto' hfail (hhit.const_mul b) fun n => ?_
  have hs' : ∀ i j, near (q n) R i j → near (q n) R j i := by
    rintro _ _ ⟨x, y, rfl, rfl, h⟩
    exact ⟨y, x, rfl, rfl, hs x y h⟩
  apply site_failure_comparison_mul _ hs' (p n) (q n o) (q n '' A) (q n '' T) b
  rintro _ ⟨a, ha, rfl⟩
  rw [eventProb_of_map (hm n) (hlaw n)]
  exact (hb a ha).trans (measureReal_mono (fun _ h => coarse_of_hits (q n) h))

/-- Pointwise stabilization suffices without separate measurability hypotheses on paths. -/
theorem failure_comparison_mul
    (hA : ∀ ω, ∀ᶠ n in atTop, coarse (q n) R (S ω) o A ↔ hits R (S ω) o A)
    (hT : ∀ ω, ∀ᶠ n in atTop, coarse (q n) R (S ω) o T ↔ hits R (S ω) o T)
    (b : ℝ) (hb : ∀ a ∈ A, 1 - b ≤ μ.real {ω | hits R (S ω) a T}) :
    μ.real {ω | hits R (S ω) o A ∧ ¬hits R (S ω) o T} ≤ b * μ.real {ω | hits R (S ω) o A} :=
  failure_comparison_mul_ae hs S q p hm hlaw o A T (ae_of_all μ hA) (ae_of_all μ hT) b hb

theorem failure_comparison
    (hA : ∀ ω, ∀ᶠ n in atTop, coarse (q n) R (S ω) o A ↔ hits R (S ω) o A)
    (hT : ∀ ω, ∀ᶠ n in atTop, coarse (q n) R (S ω) o T ↔ hits R (S ω) o T)
    (b : ℝ) (hb0 : 0 ≤ b) (hb : ∀ a ∈ A, 1 - b ≤ μ.real {ω | hits R (S ω) a T}) :
    μ.real {ω | hits R (S ω) o A ∧ ¬hits R (S ω) o T} ≤ b :=
  (StatMech.Boolean.failure_comparison_mul hs S q p hm hlaw o A T hA hT b hb).trans
    (mul_le_of_le_one_right hb0 measureReal_le_one)

end StatMech.Boolean
