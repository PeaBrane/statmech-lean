module

public import StatMech.Percolation.Boolean.Finiteness
public import StatMech.Percolation.Boolean.Comparison

/-!
# Failure comparison for a Poisson cloud with fixed points

Pei, Boolean percolation, §3 and the marked extension of §8. A cloud with the Poisson
void functional in a totally bounded window suffices. The relation may include tangent
balls and the intensity may have atoms. The conclusion also retains the probability
of reaching the anchor set as a factor.
-/
@[expose] public section
noncomputable section
open Classical Filter MeasureTheory
namespace StatMech.Boolean

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace Ω] (hX : TotallyBounded (Set.univ : Set X))
  (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
  (η : Ω → Set X)
  (hm : ∀ B : Set X, MeasurableSet B → MeasurableSet {ω | Disjoint (η ω) B})
  (hv : ∀ B : Set X, MeasurableSet B →
    μ.real {ω | Disjoint (η ω) B} = Real.exp (-ν.real B))
  {F A T : Set X} {o : X}

include hX hm hv

theorem poisson_failure_mul {R : X → X → Prop} (hs : ∀ x y, R x y → R y x)
    (hR : IsClosed {p : X × X | R p.1 p.2}) (hF : F.Finite) (ho : o ∈ F)
    (hA : A.Finite) (hT : MeasurableSet T) (b : ℝ)
    (hb : ∀ a ∈ A, 1 - b ≤ μ.real {ω | hits R (F ∪ η ω) a T}) :
    μ.real {ω | hits R (F ∪ η ω) o A ∧ ¬hits R (F ∪ η ω) o T} ≤
      b * μ.real {ω | hits R (F ∪ η ω) o A} := by
  obtain ⟨V, q, hV, hf, hqA, hqT, hmesh⟩ := exists_mesh hX hA hT
  let : ∀ n, Fintype (V n) := fun n => @Fintype.ofFinite _ (hV n)
  choose p hp hl using fun n => occupied_law μ ν η hm hv F (q n) (hf n)
  refine failure_comparison_mul_ae hs (fun ω => F ∪ η ω) q p hp hl o A T ?_ ?_ b hb
  · filter_upwards [ae_finite_of_void hX μ ν η hm hv] with ω hω
    exact eventually_coarse_iff_hits q hmesh hR (hF.union hω) (Or.inl ho) hqA
  · filter_upwards [ae_finite_of_void hX μ ν η hm hv] with ω hω
    exact eventually_coarse_iff_hits q hmesh hR (hF.union hω) (Or.inl ho) hqT

/-- The marked Boolean model uses a continuous center and a continuous radius on mark
space. Taking center = id and radius = 1/2 gives the unit-distance graph. -/
theorem ball_failure {Y : Type*} [MetricSpace Y] (center : X → Y) (radius : X → ℝ)
    (hc : Continuous center) (hr : Continuous radius)
    (hF : F.Finite) (ho : o ∈ F) (hA : A ⊆ F) (hT : MeasurableSet T)
    (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ a ∈ A, 1 - b ≤ μ.real {ω | hits
      (fun x y => dist (center x) (center y) ≤ radius x + radius y) (F ∪ η ω) a T}) :
    let R := fun x y => dist (center x) (center y) ≤ radius x + radius y
    μ.real {ω | hits R (F ∪ η ω) o A ∧ ¬hits R (F ∪ η ω) o T} ≤ b := by
  let R := fun x y => dist (center x) (center y) ≤ radius x + radius y
  have hs : ∀ x y, R x y → R y x := by
    intro x y h
    simpa only [R, dist_comm (center y), add_comm (radius y)] using h
  have hR : IsClosed {p : X × X | R p.1 p.2} :=
    isClosed_le ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      ((hr.comp continuous_fst).add (hr.comp continuous_snd))
  apply (poisson_failure_mul hX μ ν η hm hv hs hR hF ho (hF.subset hA) hT b hb).trans
  exact mul_le_of_le_one_right hb0 measureReal_le_one

end StatMech.Boolean
