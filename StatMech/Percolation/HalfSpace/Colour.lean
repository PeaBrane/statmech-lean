module

public import StatMech.Percolation.HalfSpace.Uniqueness

/-!
# At most one infinite cluster of one colour in the half-space

A random colouring of the sites of `ℤ^k × ℕ`, `k ≥ 1`, whose law is invariant under horizontal
translations only. If every site can have the colour `a` with conditional probability at least
`δ > 0`, given all other sites, then there is almost surely at most one infinite cluster of the
colour `a`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function
open StatMech.CMR.BK
open scoped ENNReal
namespace StatMech.HalfSpace

/-- **Uniqueness for one colour.** A random colouring of the sites. The conditional probability that
a site has the colour `a`, given all other sites, is at least `δ > 0`. Then there is almost surely
at most one infinite cluster of the colour `a`. -/
theorem ae_atMostOne_colour {k : ℕ} (hk : 0 < k) {K : Type*} [MeasurableSpace K]
    [MeasurableSingletonClass K] {μ : Measure (Site k → K)} [IsProbabilityMeasure μ]
    (hinv : ∀ v, MeasurePreserving (fun c x ↦ c (translate v x)) μ μ) (a : K)
    {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hins : ∀ x A, MeasurableSet A → (∀ c b, update c x b ∈ A ↔ c ∈ A) →
      δ * μ A ≤ μ (A ∩ {c | c x = a})) :
    ∀ᵐ c ∂μ, AtMostOne (colourGraph (lattice k) c a) := by
  obtain ⟨D, C, hcut, hcard, hdisj, hexh, hC⟩ := exists_cuts k Set.infinite_univ
  exact ae_atMostOne_colour_of_cuts hk (steps_lattice k).layered (preconnected_lattice k)
    (steps_lattice k).connectedInside_layer (fun v _ _ ↦ (translate v).map_adj_iff) hinv
    (fun x A hA hx hμ ↦ (ENNReal.mul_pos hδ.ne' hμ.ne').trans_le (hins x A hA hx)) hcut hcard hdisj
    hexh hC fun ε hε ↦ ⟨δ * ε, ENNReal.mul_pos hδ.ne' hε.ne', fun _ _ x _ A hA hx hμ ↦
      (mul_le_mul_right hμ δ).trans (hins x A hA hx)⟩

end StatMech.HalfSpace
