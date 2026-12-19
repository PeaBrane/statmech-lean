module

public import StatMech.CMR.Coalescence.Lattice
public import StatMech.CMR.Existence
public import StatMech.CMR.TorusStationary

/-!
# Infinite blue clusters in the fair ±1 Edwards–Anderson model

We take weak limits of the overlap and blue graph on periodic tori. The sign
law is uniform and the two replicas are independent at fixed disorder.
The dimension and inverse temperature below are sufficient, not sharp.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
namespace StatMech.CMR.Torus
open Canonical BK

variable {d : ℕ} {β : ℝ} {μ : ProbabilityMeasure (Config (Fin d → ℤ))}

/-- Arbitrary subsequential thermodynamic limit, allowing any diverging periods. -/
def PeriodicLimit (d : ℕ) (β : ℝ) (μ : ProbabilityMeasure (Config (Fin d → ℤ))) : Prop :=
  ∃ (hβ : 0 ≤ β) (N : ℕ → ℕ), Tendsto N atTop atTop ∧
    Tendsto (fun n => law (volume d (N n + 1)) (grid d) β hβ) atTop (𝓝 μ)

theorem exists_periodicLimit (d : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ μ, PeriodicLimit d β μ := by
  obtain ⟨ν, φ, hφ, hν⟩ := subsequence (grid d) β hβ (fun n => volume d (n + 1))
  exact ⟨ν, hβ, φ, hφ.tendsto_atTop, hν⟩

namespace PeriodicLimit

theorem toLocalLimit (h : PeriodicLimit d β μ) :
    Nonempty (LocalLimit (grid d) β (2*d) (μ : Measure (Config (Fin d → ℤ))) q b) := by
  obtain ⟨hβ, N, hN, hμ⟩ := h
  exact ⟨Canonical.localLimit (grid d) β hβ (fun n => volume d (N n + 1)) hμ
    (Eventually.of_forall fun _ => bounded d _)
    (fun K => hN.eventually (eventually_faithful K))⟩

theorem stationary (h : PeriodicLimit d β μ) (t : Fin d → ℤ) :
    MeasurePreserving (shift t) (μ : Measure (Config (Fin d → ℤ))) (μ : Measure (Config (Fin d → ℤ))) := by
  obtain ⟨_, N, _, hμ⟩ := h
  exact stationary_of_tendsto N hμ t

/-- Uniqueness within each sign in every dimension. -/
theorem unique (h : PeriodicLimit d β μ) (hβ : 0 < β) :
    ∀ᵐ ω ∂(μ : Measure (Config (Fin d → ℤ))), ∀ s, AtMostOne (colourGraph (b ω) (q ω) s) :=
  h.toLocalLimit.some.ae_unique_blue hβ measurable_q measurable_b h.stationary q_shift b_shift

/-- A strictly positive lower bound for either label at any given vertex. -/
theorem percolation (h : PeriodicLimit d β μ) (hβ : 0 < β) (hd : 16 ≤ d)
    (hp : 2 / (8 * ((d / 16 : ℕ) : ℝ)) ≤ blueFloor β (2*d))
    (o : Fin d → ℤ) (s : Bool) :
    labelFloor β (2*d) / 2 ≤
      (μ : Measure (Config (Fin d → ℤ))).real {ω | q ω o = s ∧ InfiniteAt (b ω) o} :=
  h.toLocalLimit.some.root_percolation hβ hd hp measurable_q measurable_b o s

/-- The finite-volume criterion implies exactly one infinite component of each
overlap label and exactly two infinite components in total. -/
theorem exactly_two_of_floor (h : PeriodicLimit d β μ) (hβ : 0 < β) (hd : 16 ≤ d)
    (hp : 2 / (8 * ((d / 16 : ℕ) : ℝ)) ≤ blueFloor β (2*d)) :
    ∀ᵐ ω ∂(μ : Measure (Config (Fin d → ℤ))), ExactlyOneEach (b ω) (q ω) ∧ Nat.card (InfiniteComponents (b ω)) = 2 :=
  h.toLocalLimit.some.ae_exactly_two_blue hβ measurable_q measurable_b h.stationary q_shift b_shift
    (h.toLocalLimit.some.ae_both_blue hβ hd hp measurable_q measurable_b)

/-- At β = 6/d, all periodic limits in dimension d ≥ 768 percolate in both signs
and the overlap label classifies their infinite blue components. -/
theorem exactly_two (h : PeriodicLimit d (6 / d) μ) (hd : 768 ≤ d) :
    ∀ᵐ ω ∂(μ : Measure (Config (Fin d → ℤ))), ExactlyOneEach (b ω) (q ω) ∧ Nat.card (InfiniteComponents (b ω)) = 2 := by
  have hd' : 0 < d := by omega
  exact h.exactly_two_of_floor (by positivity) (by omega) (sharp_walk_le_blueFloor d hd)

end PeriodicLimit

/-- A periodic limit with exactly two infinite clusters exists. -/
theorem exists_exactly_two (d : ℕ) (hd : 768 ≤ d) :
    ∃ μ, PeriodicLimit d (6 / d) μ ∧
      ∀ᵐ ω ∂(μ : Measure (Config (Fin d → ℤ))), ExactlyOneEach (b ω) (q ω) ∧ Nat.card (InfiniteComponents (b ω)) = 2 := by
  have hd' : 0 < d := by omega
  obtain ⟨μ, hμ⟩ := exists_periodicLimit d (6 / d) (by positivity)
  exact ⟨μ, hμ, hμ.exactly_two hd⟩

end StatMech.CMR.Torus
