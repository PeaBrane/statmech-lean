module

public import StatMech.Percolation.InfiniteCuts.FoldCount
public import StatMech.Percolation.InfiniteCuts.ScaleEvent

/-!
# Infinite cuts of the integer lattice

An infinite cut of `ℤ^d` consists of the edges between a set `A` and its complement, both connected,
when there are infinitely many of them. A random set `X` marks an edge of the cut if the end in `A`
lies in `X` and the other end does not. Let `κ_d` be the constant of the cut count. If any `m`
given edges are all marked with probability at most `exp (-(κ_d + c) m)`, where `c > 0`, then almost
surely no infinite cut has all its edges marked.

* `ncard_sides_le`: at most `2^ℓ exp (κ_d m)` sets in a cube have a given part in the outer layer,
  with `ℓ` boundary edges there, `m` boundary edges in all, and each point joined to the outer layer
  on its side.
* `ae_no_infinite_cut`: almost surely there is no infinite cut with all edges marked.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open StatMech.CMR.Torus (grid)
namespace StatMech.CutCount

variable {d : ℕ}

/-- **Infinite cuts.** Let `d ≥ 2`, `c > 0`, and let `X` be a random subset of `ℤ^d`. Suppose that
for every finite set `L` of oriented edges, on distinct underlying edges, the probability that all
tails lie in `X` and all heads outside `X` is at most `exp (-(κ_d + c) |L|)`. Then almost surely
there is no infinite cut, between two connected sides `A` and `Aᶜ`, whose edges all lead from a
point of `X` in `A` to a point outside `X` in `Aᶜ`. -/
theorem ae_no_infinite_cut (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Set (Fin d → ℤ))
    (hX : ∀ L : Finset ((Fin d → ℤ) × (Fin d → ℤ)), (∀ p ∈ L, (grid d).Adj p.1 p.2) →
      (∀ p ∈ L, p.swap ∉ L) → μ {ω | ∀ p ∈ L, p.1 ∈ X ω ∧ p.2 ∉ X ω} ≤
        ENNReal.ofReal (exp (-((slope d + c) * #L)))) :
    ∀ᵐ ω ∂μ, ¬ ∃ A : Set (Fin d → ℤ), ((grid d).induce A).Connected ∧
      ((grid d).induce Aᶜ).Connected ∧ (boundary (grid d) A).Infinite ∧
        ∀ x ∈ A, ∀ y ∉ A, (grid d).Adj x y → x ∈ X ω ∧ y ∉ X ω :=
  ae_no_infinite_cut_of hd (fun _ hn B m ↦ ncard_sides_le hd hn B m) hc μ X hX

end StatMech.CutCount
