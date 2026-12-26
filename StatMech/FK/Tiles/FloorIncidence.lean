module

public import StatMech.FK.Tiles.BankChart

/-!
# Local incidence at a marked bank

The port shared by the wire need not be local. Removing its incidences
from the path test leaves exactly the two incident upper tiles to check.
-/

@[expose] public section
noncomputable section
open Classical
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover

variable {M r : ℕ} [NeZero M] {D : Diagram M} {he : Even M}
  {f : Flag M} {cap : Flag M → Flag M}

/-- Every floor corner outside the common wire has local incidence. -/
theorem Floor.incident (h : Floor D cap he f r) {p : ℤ × ℤ}
    (hp : Core r (parity he f) p) (hy : p.2 = 0)
    (hz : vertex D cap he f p ≠ hub D cap he f) :
    Incident (D.network cap (checker he 0)) f (parity he f) r (vertex D cap he f) p := by
  obtain ⟨j, y⟩ := p
  change y = 0 at hy
  subst y
  have hj := (max_lt_iff.mp hp.2.2).1
  change |j| < 2 * (r : ℤ) at hj
  have bound := abs_lt.mp hj
  have hh := (h j hj hp.1).resolve_left hz
  intro e hv
  have loc : e = place f (j - 1, 0) ∨ e = place f (j, 0) := by
    rcases hv with h₁ | h₂
    · exact hh (e, 0) h₁
    · exact hh (e, 2) h₂
  rcases loc with h₁ | h₂
  · have flip : ¬ Primal (parity he f) (j - 1, 0) := by
      have h₀ := hp.1
      simp only [Primal, add_zero] at h₀ ⊢
      omega
    refine ⟨(j - 1, 0), ?_, h₁, .inr (by simp [east, flip])⟩
    simp only [Strip]
    omega
  · refine ⟨(j, 0), ?_, h₂, .inl (by simp [west, hp.1])⟩
    simp only [Strip]
    omega

end StatMech.Tiles.BankChart
