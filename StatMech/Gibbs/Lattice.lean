module

public import StatMech.Gibbs.Existence
public import Mathlib.Topology.Instances.Int
public import Mathlib.Algebra.Group.Prod

/-! Finite displacement sets on a countable lattice. A bond is specified by its
starting site and an allowed displacement. Couplings may depend on both. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory
namespace StatMech.Gibbs

variable {ι S : Type*} [AddCommGroup ι] [DecidableEq ι] (D : Finset ι)

/-- Directed representatives count each physical bond once when D uses one
of the two orientations. Both incoming and outgoing terms meet a site. -/
def pairInteraction (score : ι → ↥D → S → S → ℝ) : Interaction ι S (ι × ↥D) where
  support e := {e.1, e.1 + e.2.val}
  incident i := univ.image (fun d : ↥D => (i, d)) ∪
    univ.image (fun d : ↥D => (i - d.val, d))
  mem_incident := by
    rintro i ⟨j, d⟩
    simp [sub_eq_iff_eq_add]
  score e x := score e.1 e.2 (x ⟨e.1, by simp⟩) (x ⟨e.1 + e.2.val, by simp⟩)

def ising (J : ι → ↥D → ℝ) : Interaction ι Bool (ι × ↥D) :=
  pairInteraction D (fun i d x y => if x = y then J i d else -J i d)

def potts (q : ℕ) (J : ι → ↥D → ℝ) : Interaction ι (Fin (q+1)) (ι × ↥D) :=
  pairInteraction D (fun i d x y => if x = y then J i d else 0)

/-- Existence for finite-range Ising interactions with arbitrary signed couplings. -/
theorem ising_exists [Countable ι] (J : ι → ↥D → ℝ) (β : ℝ) :
    ∃ μ : ProbabilityMeasure (ι → Bool), (ising D J).IsDLR β μ :=
  (ising D J).exists_dlr β

/-- Existence for every positive number of colors, including inhomogeneous couplings. -/
theorem potts_exists [Countable ι] (q : ℕ) (J : ι → ↥D → ℝ) (β : ℝ) :
    ∃ μ : ProbabilityMeasure (ι → Fin (q+1)), (potts D q J).IsDLR β μ :=
  (potts D q J).exists_dlr β

def square : Finset (ℤ × ℤ) := {(1, 0), (0, 1)}

/-- The nearest-neighbor three-state model on the full square lattice. -/
theorem square_three_state_exists (β : ℝ) :
    ∃ μ : ProbabilityMeasure ((ℤ × ℤ) → Fin 3),
      (potts square 2 (fun _ _ => 1)).IsDLR β μ :=
  potts_exists square 2 _ β

end StatMech.Gibbs
