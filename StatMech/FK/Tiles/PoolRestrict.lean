module

public import StatMech.FK.Tiles.TermPool

/-!
# Restricting the possible summands of a stencil

The default choice has coefficient one, also in every reflected copy. Extending an
exterior assignment by zero therefore gives a parent term with the same coefficient.
The same finite pool works even when the retained boxes vary with the period.
-/

@[expose] public section
noncomputable section
open Filter Finset Classical
namespace StatMech.Tiles
open Diagram

/-- The first choice at either end of the mixed stencil has coefficient one. -/
theorem TorusStencil.initial_unitDefault (t : TorusStencil) (lam : ℝ) (G : ℝ → ℝ)
    (T R : Flag t.M → ℝ) : (t.initial lam G T R).UnitDefault := by
  intro i
  cases i
  · rfl
  · exact pow_zero Complex.I

namespace Diagram.BoxFrame.UnitDefault
variable {M : ℕ} {p : BoxFrame M}

private theorem mirror (h : p.UnitDefault) (i : p.ι) : starRingEnd ℂ (p.boxes.coeff i 0) = 1 :=
  (congrArg (starRingEnd ℂ) (h i)).trans (map_one _)

/-- Both children of an axis cut retain the unit default in each copy. -/
theorem child (h : p.UnitDefault) (s : BoxFrame.Seam M) (right : Bool) :
    (p.child s right).UnitDefault := by
  cases right <;> rintro (i | i)
  · exact h i.val
  · exact h.mirror i.val
  · exact h i.val
  · exact h.mirror i.val

/-- The diagonal norm has the same unit default for every choice of tags. -/
theorem bandSide (h : p.UnitDefault) (k : ZMod M) (s : Bool) (xs : List (FeatureLog M)) :
    (p.bandSide k s xs).UnitDefault := by
  rintro (i | i)
  · exact h i.val
  · exact h.mirror i.val

private theorem mem_restrict (h : p.UnitDefault) (S : p.ι → Prop) {z : ℂ × Diagram M}
    (hz : z ∈ (p.boxes.restrict S).terms) : z ∈ p.terms := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
  apply p.perm.mem_iff.mpr
  refine List.mem_map.mpr ⟨p.boxes.extend S x, by simp, Prod.ext ?_ rfl⟩
  refine prod_congr_set {i | S i} _ _ ?_ ?_
  · intro i hi
    change S i at hi
    simp [Boxes.extend, hi, Boxes.restrict]
  · intro i hi
    change ¬S i at hi
    simp [Boxes.extend, hi, h i]

end Diagram.BoxFrame.UnitDefault

namespace PlaneTrace

/-- A restriction can reuse the original candidates and the original length bound,
even when the retained set depends on the torus. -/
def TermPool.restrict {L : ℕ → ℕ} {p : ∀ j, BoxFrame (L j)}
    (h : TermPool (fun j ↦ (p j).terms)) (hu : ∀ j, (p j).UnitDefault)
    (S : ∀ j, (p j).ι → Prop) : TermPool (fun j ↦ ((p j).boxes.restrict (S j)).terms) where
  ι := h.ι
  coeff := h.coeff
  term := h.term
  ports := h.ports
  fixed := h.fixed
  bound := h.bound
  size := by
    filter_upwards [h.size] with j hj
    rw [(p j).perm.length_eq] at hj
    simpa only [Boxes.assignments, Boxes.terms, List.length_map] using
      ((p j).boxes.assignments_restrict_le (S j)).trans hj
  cover := by
    filter_upwards [h.cover] with j hj z hz
    exact hj z ((hu j).mem_restrict (S j) hz)

end PlaneTrace
end StatMech.Tiles
