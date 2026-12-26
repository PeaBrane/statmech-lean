module

public import StatMech.FK.Tiles.DiamondNet

/-!
# Wiring the exterior of an induced checker annulus

The interior vertices keep their coordinates. The vertex boundary and all vertices
outside the window map to the wired vertex. All annulus bonds remain available for sampling.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Tiles.DiamondCover
open ThreeState.SquareBox

/-- Wiring the boundary of the annulus collapses any frozen open edges disjoint from
its bonds, while preserving the full induced network up to edge orientation. -/
theorem Window.residual {n : ℕ} {V F : Type} [DecidableEq F] {G : Network V F}
    {f : ↥(annulus n) → V} {g : RingBond n → F} (h : Window G n f g) (B : Finset F)
    (hB : Disjoint B (univ.image g)) :
    ∃ π, Occupation.ResidualMap G ((netOn (annulus n)).wireSet (boundary n)) univ B g π := by
  let wire (z : ↥(annulus n)) : Option {z // z ∉ boundary n} :=
    if hz : z ∈ boundary n then none else some ⟨z, hz⟩
  let π := Function.extend f wire (fun _ ↦ none)
  have onChart (z) : π (f z) = wire z := h.vertices.extend_apply wire _ z
  refine ⟨π, h.edges.injOn, ?_, ?_⟩
  · intro b hb
    have outside (x : V) (hx : G.src b = x ∨ G.dst b = x) : π x = none := by
      by_cases hxf : x ∈ Set.range f
      · obtain ⟨z, rfl⟩ := hxf
        have hz : z ∈ boundary n := by
          by_contra hi
          obtain ⟨e, he⟩ := h.inside z hi b hx
          exact disjoint_left.mp hB hb (mem_image.mpr ⟨e, mem_univ _, he⟩)
        simp only [onChart, wire, dite_eq_left hz]
      exact Function.extend_apply' wire (fun _ ↦ none) x hxf
    exact (outside _ (.inl rfl)).trans (outside _ (.inr rfl)).symm
  · intro e _
    right
    rw [(h.ends e).1, (h.ends e).2, onChart, onChart]
    exact ⟨rfl, rfl⟩

end StatMech.Tiles.DiamondCover
