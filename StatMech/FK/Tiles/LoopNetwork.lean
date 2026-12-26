module

public import StatMech.FK.Tiles.Caps
public import StatMech.FK.DualWeight

/-!
# The network carried by capped loops

Choose a reference smoothing at each tile. Its loops are the vertices of a network.
A tile is the edge between the two loops using its two arcs. These can be the same loop.
Opening edges amounts to wiring all four ports at the corresponding tiles.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)

/-- Loops at a reference smoothing, as sets of flags. -/
abbrev Loop := ↥(univ.image (D.loopOf cap σ))

/-- The vertex visited by a flag. -/
def port (f : Flag M) : D.Loop cap σ :=
  ⟨D.loopOf cap σ f, mem_image_of_mem _ (mem_univ _)⟩

theorem port_surjective : Function.Surjective (D.port cap σ) := by
  rintro ⟨S, hS⟩
  obtain ⟨f, _, rfl⟩ := mem_image.mp hS
  exact ⟨f, rfl⟩

/-- The two opposite ports represent the two local arcs in either smoothing. -/
def network : Network (D.Loop cap σ) (Tile M) :=
  ⟨fun t ↦ D.port cap σ (t, 0), fun t ↦ D.port cap σ (t, 2)⟩

theorem count_empty_network : (D.network cap σ).count ∅ = D.loops cap σ := by
  rw [Network.count_empty, Fintype.card_coe, loops_eq]

/-- Reverse the smoothing exactly on the open tiles. -/
def switched (A : Finset (Tile M)) (t : Tile M) : Bool := if t ∈ A then !σ t else σ t

variable {D cap σ} {f g : Flag M}

omit [NeZero M] in
theorem capLink_symm (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    (h : D.CapLink cap σ f g) : D.CapLink cap σ g f := by
  rcases h with h | ⟨hf, rfl⟩
  · exact .inl (link_symm hw h)
  · exact .inr ⟨(hc.wall f hf).1, (hc.wall f hf).2.1.symm⟩

theorem port_eq_iff (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap) :
    D.port cap σ f = D.port cap σ g ↔ g ∈ D.loopOf cap σ f := by
  rw [Subtype.ext_iff]
  change D.loopOf cap σ f = D.loopOf cap σ g ↔ _
  constructor
  · intro h
    rw [h]
    exact mem_loopOf_self
  intro h
  have hfg := mem_loopOf.mp h
  clear h
  have hgf : Relation.ReflTransGen (D.CapLink cap σ) g f := by
    induction hfg with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.head (capLink_symm hw hc hxy)
  ext x
  rw [mem_loopOf, mem_loopOf]
  exact ⟨hgf.trans, hfg.trans⟩

theorem port_eq (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    (h : D.CapLink cap σ f g) : D.port cap σ f = D.port cap σ g :=
  (port_eq_iff hw hc).mpr (mem_loopOf.mpr (.single h))

theorem port_pass (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    (σ : Tile M → Bool) (f : Flag M) :
    D.port cap σ f = D.port cap σ (pass σ f) :=
  port_eq hw hc (.inl (link_pass σ f))

end StatMech.Tiles.Diagram
