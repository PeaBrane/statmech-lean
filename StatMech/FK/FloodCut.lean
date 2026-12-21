module

public import StatMech.FK.CutConnectivity
public import StatMech.FK.SquareStar
public import StatMech.FK.SquareSize
public import StatMech.FK.SquareDuality
public import StatMech.Potts.DualFlood

/-! The exterior reveals a wired boundary. Retain the one complementary
component containing the protected point to avoid spurious interior holes. -/

@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.DualFlood

variable {F E : Type*} [Fintype E] (D : Network F E) (S : Set F) (L : Finset E)

omit [Fintype E] in
theorem subset_reach : S ⊆ reach D S L := fun x hx ↦ ⟨x, hx, rfl⟩

theorem reach_connected (hS : D.ConnectedOn S) : D.ConnectedOn (reach D S L) := by
  let A := D.inducedBonds (reach D S L)
  have link (x : F) (hx : x ∈ S) (y : F) (h : D.Linked L x y) : D.Linked A x y := by
    have sub : {z | D.Linked L x z} ⊆ reach D S L := fun _ hz ↦ ⟨x, hx, hz⟩
    exact D.linked_mono _ (D.inducedBonds_mono sub) (D.component_connected L x x rfl y h)
  rintro x ⟨i, hi, hx⟩ y ⟨j, hj, hy⟩
  have h := D.linked_mono _ (D.inducedBonds_mono (subset_reach D S L)) (hS i hi j hj)
  exact Eq.trans (Eq.symm (link i hi x hx)) (Eq.trans h (link j hj y hy))

end StatMech.DualFlood

namespace StatMech.ThreeState.SquareBox
open Network DualFlood

variable {m : ℕ} {S : Set (Face m)}

def starCut (S : Set (Face m)) (h : (starBoundary S).Nonempty) : (net m).WiredCut where
  edges := starInside S
  inside := {v | starFull S v}
  anchor := (net m).src h.choose
  anchor_out hv := star_not_inside_of_boundary h.choose_spec (star_inside_of_full hv (.inl rfl))
  exterior _ he := ⟨fun hx ↦ he (star_inside_of_full hx (.inl rfl)),
    fun hx ↦ he (star_inside_of_full hx (.inr rfl))⟩

private theorem boundary_link {b c : Edge m}
    (hs : (dualNet m).ConnectedOn S) (ht : (dualNet m).ConnectedOn Sᶜ)
    (hb : b ∈ starBoundary S) (hc : c ∈ starBoundary S) :
    (net m).Linked (starBoundary S) ((net m).src b) ((net m).src c) :=
  (net m).rim_linked (dualNet m) (cycles_eq_cuts m) hs ht hb hc

private theorem boundary_to_anchor {c e : Edge m} {v : Vertex m}
    (hs : (dualNet m).ConnectedOn S) (ht : (dualNet m).ConnectedOn Sᶜ)
    (hc : c ∈ starBoundary S) (he : e ∈ starInside S)
    (inc : (net m).src e = v ∨ (net m).dst e = v) (hv : ¬ starFull S v) :
    (net m).Linked (starBoundary S) v ((net m).src c) := by
  obtain ⟨b, hb, hvb⟩ := star_boundary_of_not_full he hv inc
  have hl := boundary_link hs ht hb hc
  rcases hvb with rfl | rfl
  · exact hl
  exact Eq.trans (Eq.symm ((net m).edge_linked (starBoundary S) hb)) hl

theorem starCut_wired (h : (starBoundary S).Nonempty)
    (hs : (dualNet m).ConnectedOn S) (ht : (dualNet m).ConnectedOn Sᶜ)
    {A : Finset (Edge m)} (ha : starBoundary S ⊆ A) : (starCut S h).Wired A := by
  let _ : DecidableEq (Edge m) := Classical.typeDecidableEq _
  have sub : starBoundary S ⊆ A \ starInside S :=
    fun _ hb ↦ mem_sdiff.mpr ⟨ha hb, star_not_inside_of_boundary hb⟩
  intro e he
  change e ∈ starInside S at he
  exact ⟨fun hv ↦ (net m).linked_mono _ sub (boundary_to_anchor hs ht h.choose_spec he (.inl rfl) hv),
    fun hv ↦ (net m).linked_mono _ sub (boundary_to_anchor hs ht h.choose_spec he (.inr rfl) hv)⟩

/-- Only values on successful histories are used. On all other inputs the
rule may safely return a cut with empty interior. -/
def floodCut (p : Face m) (B : Set (Face m)) : (net m).WiredCut :=
  let U := (dualNet m).hole B p
  let _ : Decidable (starBoundary U).Nonempty := Classical.propDecidable _
  if h : (starBoundary U).Nonempty then starCut U h
  else ⟨∅, ∅, ⟨(0, 0), by simp [box]⟩, by simp, by simp⟩

theorem floodCut_spec {p : Face m} {B : Set (Face m)} (ho : none ∈ B)
    (hb : (dualNet m).ConnectedOn B) (hp : p ∉ B) :
    let U := (dualNet m).hole B p
    (floodCut p B).edges = starInside U ∧
    (floodCut p B).inside = {x | starFull U x} ∧
    (floodCut p B).Wired (interface (dualNet m) B) := by
  let U := (dualNet m).hole B p
  have h : (starBoundary U).Nonempty :=
    (dualNet m).rim_nonempty dual_connected ((dualNet m).mem_hole B p)
      (fun hx ↦ (dualNet m).hole_subset_compl B p hp hx ho)
  simp only [floodCut, h, dite_true, U]
  refine ⟨rfl, rfl, starCut_wired h ((dualNet m).hole_connected B p hp)
    ((dualNet m).hole_compl_connected B p hp dual_connected ho (hb none ho)) ?_⟩
  intro e he
  exact mem_filter.mpr ⟨mem_univ _, (dualNet m).hole_across B p hp (mem_starBoundary.mp he)⟩

end StatMech.ThreeState.SquareBox
