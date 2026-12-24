module

public import StatMech.Percolation.HalfSpace.Labels

/-!
# The graph of the open edges

A configuration `ω : H.edgeSet → Bool` of open and closed edges is a labelling of the edges in the
sense of the previous file: the ends of an edge are its two sites, and the label is `true` if the
edge is open.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph StatMech.CMR.BK

namespace StatMech.HalfSpace

variable {V : Type*} {H : SimpleGraph V}

/-- The graph of the open edges. -/
def openGraph (ω : H.edgeSet → Bool) : SimpleGraph V where
  Adj x y := ∃ h : H.Adj x y, ω ⟨s(x, y), h⟩ = true
  symm := ⟨fun x y ⟨h, ho⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using ho⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

variable [DecidableEq V]

/-- The two sites of an edge. -/
def edgeEnds (H : SimpleGraph V) (e : H.edgeSet) : Finset V := (e : Sym2 V).toFinset

theorem mem_edgeEnds {e : H.edgeSet} {x : V} : x ∈ edgeEnds H e ↔ x ∈ (e : Sym2 V) :=
  Sym2.mem_toFinset

theorem edgeEnds_injective : Function.Injective (edgeEnds H) := fun e e' h ↦
  Subtype.ext (Sym2.ext fun x ↦ by rw [← mem_edgeEnds, ← mem_edgeEnds, h])

theorem edgeEnds_nonempty (e : H.edgeSet) : (edgeEnds H e).Nonempty :=
  ⟨_, mem_edgeEnds.mpr (Sym2.out_fst_mem _)⟩

theorem finite_mem_edgeEnds [H.LocallyFinite] (x : V) : {e | x ∈ edgeEnds H e}.Finite := by
  have hf : ((fun y ↦ s(x, y)) '' H.neighborSet x).Finite := (Set.toFinite _).image _
  refine Set.Finite.of_finite_image (hf.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp (mem_edgeEnds.mp he)
  exact ⟨y, H.mem_edgeSet.mp (hy ▸ e.2), hy.symm⟩

theorem openGraph_eq (ω : H.edgeSet → Bool) :
    openGraph ω = labelGraph H (edgeEnds H) true ω := by
  ext x y
  constructor
  · rintro ⟨h, ho⟩
    refine ⟨h, fun e he ↦ ?_⟩
    suffices hs : e = ⟨s(x, y), h⟩ from hs ▸ ho
    obtain ⟨e, he'⟩ := e
    induction e with
    | _ u v =>
      have hne : u ≠ v := (H.mem_edgeSet.mp he').ne
      have hu := he (mem_edgeEnds.mpr (Sym2.mem_mk_left u v))
      have hv := he (mem_edgeEnds.mpr (Sym2.mem_mk_right u v))
      rw [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Subtype.ext Sym2.eq_swap
      · exact absurd rfl hne
  · refine fun h ↦ ⟨h.1, h.2 _ fun z hz ↦ ?_⟩
    rcases Sym2.mem_iff.mp (mem_edgeEnds.mp hz) with rfl | rfl <;> simp

end StatMech.HalfSpace
