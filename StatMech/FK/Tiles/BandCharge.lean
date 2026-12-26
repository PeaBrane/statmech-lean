module

public import StatMech.FK.Tiles.BandEdges
public import StatMech.FK.Tiles.BandInterior
import Mathlib.Tactic.FinCases

/-!
# Charges at a diagonal join

The two summands of a squared exterior norm can have different strings and marked
steps. At each corner the joined charge is the difference of two retained fluxes.
The cut fixes its vertices, but the other seam of the torus need not do so.
We keep the flux condition at both seams explicit.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} {k : ZMod M} {lower : Bool} {D E C : Diagram M}

/-- Glue the retained string of one summand to the reflected string of another. -/
def bandString (k : ZMod M) (lower : Bool) (D E : Diagram M) (f : Flag M) : ℝ :=
  if bandEdge k lower f then D.string f else E.string (diagFlag k f)

/-- The same edge choice for marked steps, with conjugation and arrow reversal. -/
def bandSource (k : ZMod M) (lower : Bool) (D E : Diagram M) (f : Flag M) :
    Option (Bool × ℝ) :=
  if bandEdge k lower f then D.source f
  else (E.source (diagFlag k f)).map fun s ↦ (!s.1, -s.2)

/-- A norm child with walls from a reference term, strings and steps from the
two summands, and new baseline tags off the walls. -/
def bandChild (k : ZMod M) (lower : Bool) (P D E : Diagram M) (t : Flag M → ℝ) : Diagram M :=
  (P.copyWalls k (bandHalf k lower)
    { P with string := bandString k lower D E, source := bandSource k lower D E }).retag t

/-- Outgoing angle on just the incident edges retained by the cut. -/
def bandFlux (k : ZMod M) (lower : Bool) (D : Diagram M) (v : Tile M) : ℝ :=
  ∑ a, if bandEdge k lower (sideAt v a) then D.string (sideAt v a) else 0

theorem bandString_opp (k : ZMod M) (lower : Bool)
    (hd : ∀ f, D.string (opp f) = -D.string f) (he : ∀ f, E.string (opp f) = -E.string f)
    (f : Flag M) : bandString k lower D E (opp f) = -bandString k lower D E f := by
  simp only [bandString, bandEdge_opp, (BankReflection.diagonal k).swap, hd, he]
  split <;> rfl

theorem bandSource_opp (k : ZMod M) (lower : Bool)
    (hd : ∀ f, D.source (opp f) = D.source f) (he : ∀ f, E.source (opp f) = E.source f)
    (f : Flag M) : bandSource k lower D E (opp f) = bandSource k lower D E f := by
  simp only [bandSource, bandEdge_opp, (BankReflection.diagonal k).swap, hd, he]

/-- Wall agreement on a half extends to both flags of every retained edge. -/
theorem WallSide.patch_bandEdge (h : WallSide k D C (bandHalf k lower))
    (ho : ∀ f, D.wall (opp f) = D.wall f) {f : Flag M} (hf : bandEdge k lower f) :
    C.wall f = D.wall f ∧ C.wall (diagFlag k f) = D.wall f := by
  rcases hf with hf | hf
  · exact h.patch f hf
  · simpa only [(BankReflection.diagonal k).swap, h.wall_opp ho, ho] using h.patch (opp f) hf

variable [NeZero M]

private def reflectedDirs : Equiv.Perm (Fin 4) :=
  Function.Involutive.toPerm ![1, 0, 3, 2] (by intro a; fin_cases a <;> rfl)

/-- At either seam the two retained fluxes must match at reflected corners. -/
def BandFluxMatch (k : ZMod M) (lower : Bool) (D E : Diagram M) : Prop :=
  ∀ v, (bandHeight k lower v).val = 0 ∨ 2 * (bandHeight k lower v).val = M →
    bandFlux k lower D v = bandFlux k lower E (diagCorner k v)

/-- Common strings along the cut and vacancy at the opposite seam suffice.
Only the retained directions at each vertex matter. -/
theorem BandFluxMatch.of_seams
    (near : ∀ v, (bandHeight k lower v).val = 0 → ∀ a, bandEdge k lower (sideAt v a) →
      D.string (sideAt v a) = E.string (sideAt v a))
    (far : ∀ v, 2 * (bandHeight k lower v).val = M → ∀ a, bandEdge k lower (sideAt v a) →
      D.string (sideAt v a) = 0 ∧ E.string (sideAt v a) = 0) :
    BandFluxMatch k lower D E := by
  rintro v (hv | hv)
  · have he : v.2 - v.1 = k := by
      rw [ZMod.val_eq_zero] at hv
      cases lower <;> simp [bandHeight, sub_eq_zero] at hv
      · exact hv
      · exact hv.symm
    have fix : diagCorner k v = v := by
      rw [← he]
      apply Prod.ext <;> dsimp [diagCorner] <;> ring
    rw [fix]
    refine sum_congr rfl fun a _ ↦ ?_
    split
    · exact near v hv a ‹_›
    · rfl
  · have hv' : 2 * (bandHeight k lower (diagCorner k v)).val = M := by
      have h₀ : bandHeight k lower v ≠ 0 :=
        ZMod.val_pos.mp (by have := NeZero.pos M; omega)
      rw [bandHeight_diagCorner, ZMod.neg_val, ite_eq_right h₀]
      omega
    have hd : bandFlux k lower D v = 0 := by
      apply sum_eq_zero
      intro a _
      split
      · exact (far v hv a ‹_›).1
      · rfl
    rw [hd]
    symm
    apply sum_eq_zero
    intro a _
    split
    · exact (far _ hv' a ‹_›).2
    · rfl

variable (hM : 4 ≤ M) (hev : Even M)
include hM hev

/-- On a retained edge, both strings are read in the parent's flag convention. -/
theorem bandString_patch {f : Flag M} (hf : bandEdge k lower f) :
    bandString k lower D E f = D.string f ∧
      bandString k lower D E (diagFlag k f) = E.string f := by
  simp [bandString, bandEdge_diagFlag hM hev, hf, diagFlag_involutive k f]

/-- Exact charge, even at a seam. The sign comes from reversing the flag of an
outgoing edge under reflection. -/
theorem charge_bandString (hc : C.string = bandString k lower D E)
    (ho : ∀ f, E.string (opp f) = -E.string f) (v : Tile M) :
    C.charge v = bandFlux k lower D v - bandFlux k lower E (diagCorner k v) := by
  have hr : bandFlux k lower E (diagCorner k v) =
      ∑ a, if bandEdge k lower (diagFlag k (opp (sideAt v a)))
        then E.string (diagFlag k (opp (sideAt v a))) else 0 := by
    simp only [bandFlux, sideAt_diagCorner]
    exact Equiv.sum_comp reflectedDirs fun a ↦
      if bandEdge k lower (diagFlag k (opp (sideAt v a)))
        then E.string (diagFlag k (opp (sideAt v a))) else 0
  rw [hr, bandFlux, ← sum_sub_distrib, charge, hc]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h : bandEdge k lower (sideAt v a) <;>
    simp [bandString, (BankReflection.diagonal k).swap, ho, bandEdge_opp,
      bandEdge_diagFlag hM hev, h]

/-- A seam charge vanishes by matching flux alone, without wall or source hypotheses. -/
theorem BandFluxMatch.charge_seam (h : BandFluxMatch k lower D E)
    (hc : C.string = bandString k lower D E) (ho : ∀ f, E.string (opp f) = -E.string f)
    {v : Tile M} (hv : (bandHeight k lower v).val = 0 ∨ 2 * (bandHeight k lower v).val = M) :
    C.charge v = 0 := by
  rw [charge_bandString hM hev hc ho, h v hv, sub_self]

private theorem bandEdge_at {v : Tile M} (hv : bandHalf k lower (v, 0)) (a : Fin 4) :
    bandEdge k lower (sideAt v a) :=
  (bandEdge_sideAt hM hev k lower v a (ne_of_gt hv.1) (ne_of_lt hv.2)).mpr hv

/-- At each retained corner the charge is unchanged. The other summand contributes
its negative at the reflected corner. -/
theorem charge_bandString_pair (hc : C.string = bandString k lower D E)
    (ho : ∀ f, E.string (opp f) = -E.string f) {v : Tile M} (hv : bandHalf k lower (v, 0)) :
    C.charge v = D.charge v ∧ C.charge (diagCorner k v) = -E.charge v := by
  have patch (a : Fin 4) : C.string (diagFlag k (opp (sideAt v a))) =
      E.string (opp (sideAt v a)) := by
    rw [hc]
    exact (bandString_patch hM hev ((bandEdge_opp _ _ _).mpr (bandEdge_at hM hev hv a))).2
  constructor
  · rw [charge, hc]
    exact sum_congr rfl fun a _ ↦ (bandString_patch hM hev (bandEdge_at hM hev hv a)).1
  · simp only [charge, sideAt_diagCorner, patch, ho, sum_neg_distrib, neg_inj]
    exact Equiv.sum_comp reflectedDirs fun a ↦ E.string (sideAt v a)

/-- Local conditions for gluing two summands. The free-side test uses the outgoing
flags at both corners, which accounts for the opposite flag on the reflected side. -/
structure BandJoin (k : ZMod M) (lower : Bool) (D E C : Diagram M) : Prop where
  string : C.string = bandString k lower D E
  opposite : ∀ f, E.string (opp f) = -E.string f
  flux : BandFluxMatch k lower D E
  free : ∀ f, bandEdge k lower f →
    ((C.wall f = false ∧ C.source f = none) ↔ (D.wall f = false ∧ D.source f = none)) ∧
    ((C.wall (diagFlag k (opp f)) = false ∧ C.source (diagFlag k (opp f)) = none) ↔
      (E.wall f = false ∧ E.source f = none))

private theorem BandJoin.of_edge_copies
    (walls : ∀ f, bandEdge k lower f → C.wall f = D.wall f ∧ C.wall (diagFlag k f) = E.wall f)
    (we : ∀ f, E.wall (opp f) = E.wall f) (se : ∀ f, E.source (opp f) = E.source f)
    (ho : ∀ f, E.string (opp f) = -E.string f) (hc : C.string = bandString k lower D E)
    (hs : C.source = bandSource k lower D E) (hm : BandFluxMatch k lower D E) :
    BandJoin k lower D E C := by
  refine ⟨hc, ho, hm, fun f hf ↦ ?_⟩
  have hf' := (bandEdge_opp k lower f).mpr hf
  constructor
  · rw [(walls _ hf).1, hs, bandSource, ite_eq_left hf]
  · rw [(walls _ hf').2, we, hs, bandSource]
    simp [bandEdge_diagFlag hM hev, hf', diagFlag_involutive k _, se]

/-- The local free-side test follows from the two wall copies and the marked-step
gluing law. The opposite-flag identities all concern the parents. -/
theorem BandJoin.of_copies (hd : WallSide k D C (bandHalf k lower))
    (he : WallSide k E C (bandHalf k lower)) (wd : ∀ f, D.wall (opp f) = D.wall f)
    (we : ∀ f, E.wall (opp f) = E.wall f) (se : ∀ f, E.source (opp f) = E.source f)
    (ho : ∀ f, E.string (opp f) = -E.string f) (hc : C.string = bandString k lower D E)
    (hs : C.source = bandSource k lower D E) (hm : BandFluxMatch k lower D E) :
    BandJoin k lower D E C := by
  exact of_edge_copies hM hev
    (fun _ hf ↦ ⟨(hd.patch_bandEdge wd hf).1, (he.patch_bandEdge we hf).2⟩) we se ho hc hs hm

/-- Construct the join on a common wall array. Its off-wall tags can be chosen
independently of the two summands and do not affect the charged corners. -/
theorem bandChild_join {P : Diagram M} (hw : WallRegion k P (bandHalf k lower))
    (wp : ∀ f, P.wall (opp f) = P.wall f) (hd : D.wall = P.wall) (he : E.wall = P.wall)
    (se : ∀ f, E.source (opp f) = E.source f) (ho : ∀ f, E.string (opp f) = -E.string f)
    (hm : BandFluxMatch k lower D E) (t : Flag M → ℝ) :
    BandJoin k lower D E (bandChild k lower P D E t) := by
  refine BandJoin.of_edge_copies hM hev ?_ (by rw [he]; exact wp) se ho rfl rfl hm
  intro f hf
  rw [hd, he]
  exact (hw.copies P).patch_bandEdge wp hf

/-- Membership in the point set is copied in both directions at a retained corner. -/
theorem BandJoin.point_pair (h : BandJoin k lower D E C) {v : Tile M}
    (hv : bandHalf k lower (v, 0)) :
    (C.Point v ↔ D.Point v) ∧ (C.Point (diagCorner k v) ↔ E.Point v) := by
  obtain ⟨hd, he⟩ := charge_bandString_pair hM hev h.string h.opposite hv
  constructor
  · rw [Point, Point, hd]
    exact and_congr Iff.rfl (forall_congr' fun a ↦ (h.free _ (bandEdge_at hM hev hv a)).1)
  · rw [Point, Point, he, neg_ne_zero]
    apply and_congr Iff.rfl
    refine Iff.trans ?_ (reflectedDirs.surjective.forall (p := fun a ↦
      E.wall (sideAt v a) = false ∧ E.source (sideAt v a) = none)).symm
    refine forall_congr' fun a ↦ ?_
    rw [sideAt_diagCorner]
    exact (h.free _ (bandEdge_at hM hev hv (reflectedDirs a))).2

/-- Matching flux rules out charges, hence also distant points, on either seam. -/
theorem BandJoin.charge_seam (h : BandJoin k lower D E C) {v : Tile M}
    (hv : (bandHeight k lower v).val = 0 ∨ 2 * (bandHeight k lower v).val = M) :
    C.charge v = 0 :=
  h.flux.charge_seam hM hev h.string h.opposite hv

/-- The complete point set of a diagonal join is the union of the retained points
of the first parent and the reflections of the retained points of the second. -/
theorem BandJoin.point_iff (h : BandJoin k lower D E C) (v : Tile M) :
    C.Point v ↔ (bandHalf k lower (v, 0) ∧ D.Point v) ∨
      (bandHalf k lower (diagCorner k v, 0) ∧ E.Point (diagCorner k v)) := by
  constructor
  · intro hp
    by_cases hv : bandHalf k lower (v, 0)
    · exact .inl ⟨hv, (h.point_pair hM hev hv).1.mp hp⟩
    have h₀ := fun hz ↦ hp.1 (h.charge_seam hM hev (.inl hz))
    have h₁ := fun hz ↦ hp.1 (h.charge_seam hM hev (.inr hz))
    have hu := (bandHalf_diagCorner k lower v h₀ h₁).mpr hv
    exact .inr ⟨hu, (h.point_pair hM hev hu).2.mp (by rwa [diagCorner_involutive k v])⟩
  · rintro (⟨hv, hp⟩ | ⟨hv, hp⟩)
    · exact (h.point_pair hM hev hv).1.mpr hp
    · simpa only [diagCorner_involutive k v] using (h.point_pair hM hev hv).2.mpr hp

/-- The coverage clause of `BandStrings` for any set containing both retained point sets. -/
theorem BandJoin.points_cover (h : BandJoin k lower D E C) {V : Finset (Tile M)}
    (hd : ∀ v, D.Point v → bandHalf k lower (v, 0) → v ∈ V)
    (he : ∀ v, E.Point v → bandHalf k lower (v, 0) → v ∈ V) :
    ∀ v, C.Point v → v ∈ V ∨ diagCorner k v ∈ V := by
  intro v hv
  exact ((h.point_iff hM hev v).mp hv).imp (fun p ↦ hd _ p.2 p.1) (fun p ↦ he _ p.2 p.1)

/-- A mixed norm supplies the full string data for a reference term `P`. Both parents
must retain exactly `V`, but string agreement with `P` is needed only at points and stems. -/
theorem BandJoin.bandStrings {P : Diagram M} {V : Finset (Tile M)}
    (h : BandJoin k lower D E C) (hm : BandMargins k lower P V)
    (ho : ∀ f, P.wall (opp f) = P.wall f)
    (hw : C.wall = (P.copyWalls k (bandHalf k lower) C).wall)
    (hd : ∀ v, v ∈ V ↔ D.Point v ∧ bandHalf k lower (v, 0))
    (he : ∀ v, v ∈ V ↔ E.Point v ∧ bandHalf k lower (v, 0))
    (agree : ∀ f, ((∃ v ∈ V, ∃ a, f = sideAt v a) ∨
      (∃ g, P.Mark g ∧ bandHalf k lower g ∧ f = stem g)) →
      D.string f = P.string f ∧ E.string (opp f) = P.string (opp f)) :
    BandStrings k P C (bandHalf k lower) V := by
  refine BandStrings.of_bandParents hm ho hw ?_ ?_ agree (h.points_cover hM hev
    (fun v hp hv ↦ (hd v).mpr ⟨hp, hv⟩) (fun v hp hv ↦ (he v).mpr ⟨hp, hv⟩))
  · intro v hv a
    obtain ⟨pd, half⟩ := (hd v).mp hv
    have pe := ((he v).mp hv).1
    obtain ⟨fd, fe⟩ := h.free _ (bandEdge_at hM hev half a)
    exact ⟨(fd.mpr (pd.2 a)).2, (fe.mpr (pe.2 a)).2⟩
  · intro f hf
    rw [h.string]
    exact bandString_patch hM hev hf

end StatMech.Tiles.Diagram
