module

public import StatMech.FK.Tiles.PoolProducts
public import StatMech.FK.Tiles.PoolRestrict

/-!
# Sequences of frames obtained by the same cuts at fixed mesh

The history fixes the integer seams and which side to keep. No constancy
of the set of retained boxes, exterior enumeration or accounting tags is
required. Unit coefficients at the default choices allow zero extension
at every stage. Thus all products at the end come from finite pools.
-/

@[expose] public section
noncomputable section
open Filter Classical
namespace StatMech.Tiles.PlaneTrace
open Diagram

variable {L : ℕ → ℕ} {p q : ∀ j, BoxFrame (L j)} {N : ∀ j, Comb (L j)}

/-- A finite sequence of cuts with fixed integer coordinates. Each step
uses the actual child frame, including the choice of periodic half. -/
inductive Drawn (p : ∀ j, BoxFrame (L j)) : (∀ j, BoxFrame (L j)) → Prop
  | root : Drawn p p
  | axis {q : ∀ j, BoxFrame (L j)} (h : Drawn p q) (a low : Bool) (c : ℤ) (right : Bool) :
    Drawn p (fun j ↦ (q j).child (a, Seam.key (L j) low c) right)
  | band {q : ∀ j, BoxFrame (L j)} (h : Drawn p q) (c : ℤ) (s : Bool) (tags : ∀ j, List (FeatureLog (L j))) :
    Drawn p (fun j ↦ (q j).bandSide c s (tags j))

theorem Drawn.unit (d : Drawn p q) (hu : ∀ j, (p j).UnitDefault) :
    ∀ j, (q j).UnitDefault := by
  induction d with
  | root => exact hu
  | axis _ _ _ _ _ ih => exact fun j ↦ (ih j).child _ _
  | band _ _ _ _ ih => exact fun j ↦ (ih j).bandSide _ _ _

variable [∀ j, NeZero (L j)] (hg : Tendsto L atTop atTop) (he : ∀ j, Even (L j))

include hg he in
/-- The root pool controls all descendants. No separate fixed sum of exterior
terms is needed at any intermediate cut. -/
theorem Drawn.pool (d : Drawn p q) (hu : ∀ j, (p j).UnitDefault)
    (h : TermPool (fun j ↦ (p j).terms)) : Nonempty (TermPool (fun j ↦ (q j).terms)) := by
  induction d with
  | root => exact ⟨h⟩
  | @axis q d a low c right ih =>
    obtain ⟨s⟩ := ih
    let R := fun j ↦ (q j).boxes.inside a (Seam.key (L j) low c)
    cases right
    · exact ⟨(s.restrict (p := q) (d.unit hu) R).axisLeft hg he a low c⟩
    · refine ⟨?_⟩
      convert (s.restrict (p := q) (d.unit hu) (fun j i ↦ ¬ R j i)).axisRight hg he a low c using 1
      funext j
      simp only [BoxFrame.child, ite_true, R]
      congr!
  | @band q d c b tags ih =>
    obtain ⟨s⟩ := ih
    exact ⟨TermPool.bandExterior hg he q c b tags
      (s.restrict (p := q) (d.unit hu) (fun j i ↦ bandHalf c b ((q j).boxes.center i, 0)))⟩

/-- Changing the enumeration or finitely many initial volumes is harmless. -/
def TermPool.reorder {Q : ∀ j, Comb (L j)} (h : TermPool Q)
    (perm : ∀ᶠ j in atTop, (N j).Perm (Q j)) : TermPool N where
  ι := h.ι
  coeff := h.coeff
  term := h.term
  ports := h.ports
  fixed := h.fixed
  bound := h.bound
  size := by
    filter_upwards [h.size, perm] with j hj hp
    exact hp.length_eq.trans_le hj
  cover := by
    filter_upwards [h.cover, perm] with j hj hp z hz
    exact hj z (hp.mem_iff.mp hz)

/-- Realization up to enumeration on a tail, using the same history on
the entire tail. An unused or exactly empty node may instead be zero. -/
def OnTree (p : ∀ j, BoxFrame (L j)) (N : ∀ j, Comb (L j)) : Prop :=
  (∀ᶠ j in atTop, N j = []) ∨ ∃ q, Drawn p q ∧ ∀ᶠ j in atTop, (N j).Perm (q j).terms

include hg he in
theorem OnTree.pool (d : OnTree p N) (hu : ∀ j, (p j).UnitDefault)
    (h : TermPool (fun j ↦ (p j).terms)) : Nonempty (TermPool N) := by
  rcases d with empty | ⟨q, draw, perm⟩
  · exact ⟨{ ι := Empty, coeff := Empty.elim, term := Empty.elim,
             ports := Empty.elim, fixed := fun i ↦ i.elim, bound := 0,
             size := empty.mono fun j hj ↦ by simp [hj],
             cover := empty.mono fun j hj ↦ by simp [hj] }⟩
  obtain ⟨s⟩ := draw.pool hg he hu h
  exact ⟨s.reorder perm⟩

end StatMech.Tiles.PlaneTrace
