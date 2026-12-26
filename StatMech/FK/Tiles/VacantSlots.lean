module

public import StatMech.FK.Tiles.Checker
import Mathlib.Tactic.FinCases

/-!
# Checkerboard loops at vacant corners

The four sides at a vacant corner and their opposites are closed under every loop step
in the smoothing of that corner's colour. The colour distinguishes the two ends of a side.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {r : ℕ} {cap : Flag M → Flag M}

omit [NeZero M] in
private theorem pass_at_corner (h : Even M) (v : Tile M) (a : Fin 4) :
    pass (checker h (colour h (sideAt v a))) (sideAt v a) = opp (sideAt v (a + 3)) := by
  rw [pass_checker]
  obtain ⟨x, y⟩ := v
  fin_cases a <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [sideAt, dir, opp, move, sub_eq_add_neg]

omit [NeZero M] in
private theorem corner_colour (h : Even M) (v : Tile M) (a : Fin 4) :
    colour h (sideAt v a) = colour h (sideAt v 0) := by
  have step (i : Fin 4) : colour h (sideAt v i) = colour h (sideAt v (i + 3)) := by
    have e := congrArg (colour h) (pass_at_corner h v i)
    rwa [colour_pass, colour_opp, add_left_inj] at e
  fin_cases a
  · rfl
  · exact step 1
  · exact (step 2).trans (step 1)
  · exact (step 0).symm

private def AtCorner (v : Tile M) (f : Flag M) : Prop :=
  ∃ a, f = sideAt v a ∨ f = opp (sideAt v a)

private theorem wall_at_vacant (hD : D.Regular r) {v : Tile M} (hv : v ∈ D.vacant)
    {f : Flag M} (hf : AtCorner v f) : D.wall f = false := by
  have hw := (mem_filter.mp hv).2
  obtain ⟨a, rfl | rfl⟩ := hf
  · exact hw a
  · rw [hD.wall_opp, hw]

private theorem vacant_orbit (hD : D.Regular r) {v : Tile M} (hv : v ∈ D.vacant)
    {f : Flag M} (hf : f ∈ (D.slot hD.even cap (sideAt v 0)).2) : AtCorner v f := by
  let σ := checker hD.even (colour hD.even (sideAt v 0))
  have turn (a : Fin 4) : pass σ (sideAt v a) = opp (sideAt v (a + 3)) := by
    simpa only [σ, corner_colour hD.even v a] using pass_at_corner hD.even v a
  change f ∈ D.loopOf cap σ (sideAt v 0) at hf
  rw [mem_loopOf] at hf
  induction hf with
  | refl => exact ⟨0, .inl rfl⟩
  | @tail g f _ link ih =>
    rcases link with (e | ⟨-, rfl⟩) | ⟨hw, -⟩
    · change f = pass σ g at e
      subst f
      obtain ⟨a, rfl | rfl⟩ := ih
      · exact ⟨a + 3, .inr (turn a)⟩
      · have e := turn (a + 1)
        have back : ∀ i : Fin 4, i + 1 + 3 = i := by decide
        rw [back] at e
        exact ⟨a + 1, .inl (by rw [← e, pass_pass])⟩
    · obtain ⟨a, rfl | rfl⟩ := ih
      · exact ⟨a, .inr rfl⟩
      · exact ⟨a, .inl (opp_opp _)⟩
    · rw [wall_at_vacant hD hv ih] at hw
      contradiction

/-- Vacant corners give distinct labelled loops, all disjoint from the wall. -/
theorem vacant_slots (hD : D.Regular r) (hc : D.Caps cap) :
    Set.InjOn (fun v ↦ D.slot hD.even cap (sideAt v 0)) (D.vacant : Set (Tile M)) ∧
    ∀ v ∈ D.vacant, ∀ f ∈ (D.slot hD.even cap (sideAt v 0)).2, D.wall f = false := by
  refine ⟨?_, fun _ hv _ hf ↦ wall_at_vacant hD hv (vacant_orbit hD hv hf)⟩
  intro v hv w _ e
  dsimp only at e
  have c : colour hD.even (sideAt v 0) = colour hD.even (sideAt w 0) := congrArg Prod.fst e
  have same := congrArg Prod.snd e
  simp only [slot, ← c] at same
  have hw : sideAt w 0 ∈ (D.slot hD.even cap (sideAt v 0)).2 :=
    (port_eq_iff hD.wall_opp hc).mp (Subtype.ext same)
  obtain ⟨a, eq | eq⟩ := vacant_orbit hD hv hw
  · exact (sideAt_inj.mp eq).1.symm
  · rw [eq, colour_opp, corner_colour hD.even v a] at c
    exact (colour_ne hD.even _ c.symm).elim

end StatMech.Tiles.Diagram
