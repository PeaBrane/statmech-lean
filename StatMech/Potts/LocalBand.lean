module

public import StatMech.Potts.SquareFlood

/-!
# Transfer a free square band to the local law

Both face labels of a band edge are at most the outer radius. The edge therefore
misses the closed exterior of the low law whenever the enclosing square fits.
Holley's inequality then transfers a free band separation to a successful flood.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood Reveal

variable {m k r : ℕ} {v R : ℝ}

/-- Every band bond has two faces in the outer square, including on the last layer. -/
theorem bandEdges_disjoint_beyond_sq (hr : r ≤ m) (hR : 0 < R)
    (hb : 2 * (r : ℝ)^2 ≤ R^2) :
    Disjoint (bandEdges (dualNet m) (faceLayer m) k r) (beyond R m) := by
  let S := {x | faceLayer m x ≤ r}
  have hs : Disjoint S (exteriorSeeds r m) :=
    Set.disjoint_left.mpr fun x hx he ↦ (faceLayer_out hr x he).not_ge hx
  refine (starInside_disjoint_beyond_sq hs hR hb).mono_left ?_
  intro e he
  have h := (mem_filter.mp he).2.2
  have step := faceLayer_step m e
  apply mem_starInside.mpr
  change faceLayer m ((dualNet m).src e) ≤ r ∧ faceLayer m ((dualNet m).dst e) ≤ r
  omega

namespace Band
variable (B : Band m v)

/-- The low law dominates the free law on every subset of its allowed edges. -/
theorem shutLaw_holley_low {F : Finset (Edge m)} (hd : Disjoint F (beyond (4*v) m)) :
    Holley (shutLaw Fᶜ) B.low := by
  have h : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  have ho : OrderedHistories (shutEdges Fᶜ) (shutEdges (beyond (4*v) m)) := by
    intro A D ha hd'
    have haF : A ⊆ F := disjoint_compl_right_iff.mp (disjoint_iff_inter_eq_empty.mpr ha)
    constructor
    · exact disjoint_iff_inter_eq_empty.mp
        ((disjoint_iff_inter_eq_empty.mpr ha).mono_left inter_subset_left)
    change (A ∪ D) ∩ beyond (4*v) m = ∅
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hd.mono_left haF), empty_union]
    exact hd'
  exact h.under ho (shut_pos _) B.free

/-- Explicitly closing the far edges leaves every low probability unchanged. -/
theorem low_restrict (P : Finset (Edge m) → Prop) :
    event B.low (fun A ↦ P (A \ beyond (4*v) m)) = event B.low P := by
  rw [low, condition_event, condition_event]
  refine congrArg (fun K ↦ event (squareFK m) K / event (squareFK m) _) ?_
  funext A
  apply propext
  refine and_congr_right fun ha ↦ ?_
  rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr ha)]

/-- A band separating levels `k` and `r` suffices for every protected radius up to `k`. -/
theorem localFlood_le_of_le {u : ℝ} (hu : u ≤ (k : ℝ)) (hk : k ≤ r) (hr : r ≤ m)
    (hb : 2 * (r : ℝ)^2 ≤ (4*v)^2) :
    event (shutLaw (bandEdges (dualNet m) (faceLayer m) k r)ᶜ)
        (bandEvent (dualNet m) (faceLayer m) k r) ≤
      event B.low (squareFlood u r m).success := by
  have hd := bandEdges_disjoint_beyond_sq (k := k) hr (mul_pos (by norm_num) B.pos) hb
  refine ((B.shutLaw_holley_low hd).event_le (bandEvent_mono _ _ k r)).trans ?_
  apply B.low.expect_mono
  intro A
  by_cases ha : bandEvent (dualNet m) (faceLayer m) k r A
  · have hs : (squareFlood u r m).success A :=
      success_of_band (dualNet m) (faceLayer m) (exteriorSeeds r m) (protectedFaces u m)
        (fun x hx ↦ (faceLayer_out hr x hx).le) (faceLayer_protected hu (hk.trans hr)) ha
    simp [ha, hs]
  rw [ite_eq_right ha]
  split <;> norm_num

theorem localFlood_le (hk : k ≤ r) (hr : r ≤ m) (hb : 2 * (r : ℝ)^2 ≤ (4*v)^2) :
    event (shutLaw (bandEdges (dualNet m) (faceLayer m) k r)ᶜ)
        (bandEvent (dualNet m) (faceLayer m) k r) ≤
      event B.low (squareFlood (k : ℝ) r m).success :=
  B.localFlood_le_of_le le_rfl hk hr hb

theorem localFlood_restrict_le (hk : k ≤ r) (hr : r ≤ m) (hb : 2 * (r : ℝ)^2 ≤ (4*v)^2) :
    event (shutLaw (bandEdges (dualNet m) (faceLayer m) k r)ᶜ)
        (bandEvent (dualNet m) (faceLayer m) k r) ≤
      event B.low (fun A ↦ (squareFlood (k : ℝ) r m).success (A \ beyond (4*v) m)) := by
  rw [B.low_restrict]
  exact B.localFlood_le hk hr hb

end Band
end StatMech.ThreeState.SquareBox.Increasing
