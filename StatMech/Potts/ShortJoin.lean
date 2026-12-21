module

public import StatMech.Potts.DyadicFlood
public import StatMech.Potts.LocalJoin
import StatMech.Potts.FloodCylinders
import Mathlib.Tactic.Ring

/-!
# Joining square floods by an arm to the right side

A vertex inside the outer cut has its northeast cell strictly to the left of the
right side of the square. An arm reaching that side already crosses the cut.
-/

@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood Network Reveal

variable {m n r : ℕ} {u v R δ : ℝ}

/-- An arm from the inner disc to or beyond the right side of the outer square. -/
def shortArm (n m : ℕ) (A : Finset (Edge m)) : Prop :=
  ∃ x y : Vertex m, x ∈ disc ((n/2 : ℕ) : ℝ) m ∧ (shellRadius (2*n) : ℤ) ≤ y.val.1 ∧
    (net m).Linked A x y

theorem shortArm_mono (n m : ℕ) : Monotone (shortArm n m) := by
  rintro A _ h ⟨x, y, hx, hy, hxy⟩
  exact ⟨x, y, hx, hy, (net m).linked_mono A h hxy⟩

/-- Each interior vertex of a successful cut has its northeast cell in the square. -/
theorem squareFlood_cut_cells {A : Finset (Edge m)} (hv : 0 < v) (hR : 0 < R)
    (hr : 2 * (r : ℝ)^2 ≤ R^2) (ha : (squareFlood v r m).success A) :
    ∃ C : (net m).WiredCut, disc v m ⊆ C.inside ∧ C.inside ⊆ disc R m ∧
      (∀ x ∈ C.inside, x.val ∈ cells r) ∧ C.Wired A := by
  let _ : DecidableEq (Edge m) := Classical.typeDecidableEq _
  let B := reach (dualNet m) (exteriorSeeds r m) (univ \ A)
  let p := faceAt m (0, 0)
  have hd : Disjoint B (protectedFaces v m) := (success_iff _ _ _ A).mp ha
  have h := squareFlood_geometry hv hR hr _ hd
  have sub : exteriorSeeds r m ⊆ B := subset_reach _ _ _
  have hp : p ∉ B := Set.disjoint_right.mp hd (origin_mem_protectedFaces m hv)
  have hi := (floodCut_spec (sub (none_mem_exteriorSeeds r m))
    (reach_connected _ _ _ (exteriorSeeds_connected r m)) hp).2.1
  have hs : Disjoint ((dualNet m).hole B p) (exteriorSeeds r m) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ (dualNet m).hole_subset_compl B p hp hx (sub hy)
  have ho : interface (dualNet m) B ⊆ A :=
    interface_subset_of_reach_eq (dualNet m) (exteriorSeeds r m) rfl
  refine ⟨floodCut p B, h.1, h.2.1, ?_,
    WiredCut.wired_of_exterior_subset h.2.2.2.1 (fun _ he _ ↦ ho he)⟩
  rw [hi]
  exact fun _ hx ↦ mem_cells_of_avoids_seeds hs hx.1

/-- Two successful floods and an arm ending at the outer square give local gluing. -/
theorem Band.joinedBands_of_shortArm (B : Band m (n : ℝ)) (hu : 0 < u)
    (hp : u ≤ ((n/2 : ℕ) : ℝ)) (hd : 0 < δ)
    (hl : δ ≤ event B.low (squareFlood ((n/2 : ℕ) : ℝ) (shellRadius (n/2)) m).success)
    (hh : δ ≤ event B.low (squareFlood ((2*n : ℕ) : ℝ) (shellRadius (2*n)) m).success)
    (ha : δ ≤ event B.low (shortArm n m)) :
    δ^3 ≤ event B.low (joinedBands u n m) := by
  have hv := B.pos
  have hp' : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
  have hr := (shellRadius_sq (n/2)).trans ((sq_le_sq₀ (by positivity) hv.le).mpr hp')
  have hs : 2 * (shellRadius (2*n) : ℝ)^2 ≤ (4*(n : ℝ))^2 := by
    apply (shellRadius_sq _).trans
    push_cast
    exact le_of_eq (by ring)
  rw [pow_succ, sq]
  refine (mul_le_mul (mul_le_mul hl hh hd.le (hd.le.trans hl)) ha hd.le
    (mul_nonneg (hd.le.trans hl) (hd.le.trans hh))).trans ?_
  apply B.low_product_le (success_mono _ _ _) (success_mono _ _ _) (shortArm_mono n m)
  rintro A shut h₁ h₂ ⟨x, y, hx, hy, hxy⟩
  obtain ⟨C, hi, ho, hw⟩ := squareFlood_cut (hu.trans_le hp) hv hr h₁
  obtain ⟨D, hi', ho', hc, hw'⟩ :=
    squareFlood_cut_cells (by push_cast; positivity) (by positivity) hs h₂
  have hlocal : A \ beyond (4*n) m = A :=
    Finset.sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr shut)
  push_cast at hi'
  refine joinedBands_of_wired C D (fun _ h ↦ hi (lt_of_lt_of_le h hp)) ho hi' ho' ?_ ?_ ?_
  · rwa [hlocal]
  · rwa [hlocal]
  rw [hlocal]
  refine ⟨x, hi hx, y, ?_, hxy⟩
  intro h
  exact hy.not_gt (mem_Ico.mp (mem_product.mp (hc y h)).1).2

end StatMech.ThreeState.SquareBox.Increasing
