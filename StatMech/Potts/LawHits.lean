module

public import StatMech.Potts.FreeLaw

/-!
# Ball hits under the infinite-volume free FK law

At fixed mesh all admissible marks fit in one sufficiently large box. The connecting
walks may travel farther, so the plane event is evaluated by convergence on open upper sets.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory

namespace StatMech.ThreeState.SquareBox
open Network SpinExhaustion

private theorem eventually_contains_ball (p : ℤ × ℤ) (R : ℝ) :
    ∀ᶠ m in atTop, ∀ x : ℤ × ℤ, ‖squarePoint 0 x - squarePoint 0 p‖ < R → x ∈ box m := by
  obtain ⟨r, hr⟩ := exists_nat_gt (R + ‖squarePoint 0 p‖)
  filter_upwards [eventually_ge_atTop r] with m hm x hx
  have h : ‖squarePoint 0 x‖ ≤ (m : ℝ) := by
    have hlt := sub_lt_iff_lt_add.mp ((norm_sub_norm_le _ _).trans_lt hx)
    exact (hlt.trans hr).le.trans (Nat.cast_le.mpr hm)
  have coord (a : ℤ) (ha : |(a : ℝ)| ≤ (m : ℝ)) : -(m : ℤ) ≤ a ∧ a ≤ m :=
    abs_le.mp (by exact_mod_cast ha)
  rw [box, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨coord _ (by simpa [squarePoint] using (Complex.abs_re_le_norm _).trans h),
    coord _ (by simpa [squarePoint] using (Complex.abs_im_le_norm _).trans h)⟩

variable (k : ℕ) {n : ℕ} (B : Setoid (Fin n)) (p : Fin n → ℤ × ℤ) (s : Fin n → ℝ)

/-- Choose one lattice site per open ball. Sites may coincide and blocks may share a cluster. -/
def planeBallHit : Set BondSpace :=
  {ω | ∃ x : Fin n → ℤ × ℤ,
    (∀ i, ‖squarePoint 0 (x i) - squarePoint 0 (p i)‖ < (k + 1 : ℝ) * s i) ∧
    ω ∈ planeConnects B x}

theorem isOpen_planeBallHit : IsOpen (planeBallHit k B p s) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro ω ⟨x, hx, hω⟩
  exact ⟨planeConnects B x, fun _ h ↦ ⟨x, hx, h⟩, isOpen_connections squareLattice B x, hω⟩

theorem isUpperSet_planeBallHit : IsUpperSet (planeBallHit k B p s) := by
  rintro ω η hle ⟨x, hx, hω⟩
  exact ⟨x, hx, isUpperSet_connections squareLattice B x hle hω⟩

/-- The exhaustion probability of simultaneous hits is the probability under `freeLaw`. -/
theorem ballHit_eq :
    ballHit k B p s = (freeLaw : Measure BondSpace).real (planeBallHit k B p s) := by
  apply tendsto_nhds_unique (ballHit_tendsto k B p s)
  have ho := isOpen_planeBallHit k B p s
  refine (freeLaw_event _ ho (isUpperSet_planeBallHit k B p s)).congr' ?_
  filter_upwards [eventually_all.mpr fun i ↦
    eventually_contains_ball (p i) ((k + 1 : ℝ) * s i)] with m hm
  rw [boxLaw_event _ _ ho.measurableSet]
  have he : (fun A : Finset (Edge m) ↦ globalBonds m A ∈ planeBallHit k B p s) =
      ballHitEvent k B p s m := by
    funext A
    apply propext
    constructor
    · rintro ⟨x, hx, h⟩
      let y : Fin n → Vertex m := fun i ↦ ⟨x i, hm i _ (hx i)⟩
      exact ⟨y, hx, fun i j hij ↦ (global_reachable m A (y i) (y j)).mp (h i j hij)⟩
    rintro ⟨x, hx, h⟩
    exact ⟨fun i ↦ (x i).val, hx, fun i j hij ↦
      (global_reachable m A (x i) (x j)).mpr (h i j hij)⟩
  exact congrArg (fun P : Finset (Edge m) → Prop ↦ (unscaled 0 m).event 0 P) he

end StatMech.ThreeState.SquareBox
