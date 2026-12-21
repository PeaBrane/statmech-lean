module

public import StatMech.Potts.FreeLaw

/-!
# Arm probabilities under the free lattice law

Both events use integer lattice coordinates. Their outer target is the complement of an open
disk, so a path reaching the circle itself suffices. In the ball event we first take the box
large enough to contain every possible starting site, including for paths of length zero.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory

namespace StatMech.ThreeState.SquareBox
open Network SpinExhaustion

/-- The origin connects to the complement of the open disk of lattice radius `R`. -/
def planeArm (R : ℝ) : Set BondSpace :=
  {ω | ∃ y : ℤ × ℤ, R ≤ ‖squarePoint 0 y‖ ∧ (openGraph squareLattice ω).Reachable (0, 0) y}

theorem isOpen_planeArm (R : ℝ) : IsOpen (planeArm R) := by
  apply isOpen_iff_eventually.mpr
  rintro ω ⟨y, hy, h⟩
  filter_upwards [(isOpen_reachable squareLattice (0, 0) y).eventually_mem h] with η hη
  exact ⟨y, hy, hη⟩

theorem isUpperSet_planeArm (R : ℝ) : IsUpperSet (planeArm R) := by
  rintro ω η hle ⟨y, hy, h⟩
  exact ⟨y, hy, isUpperSet_reachable squareLattice (0, 0) y hle h⟩

theorem euclideanArm_eq (R : ℝ) :
    euclideanArm R = (freeLaw : Measure BondSpace).real (planeArm R) := by
  apply tendsto_nhds_unique (euclideanArm_tendsto R)
  refine (freeLaw_event _ (isOpen_planeArm R) (isUpperSet_planeArm R)).congr' ?_
  filter_upwards with m
  rw [boxLaw_event _ _ (isOpen_planeArm R).measurableSet, euclideanArmBox]
  apply congrArg ((unscaled 0 m).event 0)
  funext A
  apply propext
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨z, rfl, hz⟩ := (global_reachable_iff m A (armOrigin m) y).mp h
    exact ⟨z, hy, hz⟩
  rintro ⟨z, hz, h⟩
  exact ⟨z.val, hz, (global_reachable m A (armOrigin m) z).mpr h⟩

/-- An arm from the open disk of physical radius `r` to the complement of the unit disk. -/
def planeBallArm (k : ℕ) (r : ℝ) : Set BondSpace :=
  {ω | ∃ x y : ℤ × ℤ, ‖squarePoint 0 x‖ < (k + 1 : ℝ) * r ∧
    (k + 1 : ℝ) ≤ ‖squarePoint 0 y‖ ∧ (openGraph squareLattice ω).Reachable x y}

theorem isOpen_planeBallArm (k : ℕ) (r : ℝ) : IsOpen (planeBallArm k r) := by
  apply isOpen_iff_eventually.mpr
  rintro ω ⟨x, y, hx, hy, h⟩
  filter_upwards [(isOpen_reachable squareLattice x y).eventually_mem h] with η hη
  exact ⟨x, y, hx, hy, hη⟩

theorem isUpperSet_planeBallArm (k : ℕ) (r : ℝ) : IsUpperSet (planeBallArm k r) := by
  rintro ω η hle ⟨x, y, hx, hy, h⟩
  exact ⟨x, y, hx, hy, isUpperSet_reachable squareLattice x y hle h⟩

private theorem eventually_disk_subset_box (R : ℝ) :
    ∀ᶠ m in atTop, ∀ x : ℤ × ℤ, ‖squarePoint 0 x‖ < R → x ∈ box m := by
  obtain ⟨n, hn⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop n] with m hm
  intro x hx
  apply box_mono hm
  have h₁ : |(x.1 : ℝ)| ≤ (n : ℝ) := by
    simpa [squarePoint] using (Complex.abs_re_le_norm _).trans (hx.trans hn).le
  have h₂ : |(x.2 : ℝ)| ≤ (n : ℝ) := by
    simpa [squarePoint] using (Complex.abs_im_le_norm _).trans (hx.trans hn).le
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  exact_mod_cast And.intro (abs_le.mp h₁) (abs_le.mp h₂)

theorem ballArm_eq (k : ℕ) (r : ℝ) :
    ballArm k r = (freeLaw : Measure BondSpace).real (planeBallArm k r) := by
  apply tendsto_nhds_unique (ballArm_tendsto k r)
  refine (freeLaw_event _ (isOpen_planeBallArm k r) (isUpperSet_planeBallArm k r)).congr' ?_
  filter_upwards [eventually_disk_subset_box ((k + 1 : ℝ) * r)] with m hm
  rw [boxLaw_event _ _ (isOpen_planeBallArm k r).measurableSet, ballArmBox]
  apply congrArg ((unscaled 0 m).event 0)
  funext A
  apply propext
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    obtain ⟨z, rfl, hz⟩ := (global_reachable_iff m A ⟨x, hm x hx⟩ y).mp h
    exact ⟨⟨x, hm x hx⟩, z, hx, hy, hz⟩
  rintro ⟨x, y, hx, hy, h⟩
  exact ⟨x.val, y.val, hx, hy, (global_reachable m A x y).mpr h⟩

end StatMech.ThreeState.SquareBox
