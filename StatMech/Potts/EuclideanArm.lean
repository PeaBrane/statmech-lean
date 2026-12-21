module

public import StatMech.Potts.ConnectionVolume
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The Euclidean one-arm probability in the free square exhaustion

In lattice units, the target in T6 §1 is the complement of the open Euclidean ball.
At each fixed real radius the free FK probabilities increase to a limit. A connection
to the axis site `(k + 1, 0)` gives a positive lower bound at radius `k + 1`.
-/
@[expose] public section
noncomputable section
open Classical Filter Topology

namespace StatMech.ThreeState.SquareBox
open SpinExhaustion

def armOrigin (n : ℕ) : Vertex n := ⟨(0, 0), by simp [box]⟩

/-- An open path from zero to a site on or outside the circle, in lattice units. -/
def armEvent (r : ℝ) (n : ℕ) (A : Finset (Edge n)) : Prop :=
  ∃ y : Vertex n, r ≤ ‖squarePoint 0 y.val‖ ∧ (net n).Linked A (armOrigin n) y

theorem armEvent_mono (r : ℝ) (n : ℕ) : Monotone (armEvent r n) := by
  rintro A B h ⟨y, hy, hxy⟩
  exact ⟨y, hy, (net n).linked_mono A h hxy⟩

/-- The arm is decided by bonds incident to the open ball. Once a path leaves the
ball, its further continuation no longer affects the event. -/
theorem armEvent_restrict {n : ℕ} {r : ℝ} {A B : Finset (Edge n)} (hBA : B ⊆ A)
    (h : ∀ e ∈ A, ‖squarePoint 0 ((net n).src e).val‖ < r ∨
      ‖squarePoint 0 ((net n).dst e).val‖ < r → e ∈ B) :
    armEvent r n A ↔ armEvent r n B := by
  refine ⟨?_, armEvent_mono r n hBA⟩
  rintro ⟨y, hy, hxy⟩
  by_contra hn
  let reach := (net n).Linked B (armOrigin n)
  have hin (z : Vertex n) (hz : reach z) : ‖squarePoint 0 z.val‖ < r :=
    lt_of_not_ge (fun hzr ↦ hn ⟨z, hzr, hz⟩)
  have hc : (net n).Compatible A reach := by
    intro e he
    apply propext
    constructor
    · intro hs
      exact Eq.trans hs ((net n).edge_linked B (h e he (.inl (hin _ hs))))
    · intro ht
      exact Eq.trans ht (Eq.symm ((net n).edge_linked B (h e he (.inr (hin _ ht)))))
  exact hn ⟨y, hy, ((net n).eq_of_compatible A hc hxy).mp rfl⟩

/-- Free FK probability at activity `√3` in the box of radius `n`. -/
def euclideanArmBox (r : ℝ) (n : ℕ) : ℝ := (unscaled 0 n).event 0 (armEvent r n)

theorem euclideanArmBox_mono (r : ℝ) : Monotone (euclideanArmBox r) := by
  apply monotone_nat_of_le_succ
  intro n
  let i := (nested (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0).step n
  refine i.event_mono (armEvent r n) (armEvent r (n + 1)) (armEvent_mono _ _) ?_ 0
  rintro A ⟨y, hy, hxy⟩
  exact ⟨vert n y, hy, i.linked_map (x := armOrigin n) (y := y) hxy⟩

theorem euclideanArmBox_le_one (r : ℝ) (n : ℕ) : euclideanArmBox r n ≤ 1 := by
  let M := unscaled 0 n
  let μ := M.net.fk M.v M.nonneg 3 (by norm_num)
  simp only [euclideanArmBox, SpinMesh.event, pow_zero, one_mul]
  refine le_trans (b := μ.expect (fun _ ↦ (1 : ℝ))) ?_ (μ.expect_const _).le
  exact μ.expect_mono fun _ ↦ by split <;> simp

/-- The one-arm probability defined by free exhaustion at fixed lattice radius. -/
def euclideanArm (r : ℝ) : ℝ := ⨆ n, euclideanArmBox r n

theorem euclideanArm_tendsto (r : ℝ) :
    Tendsto (euclideanArmBox r) atTop (𝓝 (euclideanArm r)) := by
  refine tendsto_atTop_ciSup (euclideanArmBox_mono r) ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact euclideanArmBox_le_one r n

theorem euclideanArm_le_one (r : ℝ) (_hr : 0 < r) : euclideanArm r ≤ 1 :=
  le_of_tendsto' (euclideanArm_tendsto r) (euclideanArmBox_le_one r)

private theorem le_armBox {r : ℝ} {n : ℕ} (k m : ℕ) (P : Finset (Edge n) → Prop)
    (h : ∀ A, P A → armEvent r n A) :
    (unscaled k n).event m P ≤ euclideanArmBox r n := by
  simp only [euclideanArmBox, SpinMesh.event, unscaled, mesh, one_pow, one_mul]
  apply Weight.expect_mono
  intro A
  by_cases hA : P A
  · simp [hA, h A hA]
  simp only [ite_eq_right hA]
  split <;> simp

theorem euclideanArm_antitone : Antitone euclideanArm := by
  intro r s hrs
  refine le_of_tendsto_of_tendsto' (euclideanArm_tendsto s) (euclideanArm_tendsto r) ?_
  intro n
  refine le_armBox 0 0 (armEvent s n) ?_
  rintro A ⟨y, hy, hxy⟩
  exact ⟨y, hrs.trans hy, hxy⟩

/-- The unit pair at mesh `1 / (k + 1)` spans exactly `k + 1` lattice spacings. -/
theorem unitPair_le_euclideanArm (k : ℕ) : unitPair k ≤ euclideanArm (k + 1 : ℝ) := by
  refine le_of_tendsto_of_tendsto (unitPair_tendsto k) (euclideanArm_tendsto _) ?_
  filter_upwards [eventually_mem (cell k 1)] with n hn
  refine le_armBox k 2 ((unscaled k n).linked 0 1) ?_
  intro A hA
  have h0 : site k n 0 = armOrigin n := by
    apply Subtype.ext
    rw [site_val (by simp [cell, box] : cell k 0 ∈ box n)]
    simp [cell, armOrigin]
  have h1 : ‖squarePoint 0 (site k n 1).val‖ = (k + 1 : ℝ) := by
    rw [site_val hn]
    simp [cell, squarePoint, Int.floor_add_one]
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  change (net n).Linked A (site k n 0) (site k n 1) at hA
  rw [h0] at hA
  exact ⟨_, h1.ge, hA⟩

theorem euclideanArm_pos (r : ℝ) (_hr : 0 < r) : 0 < euclideanArm r := by
  obtain ⟨k, hk⟩ := exists_nat_gt r
  exact (unitPair_pos k).trans_le
    ((unitPair_le_euclideanArm k).trans (euclideanArm_antitone (by linarith)))

end StatMech.ThreeState.SquareBox
