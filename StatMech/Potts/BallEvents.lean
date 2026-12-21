module

public import StatMech.Potts.ConnectionVolume
public import StatMech.Potts.EuclideanArm

/-!
# FK connections between balls in the free square exhaustion

The two lattice events of T6 §1 are evaluated at mesh index `k`, with `k + 1` lattice
spacings per unit length. Each prescribed block needs one cluster meeting all its balls.
A single cluster may serve multiple blocks. The arm event starts anywhere in an open
ball and ends in the complement of the open unit ball.
-/
@[expose] public section
noncomputable section
open Classical Filter Topology

namespace StatMech.ThreeState.SquareBox
open SpinExhaustion

private theorem boxEvent_le (k m n : ℕ) (P Q : Finset (Edge m) → Prop)
    (h : ∀ A, P A → Q A) : (unscaled k m).event n P ≤ (unscaled k m).event 0 Q := by
  simp only [SpinMesh.event, unscaled, mesh, one_pow, one_mul]
  apply Weight.expect_mono
  intro A
  by_cases hA : P A
  · simp [hA, h A hA]
  simp only [ite_eq_right hA]
  split <;> simp

private theorem boxEvent_le_one (k m : ℕ) (P : Finset (Edge m) → Prop) :
    (unscaled k m).event 0 P ≤ 1 := by
  let M := unscaled k m
  let μ := M.net.fk M.v M.nonneg 3 (by norm_num)
  simp only [SpinMesh.event, pow_zero, one_mul]
  refine le_trans (b := μ.expect (fun _ ↦ (1 : ℝ))) ?_ (μ.expect_const _).le
  exact μ.expect_mono fun _ ↦ by split <;> simp

private theorem boxEvent_pos (k m : ℕ) (P : Finset (unscaled k m).E → Prop)
    (h : P Finset.univ) : 0 < (unscaled k m).event 0 P := by
  let M := unscaled k m
  let μ := M.net.fk M.v M.nonneg 3 (by norm_num)
  simp only [SpinMesh.event, pow_zero, one_mul, Weight.expect, smul_eq_mul]
  refine mul_pos (inv_pos.mpr μ.total_pos) (Finset.sum_pos' ?_ ?_)
  · exact fun A _ ↦ mul_nonneg (μ.nonneg A) (by split <;> simp)
  refine ⟨Finset.univ, Finset.mem_univ _, ?_⟩
  rw [ite_eq_left h, mul_one]
  exact mul_pos (Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by norm_num))
    (pow_pos (by norm_num) _)

section Hit

variable (k : ℕ) {n : ℕ} (B : Setoid (Fin n)) (p : Fin n → ℤ × ℤ) (s : Fin n → ℝ)

/-- Choose a site in each open ball simultaneously, allowing coincidences. -/
def ballHitEvent (m : ℕ) (A : Finset (Edge m)) : Prop :=
  ∃ x : Fin n → Vertex m,
    (∀ i, ‖squarePoint 0 (x i).val - squarePoint 0 (p i)‖ < (k + 1 : ℝ) * s i) ∧
    ∀ i j, B i j → (net m).Linked A (x i) (x j)

theorem ballHitEvent_mono (m : ℕ) : Monotone (ballHitEvent k B p s m) := by
  rintro A D h ⟨x, hx, hl⟩
  exact ⟨x, hx, fun i j hij ↦ (net m).linked_mono A h (hl i j hij)⟩

def ballHitBox (m : ℕ) : ℝ := (unscaled k m).event 0 (ballHitEvent k B p s m)

theorem ballHitBox_mono : Monotone (ballHitBox k B p s) := by
  apply monotone_nat_of_le_succ
  intro m
  let e := (nested (fun _ ↦ 1) (fun _ ↦ zero_lt_one) k).step m
  refine e.event_mono (ballHitEvent k B p s m) _ (ballHitEvent_mono k B p s (m + 1)) ?_ 0
  rintro A ⟨x, hx, hl⟩
  exact ⟨vert m ∘ x, hx, fun i j hij ↦ e.linked_map (x := x i) (y := x j) (hl i j hij)⟩

/-- Free FK probability of the multi-block ball event at fixed mesh. -/
def ballHit : ℝ := ⨆ m, ballHitBox k B p s m

theorem ballHit_tendsto :
    Tendsto (ballHitBox k B p s) atTop (𝓝 (ballHit k B p s)) := by
  refine tendsto_atTop_ciSup (ballHitBox_mono k B p s) ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact boxEvent_le_one k m _

theorem ballHit_nonneg : 0 ≤ ballHit k B p s :=
  ge_of_tendsto' (ballHit_tendsto k B p s) fun m ↦ (unscaled k m).event_nonneg 0 _

theorem ballHit_le_one : ballHit k B p s ≤ 1 :=
  le_of_tendsto' (ballHit_tendsto k B p s) fun m ↦ boxEvent_le_one k m _

theorem ballHit_pos (hs : ∀ i, 0 < s i) : 0 < ballHit k B p s := by
  obtain ⟨m, hm⟩ := (eventually_all.mpr fun i ↦ eventually_mem (p i)).exists
  refine lt_of_lt_of_le ?_ ((ballHitBox_mono k B p s).ge_of_tendsto (ballHit_tendsto k B p s) m)
  apply boxEvent_pos
  refine ⟨fun i ↦ ⟨p i, hm i⟩, ?_, fun i j _ ↦ connected _ _⟩
  intro i
  simpa only [sub_self, norm_zero] using mul_pos (by positivity : 0 < (k + 1 : ℝ)) (hs i)

/-- A point connection also connects any positive-radius balls around the same sites. -/
theorem freeConn_le_ballHit (hs : ∀ i, 0 < s i) :
    freeConn k n B (squarePoint k ∘ p) ≤ ballHit k B p s := by
  refine le_of_tendsto_of_tendsto (freeConn_tendsto k B (squarePoint k ∘ p))
    (ballHit_tendsto k B p s) ?_
  filter_upwards [eventually_all.mpr fun i ↦ eventually_mem (p i)] with m hm
  refine boxEvent_le k m n ((unscaled k m).connects B (squarePoint k ∘ p)) _ ?_
  intro A hA
  refine ⟨site k m ∘ (squarePoint k ∘ p), ?_, fun _ _ hij ↦ hA hij⟩
  intro i
  have hi : cell k (squarePoint k (p i)) ∈ box m := by rw [cell_point]; exact hm i
  simp only [Function.comp_apply, site_val hi, cell_point, sub_self, norm_zero]
  exact mul_pos (by positivity) (hs i)

/-- The lattice inclusion used to compare moving centers in T6 §4.3. -/
theorem ballHit_le_of_dist (q : Fin n → ℤ × ℤ) (t : Fin n → ℝ)
    (h : ∀ i, (k + 1 : ℝ) * s i + dist (squarePoint 0 (p i)) (squarePoint 0 (q i)) ≤
      (k + 1 : ℝ) * t i) : ballHit k B p s ≤ ballHit k B q t := by
  refine le_of_tendsto_of_tendsto' (ballHit_tendsto k B p s) (ballHit_tendsto k B q t) ?_
  intro m
  refine boxEvent_le k m 0 (ballHitEvent k B p s m) (ballHitEvent k B q t m) ?_
  rintro A ⟨x, hx, hl⟩
  refine ⟨x, fun i ↦ ?_, hl⟩
  rw [← dist_eq_norm]
  refine lt_of_le_of_lt (dist_triangle _ (squarePoint 0 (p i)) _) ?_
  exact (add_lt_add_left (by rw [dist_eq_norm]; exact hx i) _).trans_le (h i)

theorem ballHit_mono : Monotone (ballHit k B p) := by
  intro s t hst
  refine ballHit_le_of_dist k B p s p t fun i ↦ ?_
  simpa only [dist_self, add_zero] using
    mul_le_mul_of_nonneg_left (hst i) (by positivity : 0 ≤ (k + 1 : ℝ))

theorem ballHit_antitone (s : Fin n → ℝ) : Antitone (fun C ↦ ballHit k C p s) := by
  intro C D hCD
  refine le_of_tendsto_of_tendsto' (ballHit_tendsto k D p s) (ballHit_tendsto k C p s) ?_
  intro m
  refine boxEvent_le k m 0 (ballHitEvent k D p s m) (ballHitEvent k C p s m) ?_
  rintro A ⟨x, hx, hl⟩
  exact ⟨x, hx, fun i j hij ↦ hl i j (hCD hij)⟩

end Hit

section Arm

variable (k : ℕ) (r : ℝ)

/-- The outer endpoint may lie on the boundary of the open unit ball. -/
def ballArmEvent (m : ℕ) (A : Finset (Edge m)) : Prop :=
  ∃ x y : Vertex m, ‖squarePoint 0 x.val‖ < (k + 1 : ℝ) * r ∧
    (k + 1 : ℝ) ≤ ‖squarePoint 0 y.val‖ ∧ (net m).Linked A x y

theorem ballArmEvent_mono (m : ℕ) : Monotone (ballArmEvent k r m) := by
  rintro A D h ⟨x, y, hx, hy, hl⟩
  exact ⟨x, y, hx, hy, (net m).linked_mono A h hl⟩

def ballArmBox (m : ℕ) : ℝ := (unscaled k m).event 0 (ballArmEvent k r m)

theorem ballArmBox_mono : Monotone (ballArmBox k r) := by
  apply monotone_nat_of_le_succ
  intro m
  let e := (nested (fun _ ↦ 1) (fun _ ↦ zero_lt_one) k).step m
  refine e.event_mono (ballArmEvent k r m) _ (ballArmEvent_mono k r (m + 1)) ?_ 0
  rintro A ⟨x, y, hx, hy, hl⟩
  exact ⟨vert m x, vert m y, hx, hy, e.linked_map (x := x) (y := y) hl⟩

/-- Free probability that the ball of radius `r` connects to the unit ball's complement. -/
def ballArm : ℝ := ⨆ m, ballArmBox k r m

theorem ballArm_tendsto : Tendsto (ballArmBox k r) atTop (𝓝 (ballArm k r)) := by
  refine tendsto_atTop_ciSup (ballArmBox_mono k r) ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact boxEvent_le_one k m _

theorem ballArm_nonneg : 0 ≤ ballArm k r :=
  ge_of_tendsto' (ballArm_tendsto k r) fun m ↦ (unscaled k m).event_nonneg 0 _

theorem ballArm_le_one : ballArm k r ≤ 1 :=
  le_of_tendsto' (ballArm_tendsto k r) fun m ↦ boxEvent_le_one k m _

theorem euclideanArm_le_ballArm (hr : 0 < r) :
    euclideanArm (k + 1 : ℝ) ≤ ballArm k r := by
  refine le_of_tendsto_of_tendsto' (euclideanArm_tendsto _) (ballArm_tendsto k r) ?_
  intro m
  refine boxEvent_le k m 0 (armEvent (k + 1 : ℝ) m) (ballArmEvent k r m) ?_
  rintro A ⟨y, hy, hl⟩
  refine ⟨armOrigin m, y, ?_, hy, hl⟩
  simpa [armOrigin, squarePoint] using mul_pos (by positivity : 0 < (k + 1 : ℝ)) hr

theorem ballArm_pos (hr : 0 < r) : 0 < ballArm k r :=
  (euclideanArm_pos _ (by positivity)).trans_le (euclideanArm_le_ballArm k r hr)

theorem ballArm_mono : Monotone (ballArm k) := by
  intro r s hrs
  refine le_of_tendsto_of_tendsto' (ballArm_tendsto k r) (ballArm_tendsto k s) ?_
  intro m
  refine boxEvent_le k m 0 (ballArmEvent k r m) (ballArmEvent k s m) ?_
  rintro A ⟨x, y, hx, hy, hl⟩
  exact ⟨x, y, hx.trans_le (mul_le_mul_of_nonneg_left hrs (by positivity)), hy, hl⟩

end Arm

end StatMech.ThreeState.SquareBox
