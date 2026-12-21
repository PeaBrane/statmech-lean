module

public import StatMech.Potts.BallEvents

/-!
# Replacing balls by their centers in free FK connections

At stage `l` of T6 §4.1, the first `l` labels require their lattice sites, and the remaining
labels require hits on open balls. Witnesses for a block must be in one cluster. Distinct blocks
may use the same cluster. The mesh stays fixed throughout the free square exhaustion.
-/
@[expose] public section
noncomputable section
open Classical Filter Topology

namespace StatMech.ThreeState.SquareBox
open SpinExhaustion

/-- An open ball of radius one lattice spacing contains only its center. -/
theorem squarePoint_norm_sub_lt_one (p q : ℤ × ℤ) :
    ‖squarePoint 0 p - squarePoint 0 q‖ < 1 ↔ p = q := by
  have coord (a b : ℤ) (h : |(a : ℝ) - b| < 1) : a = b := by
    have hab : |a - b| < 1 := by exact_mod_cast h
    rw [abs_lt] at hab
    omega
  constructor
  · intro h
    apply Prod.ext
    · apply coord
      simpa [squarePoint] using (Complex.abs_re_le_norm _).trans_lt h
    · apply coord
      simpa [squarePoint] using (Complex.abs_im_le_norm _).trans_lt h
  rintro rfl
  simp

variable (k : ℕ) {n : ℕ} (B : Setoid (Fin n)) (p : Fin n → ℤ × ℤ) (s : Fin n → ℝ)

def hitStageRadius (l : ℕ) (i : Fin n) : ℝ :=
  if i.val < l then (k + 1 : ℝ)⁻¹ else s i

def hitStageEvent (l m : ℕ) : Finset (Edge m) → Prop :=
  ballHitEvent k B p (hitStageRadius k s l) m

/-- The point requirements use the actual coordinates even in a box missing some centers. -/
theorem hitStageEvent_iff (l m : ℕ) (A : Finset (Edge m)) :
    hitStageEvent k B p s l m A ↔ ∃ x : Fin n → Vertex m,
      (∀ i, if i.val < l then (x i).val = p i else
        ‖squarePoint 0 (x i).val - squarePoint 0 (p i)‖ < (k + 1 : ℝ) * s i) ∧
      ∀ i j, B i j → (net m).Linked A (x i) (x j) := by
  have h (i : Fin n) (v : Vertex m) :
      ‖squarePoint 0 v.val - squarePoint 0 (p i)‖ < (k + 1 : ℝ) * hitStageRadius k s l i ↔
        if i.val < l then v.val = p i else
          ‖squarePoint 0 v.val - squarePoint 0 (p i)‖ < (k + 1 : ℝ) * s i := by
    by_cases hi : i.val < l
    · rw [hitStageRadius, ite_eq_left hi, ite_eq_left hi, mul_inv_cancel₀ (by positivity)]
      exact squarePoint_norm_sub_lt_one _ _
    rw [hitStageRadius, ite_eq_right hi, ite_eq_right hi]
  simp only [hitStageEvent, ballHitEvent, h]

theorem hitStageEvent_mono (l m : ℕ) : Monotone (hitStageEvent k B p s l m) :=
  ballHitEvent_mono k B p _ m

theorem hitStageEvent_antitone (m : ℕ) (hs : ∀ i, 0 < s i) :
    Antitone (fun l ↦ hitStageEvent k B p s l m) := by
  intro a b hab A hA
  obtain ⟨x, hx, hl⟩ := (hitStageEvent_iff k B p s b m A).mp hA
  refine (hitStageEvent_iff k B p s a m A).mpr ⟨x, fun i ↦ ?_, hl⟩
  specialize hx i
  by_cases hi : i.val < a
  · rw [ite_eq_left hi]
    rwa [ite_eq_left (hi.trans_le hab)] at hx
  rw [ite_eq_right hi]
  by_cases hj : i.val < b
  · rw [ite_eq_left hj] at hx
    rw [hx, sub_self, norm_zero]
    exact mul_pos (by positivity) (hs i)
  rwa [ite_eq_right hj] at hx

def hitStageBox (l m : ℕ) : ℝ := (unscaled k m).event 0 (hitStageEvent k B p s l m)

theorem hitStageBox_mono (l : ℕ) : Monotone (hitStageBox k B p s l) :=
  ballHitBox_mono k B p (hitStageRadius k s l)

theorem hitStageBox_antitone (m : ℕ) (hs : ∀ i, 0 < s i) :
    Antitone (fun l ↦ hitStageBox k B p s l m) := by
  intro a b hab
  simp only [hitStageBox, SpinMesh.event, pow_zero, one_mul]
  apply Weight.expect_mono
  intro A
  by_cases hA : hitStageEvent k B p s b m A
  · simp [hA, hitStageEvent_antitone k B p s m hs hab A hA]
  simp only [ite_eq_right hA]
  split <;> simp

/-- Free probability of the mixed connection event at stage `l`. -/
def hitStage (l : ℕ) : ℝ := ⨆ m, hitStageBox k B p s l m

theorem hitStage_tendsto (l : ℕ) :
    Tendsto (hitStageBox k B p s l) atTop (𝓝 (hitStage k B p s l)) :=
  ballHit_tendsto k B p (hitStageRadius k s l)

theorem hitStage_nonneg (l : ℕ) : 0 ≤ hitStage k B p s l :=
  ballHit_nonneg k B p (hitStageRadius k s l)

theorem hitStage_le_one (l : ℕ) : hitStage k B p s l ≤ 1 :=
  ballHit_le_one k B p (hitStageRadius k s l)

theorem hitStage_pos (l : ℕ) (hs : ∀ i, 0 < s i) : 0 < hitStage k B p s l := by
  refine ballHit_pos k B p (hitStageRadius k s l) fun i ↦ ?_
  unfold hitStageRadius
  split
  · positivity
  exact hs i

theorem hitStage_antitone (hs : ∀ i, 0 < s i) : Antitone (hitStage k B p s) := by
  intro a b hab
  exact le_of_tendsto_of_tendsto' (hitStage_tendsto k B p s b) (hitStage_tendsto k B p s a)
    fun m ↦ hitStageBox_antitone k B p s m hs hab

theorem hitStageEvent_zero (m : ℕ) :
    hitStageEvent k B p s 0 m = ballHitEvent k B p s m := by
  funext A
  simp [hitStageEvent_iff, ballHitEvent]

theorem hitStage_zero : hitStage k B p s 0 = ballHit k B p s := by
  change ballHit k B p (hitStageRadius k s 0) = _
  have h : hitStageRadius k s 0 = s := by funext i; simp [hitStageRadius]
  rw [h]

/-- The finite-box site map is exact once all the marks have entered the box. -/
theorem hitStageEvent_all (m : ℕ) (hm : ∀ i, p i ∈ box m) :
    hitStageEvent k B p s n m = (unscaled k m).connects B (squarePoint k ∘ p) := by
  let x := site k m ∘ (squarePoint k ∘ p)
  have hx (i : Fin n) : (x i).val = p i := by
    have hi : cell k (squarePoint k (p i)) ∈ box m := by rw [cell_point]; exact hm i
    exact (site_val hi).trans (cell_point k (p i))
  funext A
  apply propext
  rw [hitStageEvent_iff]
  constructor
  · rintro ⟨y, hy, hl⟩
    have heq : y = x := by
      funext i
      apply Subtype.ext
      rw [hx]
      simpa only [ite_eq_left i.isLt] using hy i
    subst y
    exact fun {i j} hij ↦ hl i j hij
  intro hA
  refine ⟨x, fun i ↦ ?_, fun _ _ hij ↦ hA hij⟩
  rw [ite_eq_left i.isLt]
  exact hx i

theorem hitStage_all : hitStage k B p s n = freeConn k n B (squarePoint k ∘ p) := by
  apply tendsto_nhds_unique (hitStage_tendsto k B p s n)
  refine (freeConn_tendsto k B (squarePoint k ∘ p)).congr' ?_
  filter_upwards [eventually_all.mpr fun i ↦ eventually_mem (p i)] with m hm
  rw [hitStageBox, hitStageEvent_all k B p s m hm]
  simp only [SpinMesh.connectionMass, SpinMesh.event, unscaled, mesh, one_pow]

theorem freeConn_lattice_pos : 0 < freeConn k n B (squarePoint k ∘ p) := by
  rw [← hitStage_all k B p (fun _ ↦ 1)]
  exact hitStage_pos k B p _ n fun _ ↦ zero_lt_one

end StatMech.ThreeState.SquareBox
