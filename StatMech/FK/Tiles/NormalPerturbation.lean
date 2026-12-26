module

public import StatMech.FK.Tiles.BranchCuts
public import StatMech.FK.Tiles.LiftSeams
public import StatMech.FK.Tiles.MirrorCounts
public import StatMech.FK.Tiles.ProjectedCopies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of marker positions under rounded cuts

Follow one specified copy through axis cuts and then through diagonal mirrors. Count
the displacement of both coordinates together, so each axis cut costs only twice
its own displacement. Use centers of lifted tiles to account for the half-mesh shift.
Reduction to the torus commutes with both histories. Side choices and clearance
of the opposite torus seam still have to be justified in the chart.

For the ordered inventory, `Projected.Tracks` propagates the same bound through
successive diagonal extractions with independently rounded left and right edges.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles

variable {d M : ℕ} {ε : ℝ}

private theorem mirror_error {a b c e E : ℝ} (h : |a - b| ≤ E) (hc : |c - e| ≤ ε) :
    |(2 * c - a) - (2 * e - b)| ≤ E + 2 * ε := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  obtain ⟨h₃, h₄⟩ := abs_le.mp hc
  rw [abs_le]
  constructor <;> linarith

namespace AxisHistory

/-- Sum of the displacements in the two axis coordinates. -/
def pointError (p q : ℝ × ℝ) : ℝ := |p.1 - q.1| + |p.2 - q.2|

/-- The two initial coordinates enter with signs fixed by the history alone. -/
theorem position_signed (v r : Fin d → Bool) :
    ∃ a b : ℝ, |a| = 1 ∧ |b| = 1 ∧ ∀ (c : Fin d → ℝ) (p : ℝ × ℝ),
      position v r c p = position v r c 0 + (a * p.1, b * p.2) := by
  induction d with
  | zero => exact ⟨1, 1, abs_one, abs_one, fun c p ↦ by simp [position]⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb, h⟩ := ih (Fin.init v) (Fin.init r)
    cases hr : r (Fin.last n)
    · exact ⟨a, b, ha, hb, fun c p ↦ by simpa [position, hr, step] using h (Fin.init c) p⟩
    cases hv : v (Fin.last n)
    · refine ⟨a, -b, ha, by rwa [abs_neg], ?_⟩
      intro c p
      rw [position, position, h _ p]
      ext <;> simp [hr, hv, step]
      ring
    · refine ⟨-a, b, by rwa [abs_neg], hb, ?_⟩
      intro c p
      rw [position, position, h _ p]
      ext <;> simp [hr, hv, step]
      ring

private theorem step_error (v r : Bool) (p q : ℝ × ℝ) {c e : ℝ} (hc : |c - e| ≤ ε) :
    pointError (step v r c p) (step v r e q) ≤ pointError p q + 2 * ε := by
  cases r
  · change pointError p q ≤ _
    linarith [abs_nonneg (c - e)]
  cases v <;> simp only [step, ite_true, Bool.false_eq_true, ite_false, pointError]
  · linarith only [mirror_error (le_refl |p.2 - q.2|) hc]
  · linarith only [mirror_error (le_refl |p.1 - q.1|) hc]

/-- Uniform over the reflection bits, even with inactive nodes in the shared cut vector. -/
theorem position_perturb (v r : Fin d → Bool) {c e : Fin d → ℝ} (hc : ∀ i, |c i - e i| ≤ ε)
    (p q : ℝ × ℝ) :
    pointError (position v r c p) (position v r e q) ≤ pointError p q + 2 * d * ε := by
  induction d with
  | zero => simp [position]
  | succ n ih =>
    rw [position, position]
    apply (step_error _ _ _ _ (hc (Fin.last n))).trans
    have h := ih (Fin.init v) (Fin.init r) (c := Fin.init c) (e := Fin.init e)
      (fun i ↦ hc i.castSucc)
    rw [Nat.cast_succ]
    linarith

/-- Both diagonal normal coordinates have the same error budget. -/
theorem diagonals_le (p q : ℝ × ℝ) :
    |(p.2 - p.1) - (q.2 - q.1)| ≤ pointError p q ∧
    |(p.2 + p.1) - (q.2 + q.1)| ≤ pointError p q := by
  have hx := abs_le.mp (le_refl |p.1 - q.1|)
  have hy := abs_le.mp (le_refl |p.2 - q.2|)
  unfold pointError
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem time_perturb (v r : Fin d → Bool) {c e : Fin d → ℝ} (hc : ∀ i, |c i - e i| ≤ ε)
    (p q : ℝ × ℝ) :
    |time v r c p - time v r e q| ≤ pointError p q + 2 * d * ε :=
  (diagonals_le _ _).1.trans (position_perturb v r hc p q)

end AxisHistory

/-- Chronological list of reflected edges in intercept units. Omit identity steps. -/
def mirrorTime (cs : List ℝ) (t : ℝ) : ℝ := cs.foldl (fun s c ↦ 2 * c - s) t

theorem mirrorTime_signed (cs : List ℝ) (t : ℝ) :
    mirrorTime cs t = mirrorTime cs 0 + (-1) ^ cs.length * t := by
  induction cs generalizing t with
  | nil => simp [mirrorTime]
  | cons c cs ih =>
    change mirrorTime cs (2 * c - t) = mirrorTime cs (2 * c - 0) + _
    rw [ih (2 * c - t), ih (2 * c - 0), List.length_cons, pow_succ]
    ring

/-- A bound in intercept units only needs the initial error in that intercept. -/
theorem mirrorTime_perturb {cs es : List ℝ}
    (h : List.Forall₂ (fun c e ↦ |c - e| ≤ ε) cs es) (s t : ℝ) :
    |mirrorTime cs s - mirrorTime es t| ≤ |s - t| + 2 * cs.length * ε := by
  induction h generalizing s t with
  | nil => simp [mirrorTime]
  | @cons c e cs es hc _ ih =>
    apply (ih (2 * c - s) (2 * e - t)).trans
    rw [List.length_cons, Nat.cast_succ]
    linarith only [mirror_error (le_refl |s - t|) hc]

namespace Diagram.Seam

/-- Tile center in units of mesh size `μ`. -/
def scaledCenter (μ : ℝ) (p : ℤ × ℤ) : ℝ × ℝ := (μ * (center p).1, μ * (center p).2)

/-- Chronological application of the selected mirrors. -/
def applyMirrors {α : Type*} : {d : ℕ} → (Fin d → Bool) → (Fin d → α → α) → α → α
  | 0, _, _, p => p
  | n + 1, r, f, p =>
    let q := applyMirrors (Fin.init r) (Fin.init f) p
    if r (Fin.last n) then f (Fin.last n) q else q

/-- Axis history on lower left corners, before reduction modulo the torus. -/
def axisTiles (v r : Fin d → Bool) (k : Fin d → ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  applyMirrors r (fun i ↦ reflectTile (!v i) (k i)) p

/-- Either choice of retained torus half gives the same action on a mirrored tile. -/
theorem lift_axisTiles (he : Even M) (v r lower : Fin d → Bool) (k : Fin d → ℤ) (p : ℤ × ℤ) :
    lift M (axisTiles v r k p) =
      applyMirrors r (fun i ↦ mirrorTile (!v i) (key M (lower i) (k i))) (lift M p) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    unfold axisTiles at *
    rw [applyMirrors, applyMirrors]
    split
    · rw [← mirrorTile_lift he _ (lower (Fin.last n))]
      exact congrArg (mirrorTile _ _) (ih (Fin.init v) (Fin.init r) (Fin.init lower) (Fin.init k))
    · exact ih (Fin.init v) (Fin.init r) (Fin.init lower) (Fin.init k)

theorem scaledCenter_axisTiles (μ : ℝ) (v r : Fin d → Bool) (k : Fin d → ℤ) (p : ℤ × ℤ) :
    scaledCenter μ (axisTiles v r k p) =
      AxisHistory.position v r (fun i ↦ μ * k i) (scaledCenter μ p) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    unfold axisTiles at *
    rw [applyMirrors, AxisHistory.position]
    have h := ih (Fin.init v) (Fin.init r) (Fin.init k)
    cases hr : r (Fin.last n)
    · exact h
    have hstep (a : Bool) (c : ℤ) (q : ℤ × ℤ) :
        scaledCenter μ (reflectTile (!a) c q) =
          AxisHistory.step a true (μ * c) (scaledCenter μ q) := by
      unfold scaledCenter
      rw [center_reflectTile, Bool.not_not]
      cases a <;> ext <;> simp [AxisHistory.step] <;> ring
    simp only [ite_true, hstep]
    exact congrArg (AxisHistory.step _ true _) h

/-- Lower left corners reflected in the lines `y = x + k`. -/
def diagTiles (ks : List ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ks.foldl (fun q k ↦ (q.2 - k, q.1 + k)) p

theorem lift_diagTiles (M : ℕ) (ks : List ℤ) (p : ℤ × ℤ) :
    lift M (diagTiles ks p) = ks.foldl (fun q k ↦ diagCorner k q) (lift M p) := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih =>
    change lift M (diagTiles ks (p.2 - k, p.1 + k)) = _
    rw [ih]
    simp [lift, diagCorner]

/-- Diagonal time of a lifted tile in units of mesh size `μ`. -/
def scaledTime (μ : ℝ) (p : ℤ × ℤ) : ℝ := (scaledCenter μ p).2 - (scaledCenter μ p).1

theorem scaledTime_diagTiles (μ : ℝ) (ks : List ℤ) (p : ℤ × ℤ) :
    scaledTime μ (diagTiles ks p) =
      mirrorTime (ks.map fun k : ℤ ↦ μ * k) (scaledTime μ p) := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih =>
    change scaledTime μ (diagTiles ks (p.2 - k, p.1 + k)) =
      mirrorTime (ks.map fun k : ℤ ↦ μ * k) (2 * (μ * k) - scaledTime μ p)
    rw [ih]
    congr 1
    simp [scaledTime, scaledCenter, center]
    ring

end Diagram.Seam

open AxisHistory Diagram.Seam

/-- From a nominal branch marker to the actual lifted tile after all its mirrors.
The cut tolerance is measured in macroscopic coordinates for both kinds of line. -/
theorem BranchCuts.rounding {L : Type*} {I : L → Type*} (P : BranchCuts d I)
    (l : L) (i : I l) (μ : ℝ) {c : Fin d → ℝ} {k : Fin d → ℤ}
    {cs : List ℝ} {ks : List ℤ} (ha : ∀ j, |c j - μ * k j| ≤ ε)
    (hd : List.Forall₂ (fun t (u : ℤ) ↦ |t - μ * u| ≤ ε) cs ks) (p : ℝ × ℝ) (q : ℤ × ℤ) :
    |mirrorTime cs (time P.vertical (P.history l i) c p) -
      scaledTime μ (diagTiles ks (axisTiles P.vertical (P.history l i) k q))| ≤
      pointError p (scaledCenter μ q) + 2 * (d + (cs.length : ℝ)) * ε := by
  rw [scaledTime_diagTiles, scaledTime, scaledCenter_axisTiles]
  have h := mirrorTime_perturb (List.forall₂_map_right_iff.mpr hd)
    (time P.vertical (P.history l i) c p)
    (time P.vertical (P.history l i) (fun j ↦ μ * k j) (scaledCenter μ q))
  apply h.trans
  linarith only [time_perturb P.vertical (P.history l i) ha p (scaledCenter μ q)]

namespace Diagram.Inventory.Projected

/-- The rounded list matches the nominal list in order and type. Every protected level
has a nominal witness. Allow two cut errors per remaining extraction, without decreasing
the nominal gap. -/
structure Tracks (P Q : Projected) (g E ε : ℝ) (n : ℕ) : Prop where
  safe : P.Safe g
  nonneg : 0 ≤ ε
  room : E + 2 * n * ε ≤ g / 16
  copies : List.Forall₂ (fun x y ↦ |x.1 - y.1| ≤ E ∧ x.2 = y.2) P.copies Q.copies
  levels : ∀ y ∈ Q.solid, ∃ x ∈ P.solid, |x - y| ≤ E

namespace Tracks

variable {P Q : Projected} {g E q q' : ℝ} {n : ℕ} {c : ℝ × Bool}
  {xs ys : List (ℝ × Bool)}

/-- At fixed axis and extraction depths the whole rounding budget fits eventually.
The constants bound the initial error and each cut error in mesh units. -/
theorem eventually_room (hg : 0 < g) (A C : ℝ) (d n : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop,
      A / m + 2 * d * (C / m) + 2 * n * (C / m) ≤ g / 16 := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (A + 2 * d * C + 2 * n * C)
  filter_upwards [h.eventually (gt_mem_nhds (by linarith : 0 < g / 16))] with m hm
  simpa only [add_div, mul_div_assoc] using hm.le

/-- Initialize the invariant in the nominal order. Only the input tiles, the shared
axis cuts and the protected levels need displacement bounds. -/
theorem of_branch {L : Type*} {I : L → Type*} (B : BranchCuts d I) (l : L)
    (order : List (I l)) (tag : I l → Bool) (p : I l → ℝ × ℝ) (u : I l → ℤ × ℤ)
    {μ : ℝ} {a : Fin d → ℝ} {k : Fin d → ℤ}
    (hp : P.copies = order.map fun i ↦ (time B.vertical (B.history l i) a (p i), tag i))
    (hq : Q.copies = order.map fun i ↦
      (scaledTime μ (axisTiles B.vertical (B.history l i) k (u i)), tag i))
    (hs : P.Safe g) (hε : 0 ≤ ε) (hr : E + 2 * d * ε + 2 * n * ε ≤ g / 16)
    (hc : ∀ j, |a j - μ * k j| ≤ ε)
    (hi : ∀ i ∈ order, pointError (p i) (scaledCenter μ (u i)) ≤ E)
    (hl : ∀ y ∈ Q.solid, ∃ x ∈ P.solid, |x - y| ≤ E + 2 * d * ε) :
    P.Tracks Q g (E + 2 * d * ε) ε n := by
  refine ⟨hs, hε, hr, ?_, hl⟩
  rw [hp, hq, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro i h
  refine ⟨?_, rfl⟩
  simp only [scaledTime, scaledCenter_axisTiles]
  exact (time_perturb B.vertical (B.history l i) hc (p i) (scaledCenter μ (u i))).trans
    (add_le_add_left (hi i h) _)

theorem labels (h : P.Tracks Q g E ε n) : Q.copies.map Prod.snd = P.copies.map Prod.snd := by
  symm
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.copies.imp fun _ _ hxy ↦ hxy.2

/-- Every current list is still sorted with positive gap, and its half-sized
protected slabs are vacant. This includes the terminal list. -/
theorem rounded_safe (h : P.Tracks Q g E ε n) : Q.Safe (g / 2) := by
  have hE : E ≤ g / 16 := by
    linarith only [h.room, mul_nonneg (Nat.cast_nonneg n) h.nonneg]
  have hg := h.safe.pos
  have hl := h.copies.length_eq
  have atIndex (i : Fin Q.copies.length) :
      |(P.copies.get (i.cast hl.symm)).1 - (Q.copies.get i).1| ≤ E :=
    (h.copies.get (i.cast hl.symm).isLt i.isLt).1
  refine ⟨by linarith, List.pairwise_iff_get.mpr ?_, ?_⟩
  · intro i j hij
    let a : Fin P.copies.length := i.cast hl.symm
    let b : Fin P.copies.length := j.cast hl.symm
    have hgap := h.safe.gap.rel_get_of_lt (show a < b from hij)
    have hi := abs_le.mp (atIndex i)
    have hj := abs_le.mp (atIndex j)
    linarith
  · intro y hy t ht
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
    let a : Fin P.copies.length := i.cast hl.symm
    obtain ⟨s, hs, hst⟩ := h.levels t ht
    have ha := atIndex i
    have hx := h.safe.clear _ (List.get_mem P.copies a) s hs
    have hu := abs_sub_le (P.copies.get a).1 (Q.copies.get i).1 s
    have hv := abs_sub_le (Q.copies.get i).1 t s
    rw [abs_sub_comm t] at hv
    linarith

private theorem sides {x y : ℝ} (hx : E + ε < |x - q|) (hxy : |x - y| ≤ E)
    (hq : |q - q'| ≤ ε) : (x < q ↔ y < q') ∧ (q < x ↔ q' < y) ∧ y ≠ q' := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hxy
  obtain ⟨h₃, h₄⟩ := abs_le.mp hq
  have he := (abs_nonneg (x - y)).trans hxy
  have hε := (abs_nonneg (q - q')).trans hq
  rcases lt_abs.mp hx with h | h <;> refine ⟨?_, ?_, ?_⟩ <;>
    first | (constructor <;> intro <;> linarith) | (intro; linarith)

private theorem retained_match (h : P.Tracks Q g E ε n) (lo : Bool)
    (ha : ∀ x ∈ P.copies, E + ε < |x.1 - q|) (hq : |q - q'| ≤ ε) :
    List.Forall₂ (fun x y ↦ |x.1 - y.1| ≤ E ∧ x.2 = y.2) (P.retained lo q) (Q.retained lo q') := by
  have hb : List.Forall₂
      (fun x y ↦ E + ε < |x.1 - q| ∧ |x.1 - y.1| ≤ E ∧ x.2 = y.2) P.copies Q.copies :=
    (List.forall₂_and_left _ _).mpr ⟨ha, h.copies⟩
  have hf : List.Forall₂
      (fun x y ↦ E + ε < |x.1 - q| ∧ |x.1 - y.1| ≤ E ∧ x.2 = y.2)
      (P.retained lo q) (Q.retained lo q') := by
    apply List.rel_filter _ hb
    intro x y hxy
    have hs := sides hxy.1 hxy.2.1 hq
    cases lo
    · simpa using hs.2.1
    · simpa using hs.1
  exact hf.imp fun _ _ hxy ↦ hxy.2

private theorem solid_child (h : P.Tracks Q g E ε n) (lo : Bool)
    (ha : ∀ s ∈ P.solid, E + ε < |s - q|) (hq : |q - q'| ≤ ε) :
    ∀ t ∈ (Q.child lo q').solid, ∃ s ∈ (P.child lo q).solid, |s - t| ≤ E + 2 * ε := by
  intro t ht
  obtain ⟨s, hs, he⟩ := h.levels (project lo q' t) ht
  have hh := sides (ha s hs) he hq
  have hp : project lo q s = s := by
    cases lo
    · have hg : q' ≤ project false q' t := by
        simp only [project, Bool.false_eq_true, ite_false, le_max_iff]
        by_cases hle : q' ≤ t
        · exact Or.inl hle
        right
        linarith
      have := hh.2.1.mpr (lt_of_le_of_ne hg hh.2.2.symm)
      exact max_eq_left (by linarith : 2 * q - s ≤ s)
    · have hg : project true q' t ≤ q' := by
        simp only [project, ite_true, min_le_iff]
        by_cases hle : t ≤ q'
        · exact Or.inl hle
        right
        linarith
      have := hh.1.mpr (lt_of_le_of_ne hg hh.2.2)
      exact min_eq_left (by linarith : s ≤ 2 * q - s)
  have hc : project lo q' t = t ∨ project lo q' t = 2 * q' - t := by
    cases lo
    · exact max_choice _ _
    · exact min_choice _ _
  rcases hc with ht | ht
  · refine ⟨s, ?_, ?_⟩
    · change project lo q s ∈ P.solid
      rwa [hp]
    rw [ht] at he
    linarith only [he, h.nonneg]
  refine ⟨2 * q - s, ?_, ?_⟩
  · change project lo q (2 * q - s) ∈ P.solid
    have h' : project lo q (2 * q - s) = project lo q s := by
      simp [project, min_comm, max_comm]
    rwa [h', hp]
  rw [ht] at he
  simpa only [sub_sub_cancel] using mirror_error he hq

private theorem edge (h : P.Tracks Q g E ε (n + 1)) (hs : P.copies = xs ++ c :: ys)
    (lo : Bool) (hw : |c.1 - q| = g / 8) (hq : |q - q'| ≤ ε)
    (hc : (P.child lo q).Safe g) :
    (P.child lo q).Tracks (Q.child lo q') g (E + 2 * ε) ε n := by
  have hroom := h.room
  rw [Nat.cast_succ] at hroom
  have he : E + ε < g / 8 := by
    linarith only [hroom, h.nonneg, h.safe.pos, mul_nonneg (Nat.cast_nonneg n) h.nonneg]
  have ha : ∀ x ∈ P.copies, E + ε < |x.1 - q| := by
    have hg := h.safe.gap
    rw [hs, List.pairwise_append, List.pairwise_cons] at hg
    rw [hs]
    intro x hx
    have hh := abs_le.mp hw.le
    rcases List.mem_append.mp hx with hx | hx
    · apply lt_abs.mpr
      right
      linarith only [hh, he, hg.2.2 x hx c List.mem_cons_self, h.safe.pos]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he.trans_eq hw.symm
    apply lt_abs.mpr
    left
    linarith only [hh, he, hg.2.1.1 x hx, h.safe.pos]
  have hb : ∀ s ∈ P.solid, E + ε < |s - q| := by
    intro s hs'
    have hv := h.safe.clear c (by simp [hs]) s hs'
    have ht := abs_sub_le c.1 q s
    rw [abs_sub_comm q] at ht
    linarith
  refine ⟨hc, h.nonneg, by linarith, ?_, h.solid_child lo hb hq⟩
  have hr := h.retained_match lo ha hq
  have hm : List.Forall₂ (fun x y ↦ |x.1 - y.1| ≤ E + 2 * ε ∧ x.2 = y.2)
      (reflected q (P.retained lo q)) (reflected q' (Q.retained lo q')) := by
    rw [reflected, reflected, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_reverse_iff]
    exact hr.imp fun _ _ hxy ↦ ⟨mirror_error hxy.1 hq, hxy.2⟩
  have hr' : List.Forall₂ (fun x y ↦ |x.1 - y.1| ≤ E + 2 * ε ∧ x.2 = y.2)
      (P.retained lo q) (Q.retained lo q') :=
    hr.imp fun _ _ hxy ↦ ⟨by linarith only [hxy.1, h.nonneg], hxy.2⟩
  simp only [child]
  split
  · exact List.rel_append hr' hm
  · exact List.rel_append hm hr'

/-- A pivot and both independently rounded edges. The whole pivot neighborhood fits,
the band is vacant of protected levels, and both children satisfy the same invariant
with one fewer extraction to allow for. Thus this applies at every successive median. -/
theorem children (h : P.Tracks Q g E ε (n + 1)) (hs : P.copies = xs ++ c :: ys)
    {a b : ℝ} (ha : |c.1 - g / 8 - a| ≤ ε) (hb : |c.1 + g / 8 - b| ≤ ε) :
    (∀ t, |c.1 - t| ≤ E → a < t ∧ t < b) ∧
    (∀ t ∈ Q.solid, t < a ∨ b < t) ∧
    (P.child true (c.1 - g / 8)).Tracks (Q.child true a) g (E + 2 * ε) ε n ∧
    (P.child false (c.1 + g / 8)).Tracks (Q.child false b) g (E + 2 * ε) ε n := by
  have hg := h.safe.pos
  have hroom := h.room
  rw [Nat.cast_succ] at hroom
  have he : E + ε < g / 8 := by
    linarith only [hroom, h.nonneg, hg, mul_nonneg (Nat.cast_nonneg n) h.nonneg]
  obtain ⟨hl, hr, _⟩ := h.safe.children hs (by linarith : 0 < g / 8) (by linarith)
  refine ⟨?_, ?_, h.edge hs true ?_ ha hl, h.edge hs false ?_ hb hr⟩
  · intro t ht
    constructor <;> linarith only [he, abs_le.mp ht, abs_le.mp ha, abs_le.mp hb]
  · intro t ht
    obtain ⟨s, hs', hst⟩ := h.levels t ht
    rcases lt_abs.mp (h.safe.clear c (by simp [hs]) s hs') with hv | hv
    · left
      linarith only [he, hv, abs_le.mp hst, abs_le.mp ha]
    · right
      linarith only [he, hv, abs_le.mp hst, abs_le.mp hb]
  · rw [sub_sub_cancel, abs_of_pos (by linarith : 0 < g / 8)]
  · rw [abs_sub_comm, add_sub_cancel_left, abs_of_pos (by linarith : 0 < g / 8)]

end Tracks
end Diagram.Inventory.Projected
end StatMech.Tiles
