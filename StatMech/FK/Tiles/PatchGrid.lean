module

public import StatMech.FK.Tiles.PassageCover
public import Mathlib.Logic.Equiv.Fin.Basic
import StatMech.FK.Tiles.CollarBox

/-!
# Buffered square covers for strand passages

A grid at scale `r` covers the walls and strings in each of a bounded number of translates
of a square. Two rows of squares at the torus scale cover the coordinate seams for winding
strands. Each square has room for an additional outer collar. The single-patch crossing
estimates, including the treatment of walls in a patch, are separate inputs.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram

variable {M B J r n s : ℕ}

/-- Concentric squares of radii `s` and `2 * s` in the torus. -/
def PassagePatch.square (x : Tile M) (s : ℕ) : PassagePatch M where
  core := {v | Near s x v}
  buffer := {v | Near (2 * s) x v}
  subset := by
    rintro v ⟨a, b, ha, hb, e⟩
    exact ⟨a, b, by omega, by omega, e⟩

/-- The entire `s`-neighborhood of the core lies in the buffer. -/
theorem PassagePatch.square_clearance {x v w : Tile M} (h : v ∈ (square x s).core)
    (hw : Near s v w) : w ∈ (square x s).buffer := by
  change Near (2 * s) x w
  rw [two_mul]
  exact near_add h hw

/-- The outer collar of the buffer fits in the concentric square of radius `3 * s`. -/
theorem PassagePatch.square_outer {x v w : Tile M} (h : v ∈ (square x s).buffer)
    (hw : Near s v w) : Near (3 * s) x w := by
  rw [show 3 * s = 2 * s + s by omega]
  exact near_add h hw

private theorem coord_inj {a b : ℤ} (h : (a : ZMod M) = b) (h' : |a - b| < M) : a = b := by
  have hd : (M : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h, sub_self]
  have := Int.eq_zero_of_abs_lt_dvd hd h'
  omega

/-- Even the square with a further outer collar of width `s` embeds in the torus. -/
theorem PassagePatch.square_embedded (hs : 6 * s < M) (x : Tile M) :
    Set.InjOn (fun z : ℤ × ℤ ↦ move x z.1 z.2)
      {z | |z.1| ≤ 3 * (s : ℤ) ∧ |z.2| ≤ 3 * (s : ℤ)} := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩ e
  simp only [move, Prod.mk.injEq, add_right_inj] at e
  simp only [abs_le] at ha hb hc hd
  exact Prod.ext (coord_inj e.1 (by rw [abs_lt]; omega)) (coord_inj e.2 (by rw [abs_lt]; omega))

/-- Number of patches for `J` translates of the radius-`B * r` support box. -/
def patchGridCount (B J : ℕ) : ℕ := J * ((12 * B + 1) * (12 * B + 1)) + 12

namespace PatchGrid

/-- The least integral radius at least one twelfth of the scale. -/
def width (n : ℕ) : ℕ := (n + 11) / 12

private theorem width_bounds (hn : 8 ≤ n) : n ≤ 12 * width n ∧ 6 * width n < n := by
  unfold width
  omega

/-- Centers of consecutive intervals of length twice the radius, starting at zero. -/
def center (n i : ℕ) : ℤ := ↑(i * (2 * width n) + width n)

private theorem interval {k N : ℕ} (hn : 8 ≤ n) (hk : k < N * (2 * width n)) :
    ∃ i : Fin N, |(k : ℤ) - center n i| ≤ width n := by
  have h := (width_bounds hn).1
  have hp : 0 < 2 * width n := by omega
  refine ⟨⟨k / (2 * width n), (Nat.div_lt_iff_lt_mul hp).mpr hk⟩, ?_⟩
  have hm := Nat.mod_lt k hp
  have he := Nat.mod_add_div k (2 * width n)
  rw [Nat.mul_comm (2 * width n)] at he
  simp only [center, abs_le]
  omega

/-- Local coordinates of the grid centers relative to the center of the support box. -/
def offset (B r i : ℕ) : ℤ := center r i - ↑(B * r)

private theorem local_axis (hr : 8 ≤ r) {a : ℤ} (ha : |a| ≤ ↑(B * r)) :
    ∃ i : Fin (12 * B + 1), |a - offset B r i| ≤ width r := by
  rw [abs_le] at ha
  have hw := (width_bounds hr).1
  have hk : (a + ↑(B * r)).toNat < (12 * B + 1) * (2 * width r) := by
    calc
      _ ≤ 2 * (B * r) := by omega
      _ ≤ 2 * (B * (12 * width r)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B hw)
      _ = 12 * B * (2 * width r) := by ring
      _ < _ := by rw [Nat.add_mul, one_mul]; omega
  obtain ⟨i, hi⟩ := interval hr hk
  refine ⟨i, ?_⟩
  rw [abs_le] at hi
  rw [offset, abs_le]
  omega

/-- Each index specifies a local square or a square on one of the coordinate seams. -/
abbrev Index (B J : ℕ) :=
  (Fin J × Fin (12 * B + 1) × Fin (12 * B + 1)) ⊕ (Fin 6 ⊕ Fin 6)

/-- Number the grid squares before the two rows of seam squares. -/
def enumerate (B J : ℕ) : Index B J ≃ Fin (patchGridCount B J) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
    finSumFinEquiv).trans finSumFinEquiv

/-- The patch associated to a local grid position or a seam position. -/
def patches (B r : ℕ) (x : Fin J → Tile M) : Index B J → PassagePatch M
  | .inl (j, i, k) => .square (move (x j) (offset B r i) (offset B r k)) (width r)
  | .inr (.inl i) => .square (0, (center M i : ZMod M)) (width M)
  | .inr (.inr i) => .square ((center M i : ZMod M), 0) (width M)

end PatchGrid

open PatchGrid

/-- Local grids together with six squares on each seam, indexed as in the leaf estimates. -/
def patchGrid (B r : ℕ) (x : Fin J → Tile M) (i : Fin (patchGridCount B J)) : PassagePatch M :=
  patches B r x ((enumerate B J).symm i)

/-- At its own scale `n`, every patch has clearance at least `n / 12` and the enlarged
square of radius `3 * s` still embeds. The support scale and torus scale may differ. -/
theorem patchGrid_clearance (hr : 8 ≤ r) (hM : r ≤ M) (x : Fin J → Tile M)
    (i : Fin (patchGridCount B J)) :
    ∃ n v s, (n = r ∨ n = M) ∧ patchGrid B r x i = PassagePatch.square v s ∧
      n ≤ 12 * s ∧ 6 * s < n ∧ 6 * s < M := by
  unfold patchGrid
  rcases (enumerate B J).symm i with ⟨j, a, b⟩ | (a | b)
  · have h := width_bounds hr
    exact ⟨r, _, _, .inl rfl, rfl, h.1, h.2, h.2.trans_le hM⟩
  · have h := width_bounds (hr.trans hM)
    exact ⟨M, _, _, .inr rfl, rfl, h.1, h.2, h.2⟩
  · have h := width_bounds (hr.trans hM)
    exact ⟨M, _, _, .inr rfl, rfl, h.1, h.2, h.2⟩

variable [NeZero M] {D : Diagram M}

private theorem seam_axis (hM : 8 ≤ M) (t : ZMod M) :
    ∃ i : Fin 6, ∃ a : ℤ, |a| ≤ width M ∧ t = (center M i : ZMod M) + a := by
  have h := (width_bounds hM).1
  obtain ⟨i, hi⟩ := interval (N := 6) hM (k := t.val) (by have := t.val_lt; omega)
  exact ⟨i, _, hi, by simp⟩

omit [NeZero M] in
private theorem off_seam (hM : 8 ≤ M) {a : ℤ} (ha : |a| ≤ ↑(2 * width M)) :
    (a : ZMod M) ≠ ↑(↑(2 * width M + 1) : ℤ) := by
  intro he
  have h := width_bounds hM
  rw [abs_le] at ha
  have := coord_inj he (by rw [abs_lt]; omega)
  omega

/-- The bounded cover for a union of translates. Only the box centers may vary with scale. -/
theorem passageCover_patchGridOfBoxes (hr : 8 ≤ r) (hM : r ≤ M) (x : Fin J → Tile M)
    (hs : ∀ f, D.wall f ∨ D.string f ≠ 0 → ∃ j, Near (B * r) (x j) f.1) :
    D.PassageCover r (patchGrid B r x) := by
  have eq (i : Index B J) : patchGrid B r x (enumerate B J i) = patches B r x i := by
    simp [patchGrid]
  refine ⟨fun f hf ↦ ?_, ⟨0, fun v hv ↦ ?_⟩, ⟨0, fun v hv ↦ ?_⟩⟩
  · obtain ⟨j, a, b, ha, hb, e⟩ := hs f hf
    obtain ⟨i, hi⟩ := local_axis hr ha
    obtain ⟨k, hk⟩ := local_axis hr hb
    refine ⟨enumerate B J (.inl (j, i, k)), ?_⟩
    rw [eq, patches]
    refine ⟨⟨_, _, hi, hk, ?_⟩, fun v hv w hw ↦ ?_⟩
    · rw [e]
      simp [move, add_assoc]
    · obtain ⟨p, q, hp, hq, he⟩ := near_add (near_symm hv) hw
      have := (width_bounds hr).2
      exact ⟨p, q, by omega, by omega, he⟩
  · obtain ⟨i, a, ha, he⟩ := seam_axis (hr.trans hM) v.2
    refine ⟨enumerate B J (.inr (.inl i)), ?_⟩
    rw [eq, patches]
    refine ⟨⟨0, a, by simp, ha, Prod.ext (by simpa [move] using hv) he⟩,
      ↑(↑(2 * width M + 1) : ℤ), ?_⟩
    rintro w ⟨p, q, hp, _, rfl⟩
    simpa [move] using off_seam (hr.trans hM) hp
  · obtain ⟨i, a, ha, he⟩ := seam_axis (hr.trans hM) v.1
    refine ⟨enumerate B J (.inr (.inr i)), ?_⟩
    rw [eq, patches]
    refine ⟨⟨a, 0, ha, by simp, Prod.ext he (by simpa [move] using hv)⟩,
      ↑(↑(2 * width M + 1) : ℤ), ?_⟩
    rintro w ⟨p, q, _, hq, rfl⟩
    simpa [move] using off_seam (hr.trans hM) hq

/-- A diagram supported in one box admits a buffered passage cover with
`(12 * B + 1)² + 12` patches, independently of the scale and the torus size. -/
theorem passageCover_patchGrid (hr : 8 ≤ r) (hM : r ≤ M) (x : Tile M)
    (hs : ∀ f, D.wall f ∨ D.string f ≠ 0 → Near (B * r) x f.1) :
    D.PassageCover r (patchGrid B r (fun _ : Fin 1 ↦ x)) :=
  passageCover_patchGridOfBoxes hr hM _ fun f hf ↦ ⟨0, hs f hf⟩

end StatMech.Tiles.Diagram
