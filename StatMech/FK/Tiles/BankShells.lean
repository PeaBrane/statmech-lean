module

public import StatMech.FK.Tiles.PatchGrid
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
import StatMech.FK.Tiles.CollarBox
import Mathlib.Data.Int.Interval

/-!
# Covering the small arcs over a mark by dyadic squares

Group arcs by their positive endpoint along the bank. At scale `d = 2^j` a square centered
`6d` steps along the bank catches the endpoints in `[4d, 8d)`. The opposite endpoint
is outside even an enlarged buffer. The enlarged buffers are disjoint four levels apart.
This gives a deterministic bound by local raw passage counts, before taking any moments.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M r i j : ℕ} {D : Diagram M} {f : Flag M} {v w : Tile M}

namespace BankShell

/-- Mesh unit for level `j`. -/
def scale (j : ℕ) : ℕ := 2 ^ j

theorem scale_pos (j : ℕ) : 0 < scale j := Nat.pow_pos (by decide)

/-- The levels used at cutoff `r` are exactly the ones whose first endpoint fits. -/
theorem level_iff : j < Nat.log 2 r - 1 ↔ 4 * scale j ≤ r := by
  have he : 4 * scale j = 2 ^ (j + 2) := by rw [pow_add, mul_comm]; rfl
  rw [he]
  by_cases hr : r = 0
  · simp [hr]
  rw [← Nat.le_log_iff_pow_le Nat.one_lt_two hr]
  omega

theorem cover {t : ℕ} (ht : 4 ≤ t) (hr : t ≤ r) :
    ∃ j < Nat.log 2 r - 1, 4 * scale j ≤ t ∧ t < 8 * scale j := by
  have hl := Nat.pow_log_le_self 2 (show t / 4 ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self Nat.one_lt_two (t / 4)
  rw [pow_succ] at hu
  refine ⟨Nat.log 2 (t / 4), level_iff.mpr ?_, ?_, ?_⟩ <;> unfold scale <;> omega

/-- Center on the positive ray of the bank in the frame of `f`. -/
def center (f : Flag M) (j : ℕ) : Tile M := place f (6 * (scale j : ℤ), 0)

/-- Square with core radius `2d` and buffer radius `4d`. -/
def patch (f : Flag M) (j : ℕ) : PassagePatch M := .square (center f j) (2 * scale j)

/-- An enlarged buffer with a further margin of width `d`. -/
def collar (f : Flag M) (j : ℕ) : Set (Tile M) := {v | Near (5 * scale j) (center f j) v}

theorem clearance (hv : v ∈ (patch f j).core) (hw : Near (2 * scale j) v w) :
    w ∈ (patch f j).buffer :=
  PassagePatch.square_clearance hv hw

theorem outer (hv : v ∈ (patch f j).buffer) (hw : Near (scale j) v w) :
    w ∈ collar f j := by
  change Near (5 * scale j) (center f j) w
  rw [show 5 * scale j = 2 * (2 * scale j) + scale j by omega]
  exact near_add hv hw

theorem buffer_subset : (patch f j).buffer ⊆ collar f j := by
  rintro v ⟨x, y, hx, hy, he⟩
  exact ⟨x, y, by omega, by omega, he⟩

/-- Even the square of radius `6d` around the patch center embeds in the torus. -/
theorem embedded (hM : 16 * r ≤ M) (hj : j < Nat.log 2 r - 1) (f : Flag M) :
    Set.InjOn (fun z : ℤ × ℤ ↦ move (center f j) z.1 z.2)
      {z | |z.1| ≤ 6 * (scale j : ℤ) ∧ |z.2| ≤ 6 * (scale j : ℤ)} := by
  have hs := level_iff.mp hj
  have hp := scale_pos j
  convert PassagePatch.square_embedded (s := 2 * scale j) (by omega) (center f j) using 1
  ext z
  simp only [Set.mem_ofPred_eq]
  omega

/-- Membership on the bank in the enlarged buffer forces positive longitudinal displacement.
The same restriction holds on the opposite bank, one tile further back in the frame. -/
theorem longitudinal (hM : 16 * r ≤ M) (hj : j < Nat.log 2 r - 1)
    {x y : ℤ} (hx : |x| ≤ 4 * r + 1) (hy : |y| ≤ 1) (hv : place f (x, y) ∈ collar f j) :
    (scale j : ℤ) ≤ x ∧ x ≤ 11 * scale j := by
  have hs := level_iff.mp hj
  have hp := scale_pos j
  obtain ⟨a, b, ha, hb, e⟩ := hv
  unfold center at e
  rw [abs_le] at hx hy
  have h := (place_near (R := 5 * (scale j : ℤ) + 1) e (by omega) (by omega)
    (by rw [← le_sub_iff_add_le, abs_le]; omega) (by rw [← le_sub_iff_add_le, abs_le]; omega)).1
  rw [abs_lt] at h
  omega

/-- All tiles of the enlarged buffer are in a fixed-ratio annulus around the mark. -/
theorem annulus (hM : 16 * r ≤ M) (hj : j < Nat.log 2 r - 1) (hv : v ∈ collar f j) :
    Near (11 * scale j) f.1 v ∧ ¬Near (scale j - 1) f.1 v := by
  have h₀ : place f (0, 0) = f.1 := congrArg Prod.fst (lift_zero f)
  constructor
  · rw [← h₀, show 11 * scale j = 6 * scale j + 5 * scale j by omega]
    exact near_add (y := center f j) (near_place (by rw [abs_le]; omega) (by simp)) hv
  intro h
  have hs := level_iff.mp hj
  have hp := scale_pos j
  obtain ⟨a, b, ha, hb, e⟩ := near_add hv (near_symm h)
  unfold center at e
  rw [← h₀] at e
  have hh := (place_near (R := 6 * (scale j : ℤ)) e (by omega) (by omega)
    (by rw [← le_sub_iff_add_le, abs_le]; omega) (by rw [← le_sub_iff_add_le, abs_le]; omega)).1
  rw [abs_lt] at hh
  omega

/-- Four residue classes of levels suffice to separate the enlarged buffers. -/
theorem disjoint (hM : 16 * r ≤ M) (hj : j < Nat.log 2 r - 1) (hij : i + 4 ≤ j)
    (f : Flag M) : Disjoint (collar f i) (collar f j) := by
  refine Set.disjoint_left.mpr fun v hi hv ↦ ?_
  have h := (annulus hM (show i < Nat.log 2 r - 1 by omega) hi).1
  have hle : 16 * scale i ≤ scale j := by
    rw [show 16 * scale i = 2 ^ (i + 4) by rw [pow_add, mul_comm]; rfl]
    exact Nat.pow_le_pow_right (by decide) hij
  have hp := scale_pos i
  obtain ⟨a, b, ha, hb, e⟩ := h
  exact (annulus hM hj hv).2 ⟨a, b, by omega, by omega, e⟩

/-- Equal colors at distinct levels give disjoint buffers even after enlargement. -/
theorem disjoint_of_mod_eq (hM : 16 * r ≤ M) (hi : i < Nat.log 2 r - 1)
    (hj : j < Nat.log 2 r - 1) (hc : i % 4 = j % 4) (hne : i ≠ j) (f : Flag M) :
    Disjoint (collar f i) (collar f j) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact disjoint hM hj (by omega) f
  exact (disjoint hM hi (i := j) (by omega) f).symm

theorem positive_mem {t : ℤ} (hl : 4 * (scale j : ℤ) ≤ t) (hu : t < 8 * scale j) :
    (along f t).1 ∈ (patch f j).core := by
  rw [along_eq_lift]
  change Near (2 * scale j) (place f (6 * (scale j : ℤ), 0)) (place f (t, 0))
  exact near_place (by rw [abs_le]; omega) (by simp)

theorem negative_out (hM : 16 * r ≤ M) (hj : j < Nat.log 2 r - 1) {a : ℕ} (ha : a < r) :
    (along f (-a)).1 ∉ collar f j := by
  rw [along_eq_lift]
  intro hv
  have hp := scale_pos j
  have := longitudinal (f := f) (x := -(a : ℤ)) (y := 0) hM hj
    (by rw [abs_le]; omega) (by simp) hv
  omega

end BankShell

/-- Each arc over a mark either ends at one of the first three positive flags or crosses a
dyadic square. The other endpoint witnesses exit from the buffer. -/
theorem Over.bankShell {S : Finset (Flag M)} (h : D.Over r S f) (hM : 16 * r ≤ M) :
    (∃ b ∈ range 3, along f ((b : ℤ) + 1) ∈ S) ∨
    ∃ j ∈ range (Nat.log 2 r - 1), (BankShell.patch f j).Crosses S := by
  obtain ⟨-, a, b, ha, hb, hneg, hpos, -⟩ := h
  by_cases hsmall : b < 3
  · exact .inl ⟨b, mem_range.mpr hsmall, hpos⟩
  obtain ⟨j, hj, hl, hu⟩ := BankShell.cover (t := b + 1) (r := r) (by omega) (by omega)
  exact .inr ⟨j, mem_range.mpr hj, ⟨_, hpos, BankShell.positive_mem (by omega) (by omega)⟩,
    _, hneg, fun hv ↦ BankShell.negative_out hM hj ha (BankShell.buffer_subset hv)⟩

/-- In a regular diagram, only the straight wall of the mark passes through a collar.
This describes both banks, with coordinates measured along the chosen bank. -/
theorem BankShell.wall_iff (hD : D.Regular r) (hf : D.Mark f) (hj : j < Nat.log 2 r - 1)
    {g : Flag M} (hg : g.1 ∈ collar f j) :
    D.wall g ↔ ∃ k : ℤ, (scale j : ℤ) ≤ k ∧ k ≤ 11 * scale j ∧
      (g = along f k ∨ g = opp (along f k)) := by
  have hs := level_iff.mp hj
  constructor
  · intro hw
    obtain ⟨a, b, ha, hb, e⟩ := (annulus hD.size hj hg).1
    obtain ⟨k, hk, he⟩ := hD.straight f g hf.1 hw ⟨a, b, by omega, by omega, e⟩
    have bounds : (scale j : ℤ) ≤ k ∧ k ≤ 11 * scale j := by
      rcases he with rfl | rfl
      · rw [along_eq_lift] at hg
        exact longitudinal (f := f) (y := 0) hD.size hj hk (by simp) hg
      rw [opp_along_eq_lift] at hg
      exact longitudinal (f := f) (y := -1) hD.size hj hk (by simp) hg
    exact ⟨k, bounds.1, bounds.2, he⟩
  rintro ⟨k, hl, hu, he⟩
  have hp := scale_pos j
  have hw := hD.mark_tip f hf k (by omega) (by omega)
  rcases he with rfl | rfl
  · exact hw
  rwa [hD.wall_opp]

/-- The chosen bank has no further mark in the interval traversed by a collar. -/
theorem BankShell.no_mark (hD : D.Regular r) (hf : D.Mark f) (hj : j < Nat.log 2 r - 1)
    {k : ℤ} (hl : (scale j : ℤ) ≤ k) (hu : k ≤ 11 * scale j) : ¬D.Mark (along f k) := by
  have hs := level_iff.mp hj
  have hp := scale_pos j
  exact hD.mark_mark f hf k (by omega) (by rw [abs_le]; omega)

/-- Marked steps are excluded from the entire collar. -/
theorem BankShell.source_none (hD : D.Regular r) (hf : D.Mark f) (hj : j < Nat.log 2 r - 1)
    {g : Flag M} (hg : g.1 ∈ collar f j) : D.source g = none := by
  by_contra h
  have hs := level_iff.mp hj
  obtain ⟨a, b, ha, hb, e⟩ := (annulus hD.size hj hg).1
  have hn : Near (4 * r) f.1 g.1 := ⟨a, b, by omega, by omega, e⟩
  exact Bool.noConfusion (hf.1.symm.trans (hD.source_far g f h (near_symm hn)).1)

/-- At most three inner arcs and one passage count per dyadic level suffice, for every choice
of switches. Regular diagrams supply both the size and the wall symmetry hypotheses. -/
theorem arcsOver_le_bankShells [NeZero M] (hM : 16 * r ≤ M) (hw : ∀ f, D.wall (opp f) = D.wall f)
    (σ : Tile M → Bool) (f : Flag M) :
    D.arcsOver r σ f ≤
      3 + ∑ j ∈ range (Nat.log 2 r - 1), D.patchCount (BankShell.patch f j) σ := by
  let inner := (range 3).image fun b : ℕ ↦ D.strand σ (along f ((b : ℤ) + 1))
  let sets := fun j ↦ (D.strands σ).filter (BankShell.patch f j).Crosses
  have hc : #inner ≤ 3 := card_image_le.trans (card_range _).le
  refine le_trans (b := #(inner ∪ (range (Nat.log 2 r - 1)).biUnion sets)) (card_le_card ?_)
    ((card_union_le _ _).trans (Nat.add_le_add hc card_biUnion_le))
  intro S hS
  obtain ⟨hs, ho⟩ := mem_filter.mp hS
  rcases Over.bankShell ho hM with ⟨b, hb, he⟩ | ⟨j, hj, hv⟩
  · exact mem_union_left _ (mem_image.mpr ⟨b, hb, (strand_eq_iff hw hs).mpr he⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hs, hv⟩⟩)

namespace BankShell

variable {σ τ : Tile M → Bool} {k : ℕ}

/-- Each disjoint raw crossing uses a distinct flag in the core. This gives a bound at
fixed mesh scales independent of the size of the torus. -/
theorem rawPassages_le (h : D.rawPassages (patch f j) σ k) : k ≤ 4 * (4 * scale j + 1) ^ 2 := by
  obtain ⟨A, hk, hd, hc⟩ := h
  let I := Icc (-(2 * (scale j : ℤ))) (2 * (scale j : ℤ))
  let core := (I ×ˢ I).image fun z ↦ move (center f j) z.1 z.2
  have hI : #I = 4 * scale j + 1 := by rw [Int.card_Icc]; omega
  have hrep : ∀ S ∈ A, ∃ g ∈ S, g.1 ∈ core := by
    intro S hS
    obtain ⟨g, hg, _, _, ⟨x, y, hx, hy, he⟩, -⟩ := hc S hS
    refine ⟨g, hg, mem_image.mpr ⟨(x, y), mem_product.mpr ?_, he.symm⟩⟩
    rw [abs_le] at hx hy
    simp only [I, mem_Icc]
    omega
  choose! rep hmem hcore using hrep
  calc
    k ≤ #A := hk
    _ ≤ #(core ×ˢ (univ : Finset (Fin 4))) := by
      refine card_le_card_of_injOn rep (fun S hs ↦
        mem_product.mpr ⟨hcore S hs, mem_univ _⟩) ?_
      intro S hs T ht e
      by_contra hne
      exact disjoint_left.mp (hd hs ht hne) (hmem S hs) (e.symm ▸ hmem T ht)
    _ ≤ 4 * (4 * scale j + 1) ^ 2 := by
      rw [card_product, card_univ, Fintype.card_fin, mul_comm, sq, ← hI, ← card_product]
      exact Nat.mul_le_mul_left _ card_image_le

/-- Maximum number of flag-disjoint raw crossings, determined by the switches in the buffer. -/
def rawCount (D : Diagram M) (f : Flag M) (j : ℕ) (σ : Tile M → Bool) : ℕ :=
  Nat.findGreatest (D.rawPassages (patch f j) σ) (4 * (4 * scale j + 1) ^ 2)

/-- The raw count has exactly the tail events of the disjoint passage definition. -/
theorem le_rawCount : k ≤ rawCount D f j σ ↔ D.rawPassages (patch f j) σ k := by
  constructor
  · intro hk
    have h₀ : D.rawPassages (patch f j) σ 0 := ⟨∅, by simp⟩
    obtain ⟨A, ha, hA⟩ := Nat.findGreatest_spec (rawPassages_le h₀) h₀
    exact ⟨A, hk.trans ha, hA⟩
  intro h
  exact Nat.le_findGreatest (rawPassages_le h) h

theorem rawCount_congr (he : ∀ t ∈ (patch f j).buffer, σ t = τ t) :
    rawCount D f j σ = rawCount D f j τ := by
  apply Nat.le_antisymm
  · exact le_rawCount.mpr ((rawPassages_congr he _).mp (le_rawCount.mp le_rfl))
  exact le_rawCount.mpr ((rawPassages_congr he _).mpr (le_rawCount.mp le_rfl))

/-- Changing switches in a different collar of the same color leaves this count unchanged. -/
theorem rawCount_eq_of_exterior (hM : 16 * r ≤ M) (hi : i < Nat.log 2 r - 1)
    (hj : j < Nat.log 2 r - 1) (hc : i % 4 = j % 4) (hne : i ≠ j)
    (he : ∀ t ∉ collar f j, σ t = τ t) : rawCount D f i σ = rawCount D f i τ := by
  have hd := disjoint_of_mod_eq hM hi hj hc hne f
  exact rawCount_congr fun t ht ↦ he t (Set.disjoint_left.mp hd (buffer_subset ht))

theorem patchCount_le_rawCount [NeZero M] (hw : ∀ f, D.wall (opp f) = D.wall f) :
    D.patchCount (patch f j) σ ≤ rawCount D f j σ :=
  le_rawCount.mpr (rawPassages_of_patchCount hw le_rfl)

end BankShell

/-- A majorant by local counts for iteration of exterior-conditional passage estimates.
The number of levels is bounded by `Nat.log 2 r`, and four colors separate their collars. -/
theorem arcsOver_le_rawCounts [NeZero M] (hD : D.Regular r) (σ : Tile M → Bool) (f : Flag M) :
    D.arcsOver r σ f ≤ 3 + ∑ j ∈ range (Nat.log 2 r - 1), BankShell.rawCount D f j σ :=
  (arcsOver_le_bankShells hD.size hD.wall_opp σ f).trans
    (Nat.add_le_add_left (sum_le_sum fun _ _ ↦ BankShell.patchCount_le_rawCount hD.wall_opp) _)

end StatMech.Tiles.Diagram
