module

public import Mathlib.Algebra.Order.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boxes and tiles in `ℤ^k × Y`

The horizontal box `[a, b)^k`, horizontal translations of `ℤ^k × Y`, and the tiles of side `n`,
which are the translates of the horizontal cube `[0, n)^k × {h}`.
-/

@[expose] public section
noncomputable section
open Finset

namespace StatMech.HalfSpace

variable {k : ℕ} {Y : Type*}

/-- The box `[a, b)^k`. -/
def box (k : ℕ) (a b : ℤ) : Finset (Fin k → ℤ) := Fintype.piFinset fun _ ↦ Ico a b

theorem mem_box {a b : ℤ} {x : Fin k → ℤ} : x ∈ box k a b ↔ ∀ i, a ≤ x i ∧ x i < b := by
  simp [box]

theorem card_box (a b : ℤ) : (box k a b).card = (b - a).toNat ^ k := by
  simp [box]

theorem card_box_cast {a b : ℤ} (h : a ≤ b) :
    ((box k a b).card : ℝ) = ((b : ℝ) - a) ^ k := by
  rw [card_box, Nat.cast_pow]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr h)

theorem box_subset {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') : box k a b ⊆ box k a' b' :=
  fun _ hx ↦ mem_box.mpr fun i ↦ ⟨ha.trans (mem_box.mp hx i).1, (mem_box.mp hx i).2.trans_le hb⟩

/-- The horizontal translation by `v`. -/
def slide (v : Fin k → ℤ) : (Fin k → ℤ) × Y ≃ (Fin k → ℤ) × Y :=
  (Equiv.addRight v).prodCongr (Equiv.refl Y)

@[simp] theorem slide_apply (v : Fin k → ℤ) (x : (Fin k → ℤ) × Y) :
    slide v x = (x.1 + v, x.2) := rfl

@[simp] theorem slide_symm_apply (v : Fin k → ℤ) (x : (Fin k → ℤ) × Y) :
    (slide v).symm x = (x.1 - v, x.2) := by
  rw [Equiv.symm_apply_eq]
  simp

/-- The horizontal cube `[0, n)^k` at height `h`. -/
def layer (k n : ℕ) (h : Y) : Finset ((Fin k → ℤ) × Y) := box k 0 n ×ˢ {h}

/-- The tile with index `b`: the translate of the horizontal cube by `n b`. -/
def tile (n : ℕ) (b : Fin k → ℤ) (h : Y) : Finset ((Fin k → ℤ) × Y) :=
  (layer k n h).map (slide ((n : ℤ) • b)).toEmbedding

theorem mem_tile {n : ℕ} {b : Fin k → ℤ} {h : Y} {x : (Fin k → ℤ) × Y} :
    x ∈ tile n b h ↔ (∀ i, n * b i ≤ x.1 i ∧ x.1 i < n * b i + n) ∧ x.2 = h := by
  simp only [tile, layer, mem_map_equiv, slide_symm_apply, mem_product, mem_box, mem_singleton,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem card_tile (n : ℕ) (b : Fin k → ℤ) (h : Y) : (tile n b h).card = n ^ k := by
  simp [tile, layer, card_box]

/-- A site lies in the tile whose index is the integer part of its position divided by `n`. -/
theorem mem_tile_iff {n : ℕ} (hn : 0 < n) {b : Fin k → ℤ} {h : Y} {x : (Fin k → ℤ) × Y} :
    x ∈ tile n b h ↔ (fun i ↦ x.1 i / n) = b ∧ x.2 = h := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [mem_tile, funext_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  rw [Int.ediv_eq_iff_of_pos hn']
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem tile_disjoint {n : ℕ} (hn : 0 < n) {b b' : Fin k → ℤ} {h h' : Y}
    (hne : (b, h) ≠ (b', h')) : Disjoint (tile n b h) (tile n b' h') := by
  refine disjoint_left.mpr fun x hx hx' ↦ hne ?_
  obtain ⟨h₁, h₂⟩ := (mem_tile_iff hn).mp hx
  obtain ⟨h₃, h₄⟩ := (mem_tile_iff hn).mp hx'
  rw [← h₁, ← h₂, ← h₃, ← h₄]

theorem tile_subset {n : ℕ} {l u : ℤ} {b : Fin k → ℤ} (hb : b ∈ box k l u) (h : Y) :
    tile n b h ⊆ box k (n * l) (n * u) ×ˢ {h} := by
  intro x hx
  obtain ⟨hx, hh⟩ := mem_tile.mp hx
  refine mem_product.mpr ⟨mem_box.mpr fun i ↦ ?_, mem_singleton.mpr hh⟩
  obtain ⟨hl, hu⟩ := mem_box.mp hb i
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  exact ⟨(mul_le_mul_of_nonneg_left hl hn).trans (hx i).1,
    (hx i).2.trans_le (by nlinarith [mul_le_mul_of_nonneg_left (show b i + 1 ≤ u from hu) hn])⟩

theorem index_mem_box {n : ℕ} (hn : 0 < n) {l u : ℤ} {x : Fin k → ℤ}
    (hx : x ∈ box k (n * l) (n * u)) : (fun i ↦ x i / n) ∈ box k l u := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine mem_box.mpr fun i ↦ ?_
  obtain ⟨hl, hu⟩ := mem_box.mp hx i
  exact ⟨(Int.le_ediv_iff_mul_le hn').mpr (by linarith),
    (Int.ediv_lt_iff_lt_mul hn').mpr (by linarith)⟩

/-- Translates of a set of radius `r` by different multiples of `2 r + 1` are disjoint. -/
theorem slide_disjoint {F : Finset ((Fin k → ℤ) × Y)} {r : ℕ} (hr : ∀ x ∈ F, ∀ i, |x.1 i| ≤ r)
    {a a' : Fin k → ℤ} (h : a ≠ a') :
    Disjoint (F.map (slide ((2 * r + 1 : ℤ) • a)).toEmbedding)
      (F.map (slide ((2 * r + 1 : ℤ) • a')).toEmbedding) := by
  refine disjoint_left.mpr fun x hx hx' ↦ h (funext fun i ↦ ?_)
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  obtain ⟨z, hz, he⟩ := mem_map.mp hx'
  have he : z.1 i + (2 * r + 1) * a' i = y.1 i + (2 * r + 1) * a i := by
    simpa using congrFun (congrArg Prod.fst he) i
  have h₁ := abs_le.mp (hr y hy i)
  have h₂ := abs_le.mp (hr z hz i)
  rcases lt_trichotomy (a i) (a' i) with hl | he | hl
  · nlinarith [show a i + 1 ≤ a' i from hl]
  · exact he
  · nlinarith [show a' i + 1 ≤ a i from hl]

end StatMech.HalfSpace
