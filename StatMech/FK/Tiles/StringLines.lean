module

public import StatMech.FK.Tiles.BoxFrame
public import StatMech.FK.Tiles.LiftSeams
import StatMech.FK.Tiles.FiniteCover
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Choosing a seam away from straight runs of strings

Count vertex lines carrying a nonzero string in any term, ignoring transverse crossings.
Each box reflection at most doubles this count. Reducing the forbidden coordinates modulo
the half-period excludes strings on both seams at once, even for strings outside the chart
used for walls, sources, points and box centers.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} {a : Bool} {f : Flag M}

namespace Seam

/-- Vertex coordinate of a side parallel to the cut. For such sides the normal component
of the flag direction is nonzero. A positive component selects the higher vertex line. -/
def line (a : Bool) (f : Flag M) : ZMod M :=
  normal a f.1 + if normal a (dir f.2) = 1 then 1 else 0

/-- Only a parallel reflection changes the coordinate of a line. -/
def mirrorLine (a b : Bool) (k z : ZMod M) : ZMod M := if a = b then 2 * k - z else z

theorem line_mirror (b : Bool) (k : ZMod M) (hf : normal a (dir f.2) ≠ 0) :
    normal a (dir (mirror b k f).2) ≠ 0 ∧ line a (mirror b k f) = mirrorLine a b k (line a f) := by
  obtain ⟨t, d⟩ := f
  cases a <;> cases b <;> fin_cases d <;>
    simp [line, normal, dir, mirror, mirrorLine] at hf ⊢ <;> ring

theorem line_opp (a : Bool) (f : Flag M) : line a (opp f) = line a f := by
  obtain ⟨t, d⟩ := f
  cases a <;> fin_cases d <;> simp [line, normal, dir, opp, move]

end Seam

variable [NeZero M]

namespace Seam

/-- The two periodic seams have one common residue modulo the half-period. -/
theorem onCut_line (he : Even M) {lower : Bool} {c : ℤ} (h : OnCut a (key M lower c) f) :
    normal a (dir f.2) ≠ 0 ∧ ((line a f).val : ℤ) % (M / 2 : ℕ) = c % (M / 2 : ℕ) := by
  have hd : normal a (dir f.2) ≠ 0 := by
    obtain ⟨t, d⟩ := f
    cases a <;> fin_cases d <;> simp [normal, dir, OnCut, Half, opp, move] at h ⊢
  have hm := (line_mirror a (key M lower c) hd).2
  rw [mirror_of_onCut he h, line_opp, mirrorLine, ite_eq_left rfl, double_key he] at hm
  refine ⟨hd, Int.ModEq.mul_left_cancel' (by decide : (2 : ℤ) ≠ 0) ?_⟩
  rw [show 2 * ((M / 2 : ℕ) : ℤ) = M by obtain ⟨m, hm⟩ := he; omega,
    ← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, Int.cast_ofNat]
  linear_combination hm

end Seam

namespace Comb

/-- Coordinates of occupied parallel lines, taking the union over the whole combination. -/
def stringLines (N : Comb M) (a : Bool) : Finset (ZMod M) :=
  univ.filter fun z ↦ ∃ q ∈ N, ∃ f, q.2.string f ≠ 0 ∧ Seam.normal a (dir f.2) ≠ 0 ∧
    Seam.line a f = z

theorem mem_stringLines {N : Comb M} {z : ZMod M} :
    z ∈ N.stringLines a ↔ ∃ q ∈ N, ∃ f, q.2.string f ≠ 0 ∧ Seam.normal a (dir f.2) ≠ 0 ∧
      Seam.line a f = z := by
  simp only [stringLines, mem_filter, mem_univ, true_and]

theorem stringLines_join (A B : Comb M) (a b : Bool) (k : ZMod M) :
    (A.join b k B).stringLines a ⊆ A.stringLines a ∪ B.stringLines a := by
  intro z hz
  obtain ⟨q, hq, f, hs, hd, rfl⟩ := mem_stringLines.mp hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_join_iff.mp hq
  by_cases h : Half b k f.1
  · exact mem_union_left _ (mem_stringLines.mpr ⟨x, hx, f, by simpa [Diagram.join, h] using hs,
      hd, rfl⟩)
  exact mem_union_right _ (mem_stringLines.mpr ⟨y, hy, f, by simpa [Diagram.join, h] using hs,
    hd, rfl⟩)

theorem stringLines_reflect (N : Comb M) (a b : Bool) (k : ZMod M) :
    (N.reflect b k).stringLines a ⊆ (N.stringLines a).image (Seam.mirrorLine a b k) := by
  intro z hz
  obtain ⟨q, hq, f, hs, hd, rfl⟩ := mem_stringLines.mp hz
  obtain ⟨x, hx, rfl⟩ := mem_reflect_iff.mp hq
  obtain ⟨hd', _⟩ := Seam.line_mirror b k hd
  refine mem_image.mpr ⟨_, mem_stringLines.mpr ⟨x, hx, mirror b k f, hs, hd', rfl⟩, ?_⟩
  rw [← (Seam.line_mirror b k hd').2, mirror_mirror]

/-- Forbidden residues for rounding, including strings along the opposite seam. -/
def stringResidues (N : Comb M) (a : Bool) : Finset ℤ :=
  (N.stringLines a).image fun z ↦ (z.val : ℤ) % (M / 2 : ℕ)

theorem string_eq_zero_of_avoiding {N : Comb M} (he : Even M) {c : ℤ}
    (hc : c % (M / 2 : ℕ) ∉ N.stringResidues a) (lower : Bool) :
    ∀ q ∈ N, ∀ f, OnCut a (Seam.key M lower c) f → q.2.string f = 0 := by
  intro q hq f hf
  by_contra hs
  obtain ⟨hd, hz⟩ := Seam.onCut_line he hf
  exact hc (mem_image.mpr ⟨_, mem_stringLines.mpr ⟨q, hq, f, hs, hd, rfl⟩, hz⟩)

/-- One bounded displacement avoids strings simultaneously for all terms and either
choice of half. No control of the lengths of runs or their absolute positions is required. -/
theorem round_string {N : Comb M} {F : ℕ} (he : Even M) (u : ℝ)
    (hF : (N.stringLines a).card ≤ F) (hM : F < M / 2) :
    ∃ c : ℤ, |(c : ℝ) - u| ≤ (F : ℝ) + 1 ∧
      ∀ lower, ∀ q ∈ N, ∀ f, OnCut a (Seam.key M lower c) f → q.2.string f = 0 := by
  have hcard : (N.stringResidues a).card ≤ F := card_image_le.trans hF
  obtain ⟨c, hc, herr⟩ := CutTemplate.round_avoiding u (N.stringResidues a)
    (m := (M / 2 : ℕ)) (.inr (by exact_mod_cast hcard.trans_lt hM))
  exact ⟨c, herr.trans (by gcongr), string_eq_zero_of_avoiding he hc⟩

end Comb

namespace BoxFrame

variable (p : BoxFrame M)

private theorem stringLines_restrict (S : p.ι → Prop) [DecidablePred S] (a : Bool) :
    (p.boxes.restrict S).terms.stringLines a ⊆ p.terms.stringLines a := by
  intro z hz
  obtain ⟨q, hq, f, hs, hd, rfl⟩ := Comb.mem_stringLines.mp hz
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
  exact Comb.mem_stringLines.mpr ⟨_, p.perm.mem_iff.mpr (List.mem_map.mpr
    ⟨p.boxes.extend S x, by simp, rfl⟩), f, hs, hd, rfl⟩

/-- In either child, every occupied line is an old line or the mirror of an old line.
This inclusion needs no clearance hypothesis on the chosen cut. -/
theorem stringLines_child (s : Seam M) (side a : Bool) :
    (p.child s side).terms.stringLines a ⊆ p.terms.stringLines a ∪
      (p.terms.stringLines a).image (Diagram.Seam.mirrorLine a s.1 s.2) := by
  have hr (S : p.ι → Prop) [DecidablePred S] :=
    (Comb.stringLines_reflect (p.boxes.restrict S).terms a s.1 s.2).trans
      (image_subset_image (p.stringLines_restrict S a))
  let S := p.boxes.inside s.1 s.2
  let T := fun i ↦ ¬S i
  let L := (p.boxes.restrict S).terms
  let U := (p.boxes.restrict T).terms
  cases side
  · have e : (p.child s false).terms = L.join s.1 s.2 (L.reflect s.1 s.2) := rfl
    rw [e]
    exact (Comb.stringLines_join L (L.reflect s.1 s.2) a s.1 s.2).trans
      (union_subset_union (p.stringLines_restrict S a) (hr S))
  have e : (p.child s true).terms = (U.reflect s.1 s.2).join s.1 s.2 U := rfl
  rw [e, union_comm]
  exact (Comb.stringLines_join (U.reflect s.1 s.2) U a s.1 s.2).trans
    (union_subset_union (hr T) (p.stringLines_restrict T a))

theorem card_stringLines_child (s : Seam M) (side a : Bool) :
    ((p.child s side).terms.stringLines a).card ≤ 2 * (p.terms.stringLines a).card := by
  rw [two_mul]
  exact (card_le_card (p.stringLines_child s side a)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- The bound depends only on the root and the depth, uniformly in the chosen cuts,
their orientations and the size of the torus. -/
theorem card_stringLines_node (cut : List Bool → Seam M) (h : List Bool) (a : Bool) :
    ((p.node cut h).terms.stringLines a).card ≤ 2 ^ h.length * (p.terms.stringLines a).card := by
  induction h with
  | nil => simp [node]
  | cons side h ih =>
    rw [node, List.length_cons, pow_succ', mul_assoc]
    exact ((p.node cut h).card_stringLines_child (cut h) side a).trans (Nat.mul_le_mul_left 2 ih)

open StatMech.Tiles.Diagram.Seam

/-- The chart and margin tests for everything except strings along the seam. -/
structure Clearance (r B : ℕ) (a : Bool) (c : ℤ) : Prop where
  room : (B : ℤ) + |c| + 4 * r + 5 ≤ (M / 2 : ℕ)
  centers : ∀ i, Away a c B (4 * r + 5) (p.boxes.center i)
  flags : ∀ q ∈ p.terms, ∀ f, q.2.wall f = true ∨ q.2.source f ≠ none →
    Away a c B (4 * r + 3) f.1
  points : ∀ q ∈ p.terms, ∀ v, q.2.Point v → Away a c B (4 * r + 3) v

variable {p} {F r B : ℕ}

theorem Clearance.clear {c : ℤ} (h : p.Clearance r B a c) (he : Even M) (lower : Bool)
    (hs : ∀ q ∈ p.terms, ∀ f, OnCut a (key M lower c) f → q.2.string f = 0) :
    p.Clear r (a, key M lower c) := by
  have hM : (B : ℤ) + |c| + (4 * r + 1 : ℕ) + 2 ≤ (M / 2 : ℕ) := by
    have := h.room
    omega
  refine ⟨margin he lower h.room h.centers, fun q hq ↦ ⟨hs q hq, ?_, ?_⟩⟩
  · intro f g hg hn
    have hfg : ¬(q.2.wall f = true ∨ q.2.source f ≠ none) := fun hf ↦
      not_near he lower hM (h.flags q hq f hf) hg hn
    simpa using hfg
  · intro v g hg hn hv
    exact not_near he lower hM (h.points q hq v hv) hg hn

/-- Round a single cut within its buffer. The same coordinate works for both choices of
retained half, and `Clear.axis` gives the step on the actual children. -/
theorem round_clear (he : Even M) (u : ℝ) (hF : (p.terms.stringLines a).card ≤ F)
    (hM : F < M / 2) (h : ∀ c : ℤ, |(c : ℝ) - u| ≤ (F : ℝ) + 1 → p.Clearance r B a c) :
    ∃ c : ℤ, |(c : ℝ) - u| ≤ (F : ℝ) + 1 ∧ ∀ lower, p.Clear r (a, key M lower c) := by
  obtain ⟨c, hc, hs⟩ := Comb.round_string he u hF hM
  exact ⟨c, hc, fun lower ↦ (h c hc).clear he lower (hs lower)⟩

/-- Choose the next seam after an arbitrary history. The needed buffer can be fixed
before choosing the previous cuts, using only their number and a root line bound. -/
theorem round_clear_node (cut : List Bool → Seam M) (h : List Bool) (he : Even M) (u : ℝ)
    (hF : (p.terms.stringLines a).card ≤ F) (hM : 2 ^ h.length * F < M / 2)
    (hc : ∀ c : ℤ, |(c : ℝ) - u| ≤ ((2 ^ h.length * F : ℕ) : ℝ) + 1 →
      (p.node cut h).Clearance r B a c) :
    ∃ c : ℤ, |(c : ℝ) - u| ≤ ((2 ^ h.length * F : ℕ) : ℝ) + 1 ∧
      ∀ lower, (p.node cut h).Clear r (a, key M lower c) :=
  round_clear he u ((p.card_stringLines_node cut h a).trans (Nat.mul_le_mul_left _ hF)) hM hc

end BoxFrame

end StatMech.Tiles.Diagram
