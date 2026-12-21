module

public import StatMech.FK.SquareStar
public import StatMech.FK.FillHoles
public import StatMech.Potts.LocalGluing

/-!
# Protecting the dual faces of an open disc

The union of vertex stars over a connected primal set is connected in the dual.
For the open Euclidean disc, this protects every bond incident to the disc without
rounding the radius or enlarging the disc to a square.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox

variable {m : ℕ}

/-- The four adjacent faces, with possible repetitions of the exterior face. -/
def vertexStar (x : Vertex m) : Set (Face m) :=
  {f | f = faceAt m x.val ∨ f = faceAt m (x.val.1, x.val.2 - 1) ∨
    f = faceAt m (x.val.1 - 1, x.val.2) ∨ f = faceAt m (x.val.1 - 1, x.val.2 - 1)}

theorem starFull_iff_subset {x : Vertex m} {S : Set (Face m)} :
    starFull S x ↔ vertexStar x ⊆ S := by
  constructor
  · rintro ⟨ha, hb, hc, hd⟩ _ (rfl | rfl | rfl | rfl)
    exacts [ha, hb, hc, hd]
  intro h
  exact ⟨h (.inl rfl), h (.inr (.inl rfl)), h (.inr (.inr (.inl rfl))),
    h (.inr (.inr (.inr rfl)))⟩

/-- The least face set containing the full star of every vertex in `U`. -/
def vertexStars (U : Set (Vertex m)) : Set (Face m) :=
  {f | ∃ x ∈ U, f ∈ vertexStar x}

theorem starFull_vertexStars {x : Vertex m} {U : Set (Vertex m)} (hx : x ∈ U) :
    starFull (vertexStars U) x :=
  starFull_iff_subset.mpr fun _ hf ↦ ⟨x, hx, hf⟩

/-- Adjacent primal vertices share a face, so their full stars belong to one dual component.
The statement includes vertices on the perimeter of the box. -/
theorem vertexStars_connected {U : Set (Vertex m)} (hU : (net m).ConnectedOn U) :
    (dualNet m).ConnectedOn (vertexStars U) := by
  rintro f ⟨x, hx, hxf⟩ g ⟨y, hy, hyg⟩
  let A := (dualNet m).inducedBonds (vertexStars U)
  let C := {z | (dualNet m).Linked A f z}
  have full (z : Vertex m) (hz : z ∈ U) : starFull C z ∨ starFull Cᶜ z := by
    apply star_full_or_compl_of_no_boundary
    rintro ⟨e, he, hze⟩
    have he' : e ∈ A := star_inside_of_full (starFull_vertexStars hz) hze
    have h := (dualNet m).edge_linked A he'
    exact mem_starBoundary.mp he ⟨fun hs ↦ Eq.trans hs h, fun hd ↦ Eq.trans hd (Eq.symm h)⟩
  have compat : (net m).Compatible ((net m).inducedBonds U) (starFull C) := by
    intro e he
    obtain ⟨hs, hd⟩ := (net m).mem_inducedBonds.mp he
    apply propext
    constructor
    · intro h
      refine (full _ hd).resolve_right fun hn ↦ ?_
      exact (mem_starInside.mp (star_inside_of_full (e := e) hn (.inr rfl))).1
        (mem_starInside.mp (star_inside_of_full (e := e) h (.inl rfl))).1
    intro h
    refine (full _ hs).resolve_right fun hn ↦ ?_
    exact (mem_starInside.mp (star_inside_of_full (e := e) hn (.inl rfl))).1
      (mem_starInside.mp (star_inside_of_full (e := e) h (.inr rfl))).1
  have hxc : starFull C x := (full x hx).resolve_right fun hn ↦
    starFull_iff_subset.mp hn hxf (show f ∈ C from rfl)
  have hyc := ((net m).eq_of_compatible _ compat (hU x hx y hy)).mp hxc
  exact starFull_iff_subset.mp hyc hyg

namespace Increasing
open SpinExhaustion

variable {v : ℝ}

/-- Precisely the faces touching at least one vertex in the disc. -/
def protectedFaces (v : ℝ) (m : ℕ) : Set (Face m) := vertexStars (disc v m)

theorem starFull_protectedFaces {x : Vertex m} (hx : x ∈ disc v m) :
    starFull (protectedFaces v m) x :=
  starFull_vertexStars hx

theorem origin_mem_protectedFaces (m : ℕ) (hv : 0 < v) :
    faceAt m (0, 0) ∈ protectedFaces v m :=
  (starFull_protectedFaces (show armOrigin m ∈ disc v m by
    simpa [disc, armOrigin, squarePoint] using hv)).1

theorem dual_mem_protectedFaces {e : Edge m} (he : e ∉ beyond v m) :
    (dualNet m).src e ∈ protectedFaces v m ∧ (dualNet m).dst e ∈ protectedFaces v m := by
  apply mem_starInside.mp
  by_cases hs : (net m).src e ∈ disc v m
  · exact star_inside_of_full (starFull_protectedFaces hs) (.inl rfl)
  have hd : (net m).dst e ∈ disc v m := by
    by_contra hn
    exact he (mem_filter.mpr ⟨mem_univ _, hs, hn⟩)
  exact star_inside_of_full (starFull_protectedFaces hd) (.inr rfl)

theorem none_notMem_protectedFaces (hm : v ≤ (m : ℝ)) : none ∉ protectedFaces v m := by
  rintro ⟨x, hx, h⟩
  have hx₁ : |(x.val.1 : ℝ)| < (m : ℝ) := by
    simpa [squarePoint] using (Complex.abs_re_le_norm _).trans_lt (lt_of_lt_of_le hx hm)
  have hx₂ : |(x.val.2 : ℝ)| < (m : ℝ) := by
    simpa [squarePoint] using (Complex.abs_im_le_norm _).trans_lt (lt_of_lt_of_le hx hm)
  have hb : |x.val.1| < (m : ℤ) ∧ |x.val.2| < (m : ℤ) := by exact_mod_cast And.intro hx₁ hx₂
  have ne (p : ℤ × ℤ) (hp : p ∈ cells m) : none ≠ faceAt m p := by simp [faceAt, hp]
  simp only [abs_lt] at hb
  rcases h with h | h | h | h <;> refine ne _ ?_ h <;>
    simp only [cells, mem_product, mem_Ico] <;> omega

private theorem disc_of_coord_le {x y : Vertex m} (hx : x ∈ disc v m)
    (h₁ : |y.val.1| ≤ |x.val.1|) (h₂ : |y.val.2| ≤ |x.val.2|) : y ∈ disc v m := by
  change ‖squarePoint 0 y.val‖ < v
  refine lt_of_le_of_lt ?_ hx
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_le_sqrt
  simp only [squarePoint, Nat.cast_zero, zero_add, div_one, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re,
    Complex.mul_I_im, neg_zero, add_zero]
  exact add_le_add (sq_le_sq.mpr (by exact_mod_cast h₁)) (sq_le_sq.mpr (by exact_mod_cast h₂))

private def depth (x : Vertex m) := x.val.1.natAbs + x.val.2.natAbs

private theorem inward_step (x : Vertex m) (hx : x ≠ armOrigin m) :
    ∃ y : Vertex m, depth y < depth x ∧ |y.val.1| ≤ |x.val.1| ∧ |y.val.2| ≤ |x.val.2| ∧
      (Forward x.val y.val ∨ Forward y.val x.val) := by
  have hb := x.property
  simp only [box, mem_product, mem_Icc] at hb
  have hn : x.val.1 ≠ 0 ∨ x.val.2 ≠ 0 := by
    by_contra! he
    exact hx (Subtype.ext (Prod.ext he.1 he.2))
  rcases hn with h | h
  · refine ⟨⟨(if x.val.1 < 0 then x.val.1 + 1 else x.val.1 - 1, x.val.2), ?_⟩, ?_⟩ <;>
      simp only [box, mem_product, mem_Icc, depth, Forward, abs_eq_max_neg, and_true] <;>
      split <;> omega
  refine ⟨⟨(x.val.1, if x.val.2 < 0 then x.val.2 + 1 else x.val.2 - 1), ?_⟩, ?_⟩ <;>
    simp only [box, mem_product, mem_Icc, depth, Forward, abs_eq_max_neg, true_and] <;>
    split <;> omega

private theorem linked_origin {x : Vertex m} (hx : x ∈ disc v m) :
    (net m).Linked ((net m).inducedBonds (disc v m)) x (armOrigin m) := by
  induction x using (measure (@depth m)).wf.induction with
  | h x ih =>
    by_cases ho : x = armOrigin m
    · rw [ho]
      rfl
    obtain ⟨y, hlt, h₁, h₂, hxy⟩ := inward_step x ho
    have hy := disc_of_coord_le hx h₁ h₂
    refine Eq.trans ?_ (ih y hlt hy)
    rcases hxy with h | h
    · exact (net m).edge_linked _ (e := ⟨(x, y), h⟩)
        ((net m).mem_inducedBonds.mpr ⟨hx, hy⟩)
    exact Eq.symm ((net m).edge_linked _ (e := ⟨(y, x), h⟩)
      ((net m).mem_inducedBonds.mpr ⟨hy, hx⟩))

/-- Moving either nonzero coordinate towards zero keeps the path inside the open disc. -/
theorem disc_connected (v : ℝ) (m : ℕ) : (net m).ConnectedOn (disc v m) :=
  fun _ hx _ hy ↦ Eq.trans (linked_origin hx) (Eq.symm (linked_origin hy))

theorem protectedFaces_connected (v : ℝ) (m : ℕ) :
    (dualNet m).ConnectedOn (protectedFaces v m) :=
  vertexStars_connected (disc_connected v m)

end Increasing
end StatMech.ThreeState.SquareBox
