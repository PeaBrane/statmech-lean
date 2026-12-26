module

public import StatMech.FK.Tiles.SlitComparison

/-!
# A gap on every bank

For fixed mesh the supporting boxes cannot occupy a whole row or column once the torus
is sufficiently large. Their centres need not be close to each other.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {J R : ℕ}

private theorem missing_coordinate (v : Fin J → ZMod M) (h : J * (2 * R + 1) < M) :
    ∃ x : ZMod M, ∀ j (a : ℤ), |a| ≤ R → x ≠ v j + a := by
  let f : Fin J × Fin (2 * R + 1) → ZMod M := fun p ↦ v p.1 + p.2.val - R
  have hc : #(univ.image f) < #(univ : Finset (ZMod M)) :=
    card_image_le.trans_lt (by simpa [ZMod.card] using h)
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨x, fun j a ha hxa ↦ hx (mem_image.mpr ?_)⟩
  rw [abs_le] at ha
  refine ⟨(j, ⟨(a + R).toNat, by omega⟩), mem_univ _, ?_⟩
  have he : (((a + R).toNat : ℕ) : ZMod M) = (a : ZMod M) + R := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    rfl
  simp only [f, he, hxa]
  ring

/-- A union of boxes with total projected width smaller than the period precludes an
unbroken wall on any bank. -/
theorem finiteSlits_of_boxes {D : Diagram M} (v : Fin J → Tile M)
    (h : J * (2 * R + 1) < M) (hs : ∀ f, D.wall f → ∃ j, Near R (v j) f.1) :
    D.FiniteSlits := by
  obtain ⟨x, hx⟩ := missing_coordinate (fun j ↦ (v j).1) h
  obtain ⟨y, hy⟩ := missing_coordinate (fun j ↦ (v j).2) h
  suffices hit : ∀ f : Flag M, ∃ k : ℕ, (along f k).1.1 = x ∨ (along f k).1.2 = y by
    intro f _
    obtain ⟨k, hk⟩ := hit f
    refine ⟨k, Bool.eq_false_iff.mpr fun hw ↦ ?_⟩
    obtain ⟨j, a, b, ha, hb, he⟩ := hs _ hw
    rw [he] at hk
    exact hk.elim (fun e ↦ hx j a ha e.symm) (fun e ↦ hy j b hb e.symm)
  rintro ⟨⟨a, b⟩, i⟩
  fin_cases i
  · exact ⟨(y - b).val, .inr (by simp [along, dir, move])⟩
  · exact ⟨(a - x).val, .inl (by simp [along, dir, move])⟩
  · exact ⟨(b - y).val, .inr (by simp [along, dir, move])⟩
  · exact ⟨(x - a).val, .inl (by simp [along, dir, move])⟩

end StatMech.Tiles.Diagram
