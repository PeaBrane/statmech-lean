module

public import StatMech.FK.SquareDual

/-!
# Primal vertex stars at a dual cut

The primal edges with both faces in `S` form the interior edge set. Every endpoint of
such an edge either has all four faces in `S` or touches the cut. This includes the
perimeter, where missing neighbours give repeated occurrences of the exterior face.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox

variable {m : ℕ}

def starInside (S : Set (Face m)) : Finset (Edge m) :=
  univ.filter fun e ↦ (dualNet m).src e ∈ S ∧ (dualNet m).dst e ∈ S

def starBoundary (S : Set (Face m)) : Finset (Edge m) :=
  univ.filter fun e ↦ ¬ ((dualNet m).src e ∈ S ↔ (dualNet m).dst e ∈ S)

def starFull (S : Set (Face m)) (v : Vertex m) : Prop :=
  faceAt m v.val ∈ S ∧ faceAt m (v.val.1, v.val.2 - 1) ∈ S ∧
  faceAt m (v.val.1 - 1, v.val.2) ∈ S ∧ faceAt m (v.val.1 - 1, v.val.2 - 1) ∈ S

variable {S : Set (Face m)} {v : Vertex m} {e f : Edge m}

@[simp] theorem mem_starInside :
    e ∈ starInside S ↔ (dualNet m).src e ∈ S ∧ (dualNet m).dst e ∈ S := by
  simp [starInside]

@[simp] theorem mem_starBoundary :
    e ∈ starBoundary S ↔ ¬ ((dualNet m).src e ∈ S ↔ (dualNet m).dst e ∈ S) := by
  simp [starBoundary]

theorem star_not_inside_of_boundary (he : e ∈ starBoundary S) : e ∉ starInside S := by
  intro h
  obtain ⟨h₁, h₂⟩ := mem_starInside.mp h
  exact mem_starBoundary.mp he ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩

/-- Every incident edge of a vertex with all four faces in `S` is interior. -/
theorem star_inside_of_full (h : starFull S v) (hve : (net m).src e = v ∨ (net m).dst e = v) :
    e ∈ starInside S := by
  obtain ⟨hne, hse, hnw, hsw⟩ := h
  obtain ⟨⟨x, y⟩, hdir⟩ := e
  change x = v ∨ y = v at hve
  change Forward x.val y.val at hdir
  simp only [mem_starInside, dualNet, across]
  rcases hve with rfl | rfl
  · rcases hdir with ⟨hx, _⟩ | ⟨hx, _⟩
    · rw [ite_eq_left hx]
      exact ⟨hne, hse⟩
    rw [ite_eq_right (by omega)]
    exact ⟨hne, hnw⟩
  rcases hdir with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [ite_eq_left hx]
    rw [hx, hy, add_sub_cancel_right] at hnw hsw
    exact ⟨hnw, hsw⟩
  rw [ite_eq_right (by omega)]
  rw [hx, hy, add_sub_cancel_right] at hse hsw
  exact ⟨hse, hsw⟩

-- Extend the no-cut condition to the infinite grid. A missing edge has two exterior faces.
private theorem star_agree
    (h : ¬ ∃ b ∈ starBoundary S, (net m).src b = v ∨ (net m).dst b = v)
    (p q : ℤ × ℤ) (hpq : Forward p q) (hv : p = v.val ∨ q = v.val) :
    faceAt m p ∈ S ↔
      faceAt m (if q.1 = p.1 + 1 then (p.1, p.2 - 1) else (p.1 - 1, p.2)) ∈ S := by
  by_cases hb : p ∈ box m ∧ q ∈ box m
  · let b : Edge m := ⟨(⟨p, hb.1⟩, ⟨q, hb.2⟩), hpq⟩
    by_contra hn
    exact h ⟨b, mem_starBoundary.mpr hn, hv.imp (fun hp ↦ Subtype.ext hp)
      (fun hq ↦ Subtype.ext hq)⟩
  simp only [box, mem_product, mem_Icc] at hb
  unfold Forward at hpq
  have hp : p ∉ cells m := by
    simp only [cells, mem_product, mem_Ico]
    omega
  have ha : (if q.1 = p.1 + 1 then (p.1, p.2 - 1) else (p.1 - 1, p.2)) ∉ cells m := by
    split <;> simp only [cells, mem_product, mem_Ico] <;> omega
  simp only [faceAt, dite_eq_right hp, dite_eq_right ha]

/-- Without a cut edge at the vertex the four face memberships agree. It suffices
to compare across the east, north and west rays, which connect the four faces. -/
theorem star_full_or_compl_of_no_boundary
    (h : ¬ ∃ b ∈ starBoundary S, (net m).src b = v ∨ (net m).dst b = v) :
    starFull S v ∨ starFull Sᶜ v := by
  have he := star_agree h v.val (v.val.1 + 1, v.val.2) (.inl ⟨rfl, rfl⟩) (.inl rfl)
  have hn := star_agree h v.val (v.val.1, v.val.2 + 1) (.inr ⟨rfl, rfl⟩) (.inl rfl)
  have hw := star_agree h (v.val.1 - 1, v.val.2) v.val
    (.inl ⟨(sub_add_cancel _ _).symm, rfl⟩) (.inr rfl)
  simp only [↓reduceIte, sub_add_cancel] at he hw
  rw [ite_eq_right (show v.val.1 ≠ v.val.1 + 1 by omega)] at hn
  by_cases hne : faceAt m v.val ∈ S
  · exact .inl ⟨hne, he.mp hne, hn.mp hne, hw.mp (hn.mp hne)⟩
  exact .inr ⟨hne, mt he.mpr hne, mt hn.mpr hne, mt hw.mpr (mt hn.mpr hne)⟩

/-- An endpoint of an interior edge that is not strictly inside touches the cut. -/
theorem star_boundary_of_not_full (he : e ∈ starInside S) (hv : ¬ starFull S v)
    (hve : (net m).src e = v ∨ (net m).dst e = v) :
    ∃ b ∈ starBoundary S, (net m).src b = v ∨ (net m).dst b = v := by
  by_contra h
  have hc := (star_full_or_compl_of_no_boundary h).resolve_left hv
  exact (mem_starInside.mp (star_inside_of_full hc hve)).1 (mem_starInside.mp he).1

theorem star_boundary_of_mixed (he : e ∈ starInside S) (hf : f ∉ starInside S)
    (hve : (net m).src e = v ∨ (net m).dst e = v)
    (hvf : (net m).src f = v ∨ (net m).dst f = v) :
    ∃ b ∈ starBoundary S, (net m).src b = v ∨ (net m).dst b = v :=
  star_boundary_of_not_full he (fun h ↦ hf (star_inside_of_full h hvf)) hve

end StatMech.ThreeState.SquareBox
