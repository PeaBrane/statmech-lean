module

public import StatMech.FK.SquareSize
public import StatMech.FK.FillHoles
public import StatMech.FK.SquareStar
public import StatMech.Potts.LocalGluing
import Mathlib.Tactic.Linarith

/-!
# The exterior of a square in the finite dual

Every exterior cell can move horizontally away from the origin without re-entering the
square. For a region avoiding the exterior, a full star or an interior bond has two
adjacent faces in the square. This excludes its corners and yields an open disc bound.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox.Increasing
open SpinExhaustion

/-- The unbounded face and all cells outside the square of radius `r`. -/
def exteriorSeeds (r m : ℕ) : Set (Face m) :=
  {f | match f with
    | none => True
    | some p => p.val ∉ cells r}

theorem none_mem_exteriorSeeds (r m : ℕ) : none ∈ exteriorSeeds r m := trivial

variable {m r : ℕ} {R : ℝ} {S : Set (Face m)}

theorem faceAt_mem_exteriorSeeds {p : ℤ × ℤ} (hp : p ∉ cells r) :
    faceAt m p ∈ exteriorSeeds r m := by
  unfold faceAt
  split
  · exact hp
  exact none_mem_exteriorSeeds r m

private theorem horizontal_step (x y : ℤ) (hx : -(m : ℤ) ≤ x ∧ x ≤ m)
    (hy : -(m : ℤ) ≤ y ∧ y < m) (hp : (x, y) ∉ cells r) (hq : (x - 1, y) ∉ cells r) :
    (dualNet m).Linked ((dualNet m).inducedBonds (exteriorSeeds r m))
      (faceAt m (x, y)) (faceAt m (x - 1, y)) := by
  have ha : (x, y) ∈ box m := by simp only [box, mem_product, mem_Icc]; omega
  have hb : (x, y + 1) ∈ box m := by simp only [box, mem_product, mem_Icc]; omega
  let e : Edge m := ⟨(⟨(x, y), ha⟩, ⟨(x, y + 1), hb⟩), .inr ⟨rfl, rfl⟩⟩
  have hd : (dualNet m).dst e = faceAt m (x - 1, y) := by simp [dualNet, e, across]
  rw [← hd]
  apply (dualNet m).edge_linked _ (e := e)
  rw [Network.mem_inducedBonds, hd]
  exact ⟨faceAt_mem_exteriorSeeds hp, faceAt_mem_exteriorSeeds hq⟩

private theorem seed_linked_none (m : ℕ) (p : ℤ × ℤ) (hp : p ∉ cells r) :
    (dualNet m).Linked ((dualNet m).inducedBonds (exteriorSeeds r m)) (faceAt m p) none := by
  induction p using (measure fun p : ℤ × ℤ ↦ ((m : ℤ) - |p.1| + 1).toNat).wf.induction with
  | h p ih =>
    by_cases hm : p ∈ cells m
    · obtain ⟨x, y⟩ := p
      simp only [cells, mem_product, mem_Ico] at hm
      by_cases h : x < 0
      · have hq : (x - 1, y) ∉ cells r := by
          simp only [cells, mem_product, mem_Ico] at hp ⊢
          omega
        refine Eq.trans (horizontal_step x y (by omega) hm.2 hp hq) (ih (x - 1, y) ?_ hq)
        change ((m : ℤ) - |x - 1| + 1).toNat < ((m : ℤ) - |x| + 1).toNat
        simp only [abs_eq_max_neg]
        omega
      have hq : (x + 1, y) ∉ cells r := by
        simp only [cells, mem_product, mem_Ico] at hp ⊢
        omega
      have hs := horizontal_step (x + 1) y (by omega) hm.2 hq (by simpa using hp)
      rw [add_sub_cancel_right] at hs
      refine Eq.trans (Eq.symm hs) (ih (x + 1, y) ?_ hq)
      change ((m : ℤ) - |x + 1| + 1).toNat < ((m : ℤ) - |x| + 1).toNat
      simp only [abs_eq_max_neg]
      omega
    rw [faceAt, dite_eq_right hm]
    rfl

/-- Each seed reaches the unbounded face using only bonds between seeds. -/
theorem exteriorSeeds_connected (r m : ℕ) : (dualNet m).ConnectedOn (exteriorSeeds r m) := by
  have out : ∀ f ∈ exteriorSeeds r m,
      (dualNet m).Linked ((dualNet m).inducedBonds (exteriorSeeds r m)) f none := by
    rintro (_ | f) hf
    · rfl
    rw [← faceAt_some.mpr (rfl : f.val = f.val)]
    exact seed_linked_none m f.val hf
  exact fun x hx y hy ↦ Eq.trans (out x hx) (Eq.symm (out y hy))

theorem mem_cells_of_avoids_seeds (hd : Disjoint S (exteriorSeeds r m)) {p : ℤ × ℤ}
    (hp : faceAt m p ∈ S) : p ∈ cells r := by
  by_contra h
  exact Set.disjoint_left.mp hd hp (faceAt_mem_exteriorSeeds h)

private theorem disc_of_adjacent_cells (hR : 0 ≤ R) (hr : 2 * (r : ℝ) ^ 2 ≤ R ^ 2)
    {v : Vertex m} (hp : v.val ∈ cells r)
    (hq : (v.val.1, v.val.2 - 1) ∈ cells r ∨ (v.val.1 - 1, v.val.2) ∈ cells r) :
    v ∈ disc R m := by
  simp only [cells, mem_product, mem_Ico] at hp hq
  have hs : |v.val.1| ^ 2 + |v.val.2| ^ 2 < 2 * (r : ℤ) ^ 2 := by
    rw [two_mul]
    rcases hq with h | h
    · apply add_lt_add_of_le_of_lt
      · apply (sq_le_sq₀ (abs_nonneg _) (by omega)).mpr
        rw [abs_le]
        omega
      apply (sq_lt_sq₀ (abs_nonneg _) (by omega)).mpr
      rw [abs_lt]
      omega
    apply add_lt_add_of_lt_of_le
    · apply (sq_lt_sq₀ (abs_nonneg _) (by omega)).mpr
      rw [abs_lt]
      omega
    apply (sq_le_sq₀ (abs_nonneg _) (by omega)).mpr
    rw [abs_le]
    omega
  simp only [sq_abs] at hs
  have h : (v.val.1 : ℝ) ^ 2 + (v.val.2 : ℝ) ^ 2 < 2 * (r : ℝ) ^ 2 := by exact_mod_cast hs
  change ‖squarePoint 0 v.val‖ < R
  apply (sq_lt_sq₀ (norm_nonneg _) hR).mp
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  simpa [squarePoint] using h.trans_le hr

private theorem star_bounds (hd : Disjoint S (exteriorSeeds r m)) (hR : 0 ≤ R)
    (hr : 2 * (r : ℝ) ^ 2 ≤ R ^ 2) :
    {x | starFull S x} ⊆ disc R m ∧ Disjoint (starInside S) (beyond R m) := by
  have h := fun {p} ↦ mem_cells_of_avoids_seeds hd (p := p)
  constructor
  · exact fun _ hx ↦ disc_of_adjacent_cells hR hr (h hx.1) (.inl (h hx.2.1))
  refine Finset.disjoint_left.mpr ?_
  intro e hi hb
  obtain ⟨hs, ha⟩ := mem_starInside.mp hi
  apply (mem_filter.mp hb).2.1
  apply disc_of_adjacent_cells hR hr (h hs)
  have ht : across e ∈ cells r := h ha
  simp only [across] at ht
  split at ht
  · exact .inl ht
  exact .inr ht

private theorem linear_radius (hr : 2 * (r : ℝ) ≤ R) : 0 ≤ R ∧ 2 * (r : ℝ) ^ 2 ≤ R ^ 2 := by
  have hR : 0 ≤ R := le_trans (by positivity) hr
  refine ⟨hR, le_trans ?_ ((sq_le_sq₀ (by positivity) hR).mpr hr)⟩
  nlinarith [sq_nonneg (r : ℝ)]

theorem disc_of_avoids_seeds_sq (hd : Disjoint S (exteriorSeeds r m)) (hR : 0 < R)
    (hr : 2 * (r : ℝ) ^ 2 ≤ R ^ 2) : {x | starFull S x} ⊆ disc R m :=
  (star_bounds hd hR.le hr).1

theorem starInside_disjoint_beyond_sq (hd : Disjoint S (exteriorSeeds r m)) (hR : 0 < R)
    (hr : 2 * (r : ℝ) ^ 2 ≤ R ^ 2) : Disjoint (starInside S) (beyond R m) :=
  (star_bounds hd hR.le hr).2

theorem disc_of_avoids_seeds (hd : Disjoint S (exteriorSeeds r m)) (hr : 2 * (r : ℝ) ≤ R) :
    {x | starFull S x} ⊆ disc R m :=
  (star_bounds hd (linear_radius hr).1 (linear_radius hr).2).1

theorem starInside_disjoint_beyond (hd : Disjoint S (exteriorSeeds r m)) (hr : 2 * (r : ℝ) ≤ R) :
    Disjoint (starInside S) (beyond R m) :=
  (star_bounds hd (linear_radius hr).1 (linear_radius hr).2).2

end StatMech.ThreeState.SquareBox.Increasing
