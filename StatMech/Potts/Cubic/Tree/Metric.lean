module

public import StatMech.Potts.Cubic.Torus

/-!
# Distances, balls and neighbours on the periodic cube
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Tree

variable {d N : ℕ} {A : Finset (Fin d × Torus d N)} {x y z : Torus d N}

theorem dist_self (x : Torus d N) : torusDist x x = 0 := by simp [torusDist]

theorem dist_comm (x y : Torus d N) : torusDist x y = torusDist y x :=
  torusDist_comm x y

theorem adj_symm (h : OpenAdj A x y) : OpenAdj A y x := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, .inr h⟩
  · exact ⟨i, .inl h⟩

/-- The sum of the coordinates, which changes by one along each edge. -/
def height (x : Torus d N) : ZMod N := ∑ i, x i

theorem height_shift (x : Torus d N) (i : Fin d) : height (x + shift N i) = height x + 1 := by
  simp [height, shift, sum_add_distrib]

theorem height_adj (h : OpenAdj A x y) : height y = height x + 1 ∨ height y = height x - 1 := by
  obtain ⟨i, h | h⟩ := h
  · exact .inl (h.2 ▸ height_shift x i)
  · right
    rw [h.2, height_shift, add_sub_cancel_right]

theorem natCast_ne_zero {m : ℕ} (hm : 0 < m) (h : m < N) : (m : ZMod N) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd ↦ absurd (Nat.le_of_dvd hm hd) (by omega)

theorem adj_ne (hN : 4 ≤ N) (h : OpenAdj A x y) : x ≠ y := by
  rintro rfl
  have h1 : (1 : ZMod N) ≠ 0 := by simpa using natCast_ne_zero (N := N) one_pos (by omega)
  rcases height_adj h with a | a
  · exact h1 (by linear_combination -a)
  · exact h1 (by linear_combination a)

/-- A periodic cube of side at least four has no triangles. -/
theorem no_triangle (hN : 4 ≤ N) (h : OpenAdj A x y) (h' : OpenAdj A y z) :
    ¬OpenAdj A x z := by
  intro h''
  have h1 : (1 : ZMod N) ≠ 0 := by simpa using natCast_ne_zero (N := N) one_pos (by omega)
  have h3 : (3 : ZMod N) ≠ 0 := by simpa using natCast_ne_zero (N := N) (m := 3) (by omega) hN
  rcases height_adj h with a | a <;> rcases height_adj h' with b | b <;>
    rcases height_adj h'' with c | c <;> rw [c, a] at b <;>
    first
    | exact h1 (by linear_combination b)
    | exact h1 (by linear_combination -b)
    | exact h3 (by linear_combination b)
    | exact h3 (by linear_combination -b)

/-- The at most `2 * d` sites joined to a given site by an edge. -/
def near (x : Torus d N) : Finset (Torus d N) :=
  univ.image fun s : Fin d × Bool ↦ if s.2 then x + shift N s.1 else x - shift N s.1

theorem card_near (x : Torus d N) : #(near x) ≤ 2 * d := by
  refine card_image_le.trans ?_
  simp [mul_comm]

theorem mem_near (h : OpenAdj A x y) : y ∈ near x := by
  obtain ⟨i, h | h⟩ := h
  · exact mem_image.mpr ⟨(i, true), mem_univ _, by simp [h.2]⟩
  · exact mem_image.mpr ⟨(i, false), mem_univ _, by simp [h.2]⟩

theorem dist_triangle (x y z : Torus d N) : torusDist x z ≤ torusDist x y + torusDist y z :=
  torusDist_triangle x y z

variable [NeZero N]

theorem adj_univ (h : OpenAdj A x y) : OpenAdj univ x y := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, .inl ⟨mem_univ _, h.2⟩⟩
  · exact ⟨i, .inr ⟨mem_univ _, h.2⟩⟩

theorem dist_shift (x : Torus d N) (i : Fin d) : torusDist x (x + shift N i) ≤ 1 := by
  rw [torusDist_comm]
  exact torusDist_shift x i

theorem dist_adj (h : OpenAdj A x y) : torusDist x y ≤ 1 := by
  obtain ⟨i, h | h⟩ := h
  · exact h.2 ▸ dist_shift x i
  · rw [dist_comm, h.2]
    exact dist_shift y i

def ball (x : Torus d N) (r : ℕ) : Finset (Torus d N) := {y | torusDist x y ≤ r}

theorem card_ball (x : Torus d N) (r : ℕ) : #(ball x r) ≤ (2 * r + 1) ^ d := by
  have hc : #(box d r) = (2 * r + 1) ^ d := by
    simp only [box, Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  rw [← hc]
  refine card_le_card_of_injOn (fun y i ↦ (x i - y i).valMinAbs) (fun y hy ↦ ?_) ?_
  · refine mem_box.mpr fun i ↦ le_trans ?_ (mem_filter.mp hy).2
    exact single_le_sum (f := fun i ↦ (x i - y i).valMinAbs.natAbs) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ i)
  · intro y _ z _ h
    funext i
    have := ZMod.injective_valMinAbs (congrFun h i)
    exact sub_right_injective this

end StatMech.Cubic.Tree
