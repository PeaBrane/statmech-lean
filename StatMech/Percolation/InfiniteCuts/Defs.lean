module

public import StatMech.Percolation.CutCount.Defs
public import StatMech.Percolation.CutCount.CutGrid

/-!
# The sides of a cut in a cube

A set `A` of points of `ℤ^d` splits the edges between `A` and its complement. The definitions here
concern the part of `A` in a cube, whose outer layer is connected in dimension at least two.
-/

@[expose] public section
noncomputable section
open StatMech.CMR.Torus (grid)
namespace StatMech.CutCount

variable {d : ℕ}

/-- The edges of `ℤ^d` inside `K` between `A` and its complement. -/
def split (K A : Set (Fin d → ℤ)) : Set (Sym2 (Fin d → ℤ)) :=
  {e | ∃ x ∈ K ∩ A, ∃ y ∈ K \ A, (grid d).Adj x y ∧ e = s(x, y)}

/-- The outer layer of the cube `{0, …, n - 1}^d`. -/
def shell (d n : ℕ) : Set (Fin d → ℤ) := {x ∈ cube d n | ∃ i, x i = 0 ∨ x i = n - 1}

/-- The points of `K` on the same side of `A` as `x`. -/
def side (K A : Set (Fin d → ℤ)) (x : Fin d → ℤ) : Set (Fin d → ℤ) := {z ∈ K | z ∈ A ↔ x ∈ A}

/-- The sets `A` in the cube `{0, …, n - 1}^d` with the part `B` in the outer layer and `m` boundary
edges in the cube, such that each point of the cube is joined to the outer layer on its side of
`A`. -/
def sides (d n : ℕ) (B : Set (Fin d → ℤ)) (m : ℕ) : Set (Set (Fin d → ℤ)) :=
  {A : Set (Fin d → ℤ) | A ⊆ cube d n ∧ A ∩ shell d n = B ∧
    (split (cube d n) A).ncard = m ∧ ∀ x ∈ cube d n, ∃ (hx : x ∈ side (cube d n) A x)
      (y : Fin d → ℤ) (hy : y ∈ side (cube d n) A x), y ∈ shell d n ∧
        ((grid d).induce (side (cube d n) A x)).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

theorem shell_subset (d n : ℕ) : shell d n ⊆ cube d n := fun _ h ↦ h.1

/-- The outer layer of a cube is connected in dimension at least two. -/
theorem shell_connected (hd : 2 ≤ d) {n : ℕ} (hn : 0 < n) :
    ((grid d).induce (shell d n)).Connected := by
  have h0 : (0 : ℤ) ≤ n - 1 := by omega
  have h := CutGrid.frame_connected hd (I := fun _ ↦ Set.Icc 0 ((n : ℤ) - 1)) (J := fun _ ↦ {0})
    (J' := fun _ ↦ {(n : ℤ) - 1}) (fun _ ↦ Set.ordConnected_Icc)
    (fun _ ↦ Set.ordConnected_singleton) (fun _ ↦ Set.ordConnected_singleton)
    (fun _ ↦ Set.singleton_subset_iff.mpr ⟨le_rfl, h0⟩)
    (fun _ ↦ Set.singleton_subset_iff.mpr ⟨h0, le_rfl⟩)
    (fun _ ↦ Set.singleton_nonempty _) (fun _ ↦ Set.singleton_nonempty _)
  have he : shell d n = {x | x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc 0 ((n : ℤ) - 1)) ∧
      ∃ i, x i ∈ ({0} : Set ℤ) ∨ x i ∈ ({(n : ℤ) - 1} : Set ℤ)} := by
    ext x
    refine and_congr ?_ Iff.rfl
    simp only [cube, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
    exact forall_congr' fun i ↦ by omega
  rwa [he]

end StatMech.CutCount
