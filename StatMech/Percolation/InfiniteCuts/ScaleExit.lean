module

public import StatMech.Percolation.InfiniteCuts.ScaleSplit

/-!
# Infinite connected sets in a cube

An infinite connected set joins each of its points in a cube to the outer layer, inside the cube. If
a set and its complement are connected and have infinitely many boundary edges, then both are
infinite, so the part of the set in a cube is of the kind counted by `sides`. The outer layer of a
large cube contains a split edge.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph Filter
open StatMech.CMR.Torus (grid)
namespace StatMech.CutCount.ScaleExit
open ScaleSplit

variable {d n : ℕ} {K A : Set (Fin d → ℤ)}

/-- A path from `x` to a point outside `K` stays in `K` up to a point with a neighbor outside. -/
theorem exists_exit (hA : ((grid d).induce A).Preconnected) {x z : Fin d → ℤ} (hx : x ∈ K ∩ A)
    (hz : z ∈ A) (hzK : z ∉ K) : ∃ (y : Fin d → ℤ) (hy : y ∈ K ∩ A),
      (∃ w ∉ K, (grid d).Adj y w) ∧ ((grid d).induce (K ∩ A)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hw : ∀ {a b : A} (_ : ((grid d).induce A).Walk a b) (ha : (a : Fin d → ℤ) ∈ K),
      (b : Fin d → ℤ) ∉ K → ∃ (y : Fin d → ℤ) (hy : y ∈ K ∩ A),
        (∃ w ∉ K, (grid d).Adj y w) ∧
          ((grid d).induce (K ∩ A)).Reachable ⟨a, ha, a.2⟩ ⟨y, hy⟩ := by
    intro a b w
    induction w with
    | nil => exact fun ha hb ↦ absurd ha hb
    | @cons a c b hac w ih =>
      intro ha hb
      by_cases hc : (c : Fin d → ℤ) ∈ K
      · obtain ⟨y, hy, h1, h2⟩ := ih hc hb
        have h3 : ((grid d).induce (K ∩ A)).Adj ⟨a, ha, a.2⟩ ⟨c, hc, c.2⟩ := hac
        exact ⟨y, hy, h1, h3.reachable.trans h2⟩
      · exact ⟨a, ⟨ha, a.2⟩, ⟨c, hc, hac⟩, Reachable.refl _⟩
  obtain ⟨w⟩ := hA ⟨x, hx.2⟩ ⟨z, hz⟩
  exact hw w hx.1 hzK

/-- An infinite connected set joins each of its points in a cube to the outer layer. -/
theorem exists_shell (hA : ((grid d).induce A).Preconnected) (hA' : A.Infinite) {x : Fin d → ℤ}
    (hx : x ∈ cube d n ∩ A) : ∃ (y : Fin d → ℤ) (hy : y ∈ cube d n ∩ A), y ∈ shell d n ∧
      ((grid d).induce (cube d n ∩ A)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  obtain ⟨z, hz, hzK⟩ := hA'.exists_notMem_finite (finite_cube d n)
  obtain ⟨y, hy, ⟨w, hw, hyw⟩, h⟩ := exists_exit hA hx hz hzK
  exact ⟨y, hy, mem_shell hy.1 hw hyw, h⟩

/-- If `A` and its complement are infinite and connected, then `sides` counts the part of `A` in a
cube. -/
theorem inter_mem_sides (hA : ((grid d).induce A).Preconnected)
    (hAc : ((grid d).induce Aᶜ).Preconnected) (hA' : A.Infinite) (hAc' : Aᶜ.Infinite) (n : ℕ) :
    cube d n ∩ A ∈ sides d n (cube d n ∩ A ∩ shell d n)
      (split (cube d n) (cube d n ∩ A)).ncard := by
  refine ⟨Set.inter_subset_left, rfl, rfl, fun x hx ↦ ?_⟩
  by_cases hxA : x ∈ A
  · have h : side (cube d n) (cube d n ∩ A) x = cube d n ∩ A := by
      ext z
      simp only [side, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [h]
    exact ⟨⟨hx, hxA⟩, exists_shell hA hA' ⟨hx, hxA⟩⟩
  · have h : side (cube d n) (cube d n ∩ A) x = cube d n ∩ Aᶜ := by
      ext z
      simp only [side, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [h]
    exact ⟨⟨hx, hxA⟩, exists_shell hAc hAc' ⟨hx, hxA⟩⟩

/-- If a cube meets `A` and its complement, both infinite and connected, then its outer layer
contains a split edge. -/
theorem split_shell_nonempty (hd : 2 ≤ d) (hn : 0 < n) (hA : ((grid d).induce A).Preconnected)
    (hAc : ((grid d).induce Aᶜ).Preconnected) (hA' : A.Infinite) (hAc' : Aᶜ.Infinite)
    {x y : Fin d → ℤ} (hx : x ∈ cube d n ∩ A) (hy : y ∈ cube d n ∩ Aᶜ) :
    (split (shell d n) A).Nonempty := by
  obtain ⟨a, ha, ha', -⟩ := exists_shell hA hA' hx
  obtain ⟨b, hb, hb', -⟩ := exists_shell hAc hAc' hy
  by_contra h
  have h1 : split (shell d n) A = split (shell d n) Set.univ := by
    rw [Set.not_nonempty_iff_eq_empty.mp h, eq_comm, Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨_, -, _, hz, -⟩
    exact hz.2 (Set.mem_univ _)
  exact hb.2 ((mem_iff_of_split_eq (shell_connected hd hn).preconnected h1 ha' hb'
    (iff_of_true ha.2 (Set.mem_univ _))).mpr (Set.mem_univ _))

/-- A finite set of points of `ℤ^d` has finitely many boundary edges. -/
theorem finite_boundary (hA : A.Finite) : (boundary (grid d) A).Finite := by
  refine (hA.biUnion fun x _ ↦ (Set.toFinite ((grid d).neighborSet x)).image fun y ↦
    s(x, y)).subset ?_
  rintro _ ⟨x, hx, y, -, h, rfl⟩
  exact Set.mem_biUnion hx ⟨y, h, rfl⟩

theorem infinite_of_boundary (hA : (boundary (grid d) A).Infinite) : A.Infinite ∧ Aᶜ.Infinite :=
  ⟨fun h ↦ hA (finite_boundary h), fun h ↦ hA (CutSum.boundary_compl (grid d) A ▸
    finite_boundary h)⟩

end StatMech.CutCount.ScaleExit
