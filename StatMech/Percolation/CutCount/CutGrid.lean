module

public import StatMech.Percolation.CutCount.Defs

/-!
# Connected boxes and frames of `ℤ^d`

A product of intervals is connected in `ℤ^d`. In dimension at least two its outer layer is
connected, and so is the outside of a cube. Therefore a set of vertices with finitely many boundary
edges is finite or has a finite complement.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount.CutGrid

variable {d : ℕ}

theorem update_mem {I : Fin d → Set ℤ} {z : Fin d → ℤ} (hz : z ∈ Set.univ.pi I) {j : Fin d} {a : ℤ}
    (ha : a ∈ I j) : Function.update z j a ∈ Set.univ.pi I := by
  intro i _
  by_cases h : i = j
  · subst h
    simpa using ha
  · simpa [h] using hz i (Set.mem_univ i)

theorem update_add_one (z : Fin d → ℤ) (j : Fin d) (a : ℤ) :
    Function.update z j (a + 1) = Function.update z j a + unit j := by
  ext i
  by_cases h : i = j
  · subst h
    simp [unit]
  · simp [unit, h, Ne.symm h]

theorem adj_update (z : Fin d → ℤ) (j : Fin d) (a : ℤ) :
    (grid d).Adj (Function.update z j a) (Function.update z j (a + 1)) :=
  ⟨j, Or.inl (update_add_one z j a)⟩

theorem reachable_update {I : Fin d → Set ℤ} (hI : ∀ i, (I i).OrdConnected) {j : Fin d} :
    ∀ (n : ℕ) {z : Fin d → ℤ} (hz : z ∈ Set.univ.pi I) {a : ℤ} (ha : a ∈ I j),
      (a - z j).natAbs = n →
        ((grid d).induce (Set.univ.pi I)).Reachable ⟨z, hz⟩ ⟨_, update_mem hz ha⟩ := by
  intro n
  induction n with
  | zero =>
    intro z hz a ha h
    obtain rfl : a = z j := by omega
    simp_rw [Function.update_eq_self]
    rfl
  | succ n ih =>
    intro z hz a ha h
    have hj := hz j (Set.mem_univ j)
    rcases lt_or_ge (z j) a with hlt | hge
    · have hb : a - 1 ∈ I j := (hI j).out hj ha ⟨by omega, by omega⟩
      refine (ih hz hb (by omega)).trans (Adj.reachable ?_)
      have := adj_update z j (a - 1)
      rwa [sub_add_cancel] at this
    · have hb : a + 1 ∈ I j := (hI j).out ha hj ⟨by omega, by omega⟩
      exact (ih hz hb (by omega)).trans (Adj.reachable (adj_update z j a).symm)

/-- A product of intervals is connected in the grid. -/
theorem box_preconnected {I : Fin d → Set ℤ} (hI : ∀ i, (I i).OrdConnected) :
    ((grid d).induce (Set.univ.pi I)).Preconnected := by
  classical
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have key (S : Finset (Fin d)) : ∃ h : (fun i ↦ if i ∈ S then y i else x i) ∈ Set.univ.pi I,
      ((grid d).induce (Set.univ.pi I)).Reachable ⟨x, hx⟩ ⟨_, h⟩ := by
    induction S using Finset.induction_on with
    | empty => exact ⟨by simpa using hx, by simp⟩
    | @insert j S hj ih =>
      obtain ⟨h, hr⟩ := ih
      have he : (fun i ↦ if i ∈ insert j S then y i else x i) =
          Function.update (fun i ↦ if i ∈ S then y i else x i) j (y j) := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      rw [he]
      exact ⟨update_mem h (hy j (Set.mem_univ j)),
        hr.trans (reachable_update hI _ h (hy j (Set.mem_univ j)) rfl)⟩
  obtain ⟨h, hr⟩ := key univ
  simpa using hr

/-- **Frames are connected.** In a product of at least two intervals `I i` take the points with some
coordinate in one of the two intervals `J i`, `J' i` inside `I i`. -/
theorem frame_connected (hd : 2 ≤ d) {I J J' : Fin d → Set ℤ} (hI : ∀ i, (I i).OrdConnected)
    (hJ : ∀ i, (J i).OrdConnected) (hJ' : ∀ i, (J' i).OrdConnected) (hJI : ∀ i, J i ⊆ I i)
    (hJI' : ∀ i, J' i ⊆ I i) (hne : ∀ i, (J i).Nonempty) (hne' : ∀ i, (J' i).Nonempty) :
    ((grid d).induce {x | x ∈ Set.univ.pi I ∧ ∃ i, x i ∈ J i ∨ x i ∈ J' i}).Connected := by
  classical
  set K : Set (Fin d → ℤ) := {x | x ∈ Set.univ.pi I ∧ ∃ i, x i ∈ J i ∨ x i ∈ J' i}
  choose q hq using hne
  have hqI : q ∈ Set.univ.pi I := fun i _ ↦ hJI i (hq i)
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hqK : q ∈ K := ⟨hqI, ⟨0, by omega⟩, Or.inl (hq _)⟩
  have face {i : Fin d} {L : Set ℤ} (hL : L.OrdConnected) (hLI : L ⊆ I i)
      (hLJ : ∀ a ∈ L, a ∈ J i ∨ a ∈ J' i) {x y : Fin d → ℤ} (hx : x ∈ Set.univ.pi I)
      (hy : y ∈ Set.univ.pi I) (hxi : x i ∈ L) (hyi : y i ∈ L) :
      ((grid d).induce K).Reachable ⟨x, hx, i, hLJ _ hxi⟩ ⟨y, hy, i, hLJ _ hyi⟩ := by
    have hsub : Set.univ.pi (Function.update I i L) ⊆ K := by
      intro z hz
      have hzi : z i ∈ L := by simpa using hz i (Set.mem_univ i)
      refine ⟨fun j _ ↦ ?_, i, hLJ _ hzi⟩
      by_cases h : j = i
      · subst h
        exact hLI hzi
      · simpa [h] using hz j (Set.mem_univ j)
    have hmem {z : Fin d → ℤ} (hz : z ∈ Set.univ.pi I) (hzi : z i ∈ L) :
        z ∈ Set.univ.pi (Function.update I i L) := by
      intro j _
      by_cases h : j = i
      · subst h
        simpa using hzi
      · simpa [h] using hz j (Set.mem_univ j)
    have hc := box_preconnected (I := Function.update I i L) fun j ↦ by
      by_cases h : j = i
      · subst h
        simpa using hL
      · simpa [h] using hI j
    exact (hc ⟨x, hmem hx hxi⟩ ⟨y, hmem hy hyi⟩).map (induceHomOfLE (grid d) hsub).toHom
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨q, hqK⟩, ?_⟩
  rintro ⟨x, hx, i, hxi | hxi⟩
  · exact face (hJ i) (hJI i) (fun _ ↦ Or.inl) hqI hx (hq i) hxi
  · obtain ⟨a, ha⟩ := hne' i
    obtain ⟨j, hj⟩ := exists_ne i
    have hr : Function.update q i a ∈ Set.univ.pi I := update_mem hqI (hJI' i ha)
    have hrj : Function.update q i a j ∈ J j := by simpa [hj] using hq j
    have hri : Function.update q i a i ∈ J' i := by simpa using ha
    exact (face (hJ j) (hJI j) (fun _ ↦ Or.inl) hqI hr (hq j) hrj).trans
      (face (hJ' i) (hJI' i) (fun _ ↦ Or.inr) hr hx hri hxi)

theorem exists_bound (S : Finset (Fin d → ℤ)) : ∃ r : ℕ, ∀ x ∈ S, ∀ i, |x i| ≤ r := by
  refine ⟨S.sup fun x ↦ univ.sup fun i ↦ (x i).natAbs, fun x hx i ↦ ?_⟩
  have h1 : (x i).natAbs ≤ univ.sup fun i ↦ (x i).natAbs :=
    le_sup (f := fun i ↦ (x i).natAbs) (mem_univ i)
  have h2 := le_sup (f := fun x : Fin d → ℤ ↦ univ.sup fun i ↦ (x i).natAbs) hx
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1.trans h2

/-- A box is finite. -/
theorem finite_box (r : ℕ) : {x : Fin d → ℤ | ∀ i, |x i| ≤ r}.Finite := by
  refine (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-r : ℤ) r).finite_toSet.subset fun x hx ↦ ?_
  rw [mem_coe, Fintype.mem_piFinset]
  exact fun i ↦ Finset.mem_Icc.mpr (abs_le.mp (hx i))

/-- **One side of a finite cut is finite.** In dimension at least two a set with finitely many
boundary edges is finite or has a finite complement. -/
theorem finite_or_finite_compl (hd : 2 ≤ d) {A : Set (Fin d → ℤ)}
    (hA : (boundary (grid d) A).Finite) : A.Finite ∨ Aᶜ.Finite := by
  classical
  obtain ⟨r, hr⟩ := exists_bound (hA.toFinset.biUnion Sym2.toFinset)
  have hr' {x y : Fin d → ℤ} (h : s(x, y) ∈ boundary (grid d) A) (i : Fin d) : |x i| ≤ r :=
    hr x (mem_biUnion.mpr ⟨_, hA.mem_toFinset.mpr h, by simp⟩) i
  have hK := frame_connected hd (I := fun _ ↦ Set.univ) (J := fun _ ↦ Set.Iio (-r : ℤ))
    (J' := fun _ ↦ Set.Ioi (r : ℤ)) (fun _ ↦ Set.ordConnected_univ) (fun _ ↦ Set.ordConnected_Iio)
    (fun _ ↦ Set.ordConnected_Ioi) (fun _ ↦ Set.subset_univ _) (fun _ ↦ Set.subset_univ _)
    (fun _ ↦ ⟨-r - 1, by simp⟩) (fun _ ↦ ⟨r + 1, by simp⟩)
  set K : Set (Fin d → ℤ) := {x | x ∈ Set.univ.pi (fun _ ↦ Set.univ) ∧
    ∃ i, x i ∈ Set.Iio (-r : ℤ) ∨ x i ∈ Set.Ioi (r : ℤ)} with hKdef
  have hKmem {x : Fin d → ℤ} : x ∈ K ↔ ¬∀ i, |x i| ≤ r := by
    simp only [hKdef, Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Ioi, abs_le, not_forall, not_and_or,
      not_le, Set.mem_univ_pi, Set.mem_univ, implies_true, true_and]
  have hstep : ∀ {a b : K} (_ : ((grid d).induce K).Walk a b), (a : Fin d → ℤ) ∈ A →
      (b : Fin d → ℤ) ∈ A := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a c b h w ih =>
      refine fun ha ↦ ih ?_
      by_contra hc
      exact hKmem.mp a.2 (hr' ⟨a, ha, c, hc, h, rfl⟩)
  by_cases h : ∃ x ∈ K, x ∈ A
  · obtain ⟨x, hx, hxA⟩ := h
    refine Or.inr ((finite_box r).subset fun y hy ↦ ?_)
    by_contra hyK
    obtain ⟨w⟩ := hK.preconnected ⟨x, hx⟩ ⟨y, hKmem.mpr hyK⟩
    exact hy (hstep w hxA)
  · refine Or.inl ((finite_box r).subset fun y hy ↦ ?_)
    by_contra hyK
    exact h ⟨y, hKmem.mpr hyK, hy⟩

end StatMech.CutCount.CutGrid
