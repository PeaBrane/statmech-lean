module

public import StatMech.Percolation.CutCount.LatticeInvariant

/-!
# Motions of the edges of `ℤ^d`

A motion permutes the coordinates and then translates. Motions map cycles to cycles. The hull of a
space of cycles is the sum of all its images, and by symmetry it depends only on the number of
directions whether these directions determine its elements.
-/

@[expose] public section
noncomputable section
open Finset Module
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount.LatticeSymmetry
open LatticeSubmodular LatticeInvariant

variable {d : ℕ}

/-- A translation vector and a permutation of the coordinates. -/
abbrev Motion (d : ℕ) : Type := (Fin d → ℤ) × Equiv.Perm (Fin d)

/-- The action of a motion on edges. -/
def move (m : Motion d) : Edge d ≃ Edge d where
  toFun e := (fun k ↦ e.1 (m.2.symm k) + m.1 k, m.2 e.2)
  invFun e := (fun k ↦ e.1 (m.2 k) - m.1 (m.2 k), m.2.symm e.2)
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

theorem move_symm_apply (m : Motion d) (x : Fin d → ℤ) (i : Fin d) :
    (move m).symm (x, i) = (fun k ↦ x (m.2 k) - m.1 (m.2 k), m.2.symm i) := rfl

theorem move_trans (m n : Motion d) :
    (move m).trans (move n) = move (fun k ↦ m.1 (n.2.symm k) + n.1 k, m.2.trans n.2) := by
  ext e <;> simp [move, add_assoc]

/-! ### Cycles -/

/-- All finitely supported cycles of `ℤ^d`. -/
def cycles (d : ℕ) : Submodule ℚ (Edge d →₀ ℚ) := cycleSpace (⊤ : (grid d).Subgraph)

theorem mem_cycles {f : Edge d →₀ ℚ} :
    f ∈ cycles d ↔ ∀ x, ∑ i, (f (x - unit i, i) - f (x, i)) = 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun e _ ↦ StatMech.CMR.Torus.adj_add e.1 e.2, h⟩⟩

theorem cycleSpace_le (H : (grid d).Subgraph) : cycleSpace H ≤ cycles d :=
  fun _ h ↦ mem_cycles.mpr h.2

theorem act_mem_cycles (m : Motion d) {f : Edge d →₀ ℚ} (hf : f ∈ cycles d) :
    act (move m) f ∈ cycles d := by
  rw [mem_cycles] at hf ⊢
  intro x
  rw [← hf (fun k ↦ x (m.2 k) - m.1 (m.2 k)), ← Equiv.sum_comp m.2]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [act_apply, act_apply, move_symm_apply, move_symm_apply, Equiv.symm_apply_apply]
  congr 3
  ext k
  simp only [Pi.sub_apply, unit, EmbeddingLike.apply_eq_iff_eq]
  ring

/-- Any `d - 1` directions determine a cycle. -/
theorem determined_cycles {J : Finset (Fin d)} (hJ : #J = d - 1) : Determined (cycles d) J := by
  intro f hf h
  have h1 : #Jᶜ ≤ 1 := by
    rw [card_compl, Fintype.card_fin]
    omega
  ext ⟨x, i⟩
  by_cases hi : i ∈ J
  · exact h x i hi
  have hstep (y : Fin d → ℤ) : f (y - unit i, i) = f (y, i) := by
    have h2 := mem_cycles.mp hf y
    rw [sum_eq_single i] at h2
    · exact sub_eq_zero.mp h2
    · intro k _ hk
      have hk' : k ∈ J := by
        by_contra h'
        exact hk (card_le_one.mp h1 k (mem_compl.mpr h') i (mem_compl.mpr hi))
      rw [h _ k hk', h _ k hk', sub_zero]
    · simp
  have hline (n : ℕ) : f (x - (n : ℤ) • unit i, i) = f (x, i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← hstep (x - (n : ℤ) • unit i)]
      congr 2
      push_cast
      rw [add_smul, one_smul]
      abel
  by_contra hne
  have hinj : Function.Injective fun n : ℕ ↦ ((x - (n : ℤ) • unit i, i) : Edge d) := by
    intro m n hmn
    have := congrFun (congrArg Prod.fst hmn) i
    simpa [unit] using this
  refine Set.infinite_range_of_injective hinj (f.support.finite_toSet.subset ?_)
  rintro _ ⟨n, rfl⟩
  rw [mem_coe, Finsupp.mem_support_iff, hline]
  exact hne

/-! ### Hulls -/

/-- The sum of all images of `U` under motions. -/
def hull (U : Submodule ℚ (Edge d →₀ ℚ)) : Submodule ℚ (Edge d →₀ ℚ) :=
  ⨆ m : Motion d, image (move m) U

theorem act_mem_hull {U : Submodule ℚ (Edge d →₀ ℚ)} (m : Motion d) {f : Edge d →₀ ℚ}
    (hf : f ∈ hull U) : act (move m) f ∈ hull U := by
  have h : (hull U).map (act (move m) : (Edge d →₀ ℚ) →ₗ[ℚ] (Edge d →₀ ℚ)) ≤ hull U := by
    rw [hull, Submodule.map_iSup]
    refine iSup_le fun n ↦ ?_
    have := image_image (move m) (move n) U
    rw [move_trans] at this
    exact this.le.trans (le_iSup (fun m ↦ image (move m) U) _)
  exact h (Submodule.mem_map_of_mem hf)

theorem le_hull (U : Submodule ℚ (Edge d →₀ ℚ)) : U ≤ hull U := by
  refine le_trans ?_ (le_iSup (fun m ↦ image (move m) U) (0, Equiv.refl _))
  have : move ((0, Equiv.refl _) : Motion d) = Equiv.refl _ := by ext e <;> simp [move]
  rw [this, image_refl]

theorem hull_le_cycles {U : Submodule ℚ (Edge d →₀ ℚ)} (hU : U ≤ cycles d) :
    hull U ≤ cycles d := by
  refine iSup_le fun m ↦ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact act_mem_cycles m (hU hf)

/-- Whether directions determine the elements of a hull depends only on their number. -/
theorem determined_of_card {U : Submodule ℚ (Edge d →₀ ℚ)} {J K : Finset (Fin d)}
    (h : #J = #K) (hJ : Determined (hull U) J) : Determined (hull U) K := by
  intro f hf hK
  let e : {i // i ∈ J} ≃ {i // i ∈ K} := Finset.equivOfCardEq h
  let π := e.extendSubtype
  have h1 := hJ _ (act_mem_hull (0, π.symm) hf) fun x i hi ↦ by
    rw [act_apply, move_symm_apply]
    exact hK _ _ (e.extendSubtype_mem i hi)
  exact (act _).map_eq_zero_iff.mp h1

end StatMech.CutCount.LatticeSymmetry
