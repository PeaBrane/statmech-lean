module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import StatMech.Percolation.CutCount.LatticeRank

/-!
# Cubes of `ℤ^d` as subgraphs

The cube of side `m` is a connected subgraph with `m^d` vertices and at least `d (m - 1)^d` edges.
Its cycles contain the images of a fixed space of cycles under all motions that keep it away from
the boundary, and its cycles with entries `0`, `1` and `-1` are short.
-/

@[expose] public section
noncomputable section
open Finset Module
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount.LatticeCube
open LatticeSubmodular LatticeInvariant LatticeSymmetry LatticeRank LatticeGram

variable {d : ℕ}

/-! ### Finite supports -/

theorem finiteDimensional_of_supportedOn {U : Submodule ℚ (Edge d →₀ ℚ)}
    {K : Finset (Fin d → ℤ)} (hK : SupportedOn U K) : FiniteDimensional ℚ U := by
  let r : U →ₗ[ℚ] (K × Fin d → ℚ) :=
    { toFun := fun f e ↦ (f : Edge d →₀ ℚ) (e.1, e.2)
      map_add' := fun f g ↦ by ext; simp
      map_smul' := fun c f ↦ by ext; simp }
  refine Module.Finite.of_injective r fun f g h ↦ Subtype.ext (Finsupp.ext fun e ↦ ?_)
  by_cases he : e.1 ∈ K
  · exact congrFun h (⟨e.1, he⟩, e.2)
  · have h0 (f : U) : (f : Edge d →₀ ℚ) e = 0 := by
      by_contra h
      exact he (hK f f.2 e h)
    rw [h0, h0]

theorem supportedOn_cycleSpace {H : (grid d).Subgraph} (hf : H.verts.Finite) :
    SupportedOn (cycleSpace H) hf.toFinset :=
  fun _ h e he ↦ hf.mem_toFinset.mpr (H.edge_vert (h.1 e he))

theorem finiteDimensional_cycleSpace {H : (grid d).Subgraph} (hf : H.verts.Finite) :
    FiniteDimensional ℚ (cycleSpace H) :=
  finiteDimensional_of_supportedOn (supportedOn_cycleSpace hf)

/-! ### The cube graph -/

/-- The subgraph of `ℤ^d` induced on a cube. -/
def cubeGraph (d m : ℕ) : (grid d).Subgraph := (⊤ : (grid d).Subgraph).induce (cube d m)

theorem cubeGraph_adj {m : ℕ} {x y : Fin d → ℤ} :
    (cubeGraph d m).Adj x y ↔ x ∈ cube d m ∧ y ∈ cube d m ∧ (grid d).Adj x y := Iff.rfl

theorem cube_eq (m : ℕ) : cube d m = (box d 0 m : Set (Fin d → ℤ)) := by
  ext x
  rw [mem_coe, mem_box]
  rfl

theorem finite_verts (m : ℕ) : (cubeGraph d m).verts.Finite := by
  change (cube d m).Finite
  rw [cube_eq]
  exact finite_toSet _

theorem ncard_verts (m : ℕ) : (cubeGraph d m).verts.ncard = m ^ d := by
  change (cube d m).ncard = _
  rw [cube_eq, Set.ncard_coe_finset, card_box]
  simp

theorem treeCount_cube (m : ℕ) :
    treeCount (cubeGraph d m).coe = treeCount ((grid d).induce (cube d m)) := by
  rw [SimpleGraph.induce_eq_coe_induce_top]
  rfl

theorem zero_mem_cube {m : ℕ} (hm : 1 ≤ m) : (0 : Fin d → ℤ) ∈ cube d m := fun i ↦ by
  rw [Pi.zero_apply]
  omega

theorem connected (m : ℕ) (hm : 1 ≤ m) : (cubeGraph d m).Connected := by
  refine ⟨SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr
    ⟨⟨0, zero_mem_cube hm⟩, ?_⟩⟩
  suffices h : ∀ n : ℕ, ∀ w : (cubeGraph d m).verts, ∑ i, (w.1 i).toNat = n →
      (cubeGraph d m).coe.Reachable ⟨0, zero_mem_cube hm⟩ w from
    fun w ↦ h _ w rfl
  intro n
  induction n with
  | zero =>
    rintro ⟨w, hw⟩ h
    have : w = 0 := by
      ext i
      have h1 := (sum_eq_zero_iff.mp h) i (mem_univ i)
      have h2 := hw i
      simp only at h1
      rw [Pi.zero_apply]
      omega
    subst this
    exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    rintro ⟨w, hw⟩ h
    obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, (w i).toNat ≠ 0 := by
      by_contra! h1
      rw [sum_eq_zero h1] at h
      omega
    have hw' : w - unit i ∈ cube d m := by
      intro k
      have h1 := hw k
      simp only [Pi.sub_apply, unit]
      split_ifs with hk
      · subst hk
        omega
      · omega
    have h1 : ∑ k, ((w - unit i) k).toNat = n := by
      have h2 : ∑ k, (w k).toNat = ∑ k, ((w - unit i) k).toNat + ∑ k, if i = k then 1 else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.sub_apply, unit]
        split_ifs with hk
        · subst hk
          omega
        · omega
      simp only at h
      rw [h, sum_ite_eq, ite_eq_left (mem_univ i)] at h2
      omega
    refine (ih ⟨_, hw'⟩ h1).trans (SimpleGraph.Adj.reachable ?_)
    exact ⟨hw', hw, (StatMech.CMR.Torus.adj_sub w i).symm⟩

theorem edge_injective : Function.Injective fun e : Edge d ↦ s(e.1, e.1 + unit e.2) := by
  rintro ⟨x, i⟩ ⟨y, k⟩ h
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    have h3 := congrFun (add_left_cancel h2) i
    by_cases hk : k = i
    · rw [hk]
    · simp [unit, hk] at h3
  · have h3 : unit k + unit i = (0 : Fin d → ℤ) := by
      have : y + (unit k + unit i) = y + 0 := by rw [← add_assoc, ← h1, h2, add_zero]
      exact add_left_cancel this
    have h4 := congrFun h3 i
    simp only [Pi.add_apply, unit, Pi.zero_apply] at h4
    split_ifs at h4 <;> omega

/-- The cube of side `m` has at least `d (m - 1)^d` edges. -/
theorem le_ncard_edgeSet (m : ℕ) : (m - 1) ^ d * d ≤ (cubeGraph d m).edgeSet.ncard := by
  have hfin : (cubeGraph d m).edgeSet.Finite := by
    refine ((finite_verts (d := d) m).prod (finite_verts m) |>.image fun p ↦ s(p.1, p.2)).subset ?_
    intro e he
    induction e with
    | h x y => exact ⟨(x, y), ⟨he.1, he.2.1⟩, rfl⟩
  have h1 := Set.ncard_le_ncard (s := (fun e : Edge d ↦ s(e.1, e.1 + unit e.2)) ''
    (box d 0 (m - 1) ×ˢ (univ : Finset (Fin d)) : Finset (Edge d))) (t := (cubeGraph d m).edgeSet)
    (by
      rintro _ ⟨e, he, rfl⟩
      have h2 := mem_box.mp (mem_product.mp (mem_coe.mp he)).1
      refine ⟨fun k ↦ ?_, fun k ↦ ?_, StatMech.CMR.Torus.adj_add e.1 e.2⟩
      · have := h2 k
        change 0 ≤ e.1 k ∧ e.1 k < m
        omega
      · have := h2 k
        simp only [Pi.add_apply, unit]
        split_ifs <;> omega) hfin
  rw [Set.ncard_image_of_injective _ edge_injective, Set.ncard_coe_finset, card_product,
    card_box, card_univ, Fintype.card_fin] at h1
  convert h1 using 3
  omega

theorem supportedOn_cube (m : ℕ) : SupportedOn (cycleSpace (cubeGraph d m)) (box d 0 m) := by
  intro f hf e he
  have := (cubeGraph_adj.mp (hf.1 e he)).1
  rwa [cube_eq] at this

/-- Cycles of the cube with entries `0`, `1` and `-1` are short. -/
theorem gramDet_le {m : ℕ} {w : Edge d →₀ ℤ} (hw : ∀ e, w e = 0 ∨ w e = 1 ∨ w e = -1)
    (h : toRat w ∈ cycleSpace (cubeGraph d m)) : gramDet (fun _ : Unit ↦ w) ≤ d * m ^ d := by
  have h1 : w.support ⊆ box d 0 m ×ˢ univ := fun e he ↦
    mem_product.mpr ⟨supportedOn_cube m _ h e (by simpa using he), mem_univ _⟩
  have h2 := card_le_card h1
  rw [card_product, card_box, card_univ, Fintype.card_fin] at h2
  rw [gramDet, Matrix.det_unique, Matrix.of_apply, Finsupp.sum]
  calc ∑ e ∈ w.support, w e * w e ≤ ∑ e ∈ w.support, 1 :=
        sum_le_sum fun e _ ↦ by rcases hw e with h | h | h <;> simp [h]
    _ = #w.support := by simp
    _ ≤ d * m ^ d := by
        rw [mul_comm]
        simpa using (Nat.cast_le (α := ℤ)).mpr h2

/-- The images of a space of cycles that stay away from the boundary are cycles of the cube. -/
theorem part_le_cube {U : Submodule ℚ (Edge d →₀ ℚ)} (hU : U ≤ cycles d) {N : ℕ}
    (hN : ∀ f ∈ U, ∀ e, f e ≠ 0 → ∀ i, |e.1 i| ≤ N) (m : ℕ) :
    part U N (m - N - 1) ≤ cycleSpace (cubeGraph d m) := by
  refine Finset.sup_le fun p hp ↦ ?_
  rintro _ ⟨f, hf, rfl⟩
  have h1 := act_mem_cycles p (hU hf)
  refine ⟨fun e he ↦ ?_, mem_cycles.mp h1⟩
  have h2 (k) : 0 ≤ e.1 k ∧ e.1 k < m - 1 := by
    have h3 := hN f hf _ he (p.2.symm k)
    have h4 := mem_box.mp (mem_product.mp hp).1 k
    change |e.1 (p.2 (p.2.symm k)) - p.1 (p.2 (p.2.symm k))| ≤ N at h3
    rw [Equiv.apply_symm_apply, abs_le] at h3
    omega
  refine cubeGraph_adj.mpr ⟨fun k ↦ ?_, fun k ↦ ?_, StatMech.CMR.Torus.adj_add e.1 e.2⟩
  · have := h2 k
    omega
  · have := h2 k
    simp only [Pi.add_apply, unit]
    split_ifs <;> omega

/-- A finite-dimensional space lives in a bounded region. -/
theorem exists_bound (U : Submodule ℚ (Edge d →₀ ℚ)) [FiniteDimensional ℚ U] :
    ∃ N : ℕ, ∀ f ∈ U, ∀ e, f e ≠ 0 → ∀ i, |e.1 i| ≤ N := by
  obtain ⟨F, hF⟩ := exists_support_submodule U
  refine ⟨F.sup fun e ↦ univ.sup fun i ↦ (e.1 i).natAbs, fun f hf e he i ↦ ?_⟩
  have h1 := (le_sup (f := fun i ↦ (e.1 i).natAbs) (mem_univ i)).trans
    (le_sup (f := fun e : Edge d ↦ univ.sup fun i ↦ (e.1 i).natAbs)
      (hF f hf (Finsupp.mem_support_iff.mpr he)))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1

end StatMech.CutCount.LatticeCube
