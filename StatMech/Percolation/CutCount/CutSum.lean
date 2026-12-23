module

public import StatMech.Percolation.CutCount.CutPlace

/-!
# The cut count from a spanning tree inequality

A large cube is divided into tiles, and in every tile one finite side of a cut is removed. The
spanning tree inequality bounds the number of spanning trees of what remains from below. The number
of spanning trees of the cube bounds it from above. The limits of many tiles and of large tiles give
the bound `1 / d` for the weighted number of finite minimal cuts through an edge of `ℤ^d`.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology SimpleGraph Real
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount
namespace CutSum
open CutTrees CutGlue CutGrid CutPlace

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem treeBound_induce {κ : ℝ} (h : TreeBound d κ) {B : Set (Fin d → ℤ)} (hB : B.Finite)
    (hc : ((grid d).induce B).Connected) :
    exp (κ * cycles (grid d) B) ≤ (trees (grid d) B).ncard := by
  have h' := h ((⊤ : (grid d).Subgraph).induce B) hB (connected_induce_iff.mp hc)
  have he : ((⊤ : (grid d).Subgraph).induce B).edgeSet = CutGlue.inner (grid d) B := by
    ext e
    induction e with | _ x y
    simp only [Subgraph.mem_edgeSet, Subgraph.induce_adj, Subgraph.top_adj, CutGlue.inner,
      Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    tauto
  rw [he, ← induce_eq_coe_induce_top, ← ncard_trees] at h'
  exact h'

theorem cube_eq_tile (d n : ℕ) : cube d n = tile 0 n := by
  ext x
  simp [cube, tile]

/-- The tiles of side `n` in a cube of side `k n`. -/
theorem tiling {κ W : ℝ} (hW : 0 ≤ W) (h : TreeBound d κ) {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ht : ∀ c : Fin d → ℤ, IsTile (grid d) κ W (tile c n)) :
    exp (κ * cycles (grid d) (cube d (k * n))) * W ^ k ^ d ≤
      treeCount ((grid d).induce (cube d (k * n))) * ((n : ℝ) ^ d) ^ k ^ d := by
  classical
  have hmul {a b : ℕ} (hab : a < b) : (n : ℤ) * a + n ≤ n * b := by
    exact_mod_cast Nat.mul_le_mul_left n hab
  have h' := exp_mul_pow_le (G := grid d) hW (N := n ^ d) (fun B hB hc ↦ treeBound_induce h hB hc)
    (fun u : Fin d → Fin k ↦ tile (fun i ↦ (n : ℤ) * (u i : ℕ)) n) univ (fun u _ ↦ ht _)
    (fun u _ ↦ (ncard_tile _ _).le) ?_ (cube d (k * n)) ?_ ?_ ?_
  · rw [ncard_trees] at h'
    simpa using h'
  · intro u _ v _ huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    refine huv (funext fun i ↦ Fin.ext ?_)
    have h1 := hx i
    have h2 := hx' i
    simp only at h1 h2
    rcases lt_trichotomy (u i : ℕ) (v i) with h | h | h
    · have := hmul h
      linarith
    · exact h
    · have := hmul h
      linarith
  · exact cube_eq_tile d _ ▸ finite_tile _ _
  · rw [cube_eq_tile]
    exact tile_connected _ (Nat.mul_pos hk hn)
  · intro u _ x hx i
    have h1 := hx i
    have h2 := hmul (u i).2
    have h3 : (0 : ℤ) ≤ n * (u i : ℕ) := by positivity
    simp only at h1
    push_cast
    constructor <;> linarith

theorem cycles_cube_ge (d : ℕ) {m : ℕ} (hm : 0 < m) :
    (d : ℝ) * ((m : ℝ) - 1) ^ d - (m : ℝ) ^ d ≤ cycles (grid d) (cube d m) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h : ((d * m ^ d : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr (le_ncard_inner (0 : Fin d → ℤ) m)
  rw [cycles, cube_eq_tile, ncard_tile]
  push_cast at h ⊢
  rw [add_sub_cancel_right]
  linarith

/-- If cubes attain a spanning tree inequality, its constant is not negative. -/
theorem nonneg_of_treeBound (hd : 2 ≤ d) {κ : ℝ} (h : TreeBound d κ)
    (hcube : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (treeCount ((grid d).induce (cube d n)) : ℝ) ≤ exp ((κ * (d - 1) + ε) * (n : ℝ) ^ d)) :
    0 ≤ κ := by
  have hd' : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine nonneg_of_mul_nonneg_left (le_of_forall_pos_le_add fun ε hε ↦ ?_) hd'
  obtain ⟨n, hn, hn0⟩ := ((hcube ε hε).and (eventually_gt_atTop 0)).exists
  have h1 := treeBound_induce h (cube_eq_tile d n ▸ finite_tile _ _)
    (cube_eq_tile d n ▸ tile_connected _ hn0)
  rw [ncard_trees] at h1
  have h2 : (1 : ℝ) ≤ treeCount ((grid d).induce (cube d n)) := by
    exact_mod_cast Nat.cast_pos.mp ((exp_pos _).trans_le h1)
  have h3 := one_le_exp_iff.mp (h2.trans hn)
  exact nonneg_of_mul_nonneg_left h3 (by positivity)

/-- The limit of many tiles. -/
theorem le_of_powers {κ W : ℝ} {n : ℕ} (hn : 0 < n) (τ : ℕ → ℝ)
    (hτ : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, τ m ≤ exp ((κ * (d - 1) + ε) * (m : ℝ) ^ d))
    (h : ∀ k > 0, exp (κ * (d * (((k * n : ℕ) : ℝ) - 1) ^ d - ((k * n : ℕ) : ℝ) ^ d)) * W ^ k ^ d ≤
      τ (k * n) * ((n : ℝ) ^ d) ^ k ^ d) : W ≤ (n : ℝ) ^ d := by
  have hε (ε : ℝ) (hε : 0 < ε) : W ≤ exp (ε * (n : ℝ) ^ d) * (n : ℝ) ^ d := by
    set a : ℕ → ℝ := fun k ↦ (κ * (d - 1) + ε) * (n : ℝ) ^ d -
      κ * (d * ((n : ℝ) - 1 / k) ^ d - (n : ℝ) ^ d) with ha
    have hlim : Tendsto a atTop (𝓝 (ε * (n : ℝ) ^ d)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / k) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      have h1 := ((((h0.const_sub (n : ℝ)).pow d).const_mul (d : ℝ)).sub_const ((n : ℝ) ^ d))
      have h2 := (h1.const_mul κ).const_sub ((κ * (d - 1) + ε) * (n : ℝ) ^ d)
      convert h2 using 2
      ring
    refine ge_of_tendsto (((continuous_exp.tendsto _).comp hlim).mul_const ((n : ℝ) ^ d)) ?_
    have hmul : Tendsto (fun k : ℕ ↦ k * n) atTop atTop := tendsto_id.atTop_mul_const' hn
    filter_upwards [hmul.eventually (hτ ε hε), eventually_gt_atTop 0] with k hk hk0
    have hk0' : (k : ℝ) ≠ 0 := by positivity
    have h1 : ((k ^ d : ℕ) : ℝ) * a k = (κ * (d - 1) + ε) * ((k * n : ℕ) : ℝ) ^ d -
        κ * (d * (((k * n : ℕ) : ℝ) - 1) ^ d - ((k * n : ℕ) : ℝ) ^ d) := by
      have h2 : ((k * n : ℕ) : ℝ) - 1 = k * ((n : ℝ) - 1 / k) := by
        push_cast
        field_simp
      rw [h2, ha]
      push_cast
      rw [mul_pow, mul_pow]
      ring
    have h3 : W ^ k ^ d ≤ (exp (a k) * (n : ℝ) ^ d) ^ k ^ d := by
      rw [mul_pow, ← exp_nat_mul, h1, exp_sub, div_mul_eq_mul_div, le_div_iff₀ (exp_pos _),
        mul_comm]
      exact (h k hk0).trans (mul_le_mul_of_nonneg_right hk (by positivity))
    have h4 : 0 ≤ exp (a k) * (n : ℝ) ^ d := by positivity
    exact le_of_pow_le_pow_left₀ (pow_pos hk0 d).ne' h4 h3
  have hlim : Tendsto (fun ε : ℝ ↦ exp (ε * (n : ℝ) ^ d) * (n : ℝ) ^ d) (𝓝[>] 0)
      (𝓝 ((n : ℝ) ^ d)) := by
    have hc : Continuous fun ε : ℝ ↦ exp (ε * (n : ℝ) ^ d) * (n : ℝ) ^ d := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hε)

/-- The limit of large tiles. -/
theorem le_of_large {S : ℝ} (hd : 0 < d) (c : ℕ)
    (h : ∀ n > 0, d * ((n - c : ℕ) : ℝ) ^ d * S ≤ (n : ℝ) ^ d) : S ≤ 1 / d := by
  have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) / (m + (c : ℝ))) ^ d * (S * d)) atTop
      (𝓝 (1 ^ d * (S * d))) := ((tendsto_natCast_div_add_atTop (c : ℝ)).pow d).mul_const _
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  rw [one_pow, one_mul] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h2 := h (m + c) (by omega)
  rw [Nat.add_sub_cancel] at h2
  push_cast at h2
  rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith

theorem boundary_compl {V : Type*} (G : SimpleGraph V) (A : Set V) :
    boundary G Aᶜ = boundary G A := by
  ext e
  constructor
  · rintro ⟨x, hx, y, hy, h, rfl⟩
    exact ⟨y, not_not.mp hy, x, hx, h.symm, Sym2.eq_swap⟩
  · rintro ⟨x, hx, y, hy, h, rfl⟩
    exact ⟨y, hy, x, not_not.mpr hx, h.symm, Sym2.eq_swap⟩

/-- A finite minimal cut of `ℤ^d`, `d ≥ 2`, has a finite side. -/
theorem exists_finite_side (hd : 2 ≤ d) {C : Finset (Sym2 (Fin d → ℤ))} (hC : IsCut (grid d) C) :
    ∃ A : Set (Fin d → ℤ), A.Finite ∧ ((grid d).induce A).Connected ∧
      ((grid d).induce Aᶜ).Connected ∧ (C : Set _) = boundary (grid d) A := by
  obtain ⟨A, h1, h2, h3⟩ := hC
  rcases finite_or_finite_compl hd (h3 ▸ C.finite_toSet) with h | h
  · exact ⟨A, h, h1, h2, h3⟩
  · exact ⟨Aᶜ, h, h2, by rwa [compl_compl], by rw [boundary_compl, h3]⟩

theorem exists_edge {e : Sym2 (Fin d → ℤ)} (he : e ∈ (grid d).edgeSet) :
    ∃ a, e = CutPlace.edge a := by
  induction e with | _ x y
  obtain ⟨i, h | h⟩ := he
  · exact ⟨(x, i), by rw [CutPlace.edge, show y = _ from h]⟩
  · exact ⟨(y, i), by rw [CutPlace.edge, show x = _ from h, Sym2.eq_swap]⟩

end CutSum

open CutSum CutPlace CutGrid

/-- **The cut count, from a spanning tree inequality.** If the spanning tree inequality holds with
`κ` and cubes attain it to leading order, then the finite minimal cuts `C` through a given edge
satisfy `∑ exp (-κ (|C| - 1)) ≤ 1 / d`. -/
theorem sum_cuts_le_of_treeBound (hd : 2 ≤ d) {κ : ℝ} (h : TreeBound d κ)
    (hcube : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (treeCount ((grid d).induce (cube d n)) : ℝ) ≤ exp ((κ * (d - 1) + ε) * (n : ℝ) ^ d))
    {e : Sym2 (Fin d → ℤ)} (he : e ∈ (grid d).edgeSet)
    (F : Finset (Finset (Sym2 (Fin d → ℤ)))) (hF : ∀ C ∈ F, IsCut (grid d) C ∧ e ∈ C) :
    ∑ C ∈ F, exp (-(κ * (#C - 1))) ≤ 1 / d := by
  obtain ⟨⟨x, i⟩, rfl⟩ := exists_edge he
  choose! side hfin hside using fun C hC ↦ exists_finite_side hd (hF C hC).1
  have hfin' : (⋃ C ∈ F, (fun z ↦ z - x) '' side C).Finite :=
    F.finite_toSet.biUnion fun C hC ↦ (hfin C hC).image _
  obtain ⟨r, hr⟩ := exists_bound hfin'.toFinset
  have hr' : ∀ C ∈ F, ∀ z ∈ side C, ∀ k, |z k - x k| ≤ r := fun C hC z hz k ↦
    hr (z - x) (hfin'.mem_toFinset.mpr (Set.mem_biUnion hC ⟨z, hz, rfl⟩)) k
  have hκ := nonneg_of_treeBound hd h hcube
  refine le_of_large (by omega) (2 * (r + 1)) fun n hn ↦ ?_
  refine le_of_powers hn _ hcube fun k hk ↦ ?_
  refine le_trans ?_ (tiling (by positivity) h hn hk
    (isTile hd κ F side hr' hside (fun C hC ↦ (hF C hC).2) · hn))
  gcongr
  exact cycles_cube_ge d (Nat.mul_pos hk hn)

end StatMech.CutCount
