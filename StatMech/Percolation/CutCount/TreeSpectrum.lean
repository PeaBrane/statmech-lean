module

public import StatMech.Percolation.CutCount.TreeGrid
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Spanning trees and the spectrum of the Laplacian

The number of spanning trees times the number of vertices is the product of the nonzero eigenvalues
of the Laplacian. Products of cosines diagonalize the Laplacian of a cube in `ℤ^d`.
-/

@[expose] public section
noncomputable section
open Finset Matrix Real
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount.TreeSpectrum
open TreeMatrix TreeGrid

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_powersetCard_pred {R : Type*} [AddCommMonoid R] [Nonempty V]
    (f : Finset V → R) :
    ∑ S ∈ univ.powersetCard (Fintype.card V - 1), f S = ∑ r, f {r}ᶜ := by
  have hV := Fintype.card_pos (α := V)
  symm
  refine sum_nbij (fun r ↦ {r}ᶜ) (fun r _ ↦ ?_) (fun r _ r' _ h ↦ ?_) (fun S hS ↦ ?_) fun _ _ ↦ rfl
  · simp [mem_powersetCard, card_compl]
  · simpa using h
  · have hS := (mem_powersetCard.mp (mem_coe.mp hS)).2
    obtain ⟨r, hr⟩ := card_eq_one.mp (show #Sᶜ = 1 by rw [card_compl, hS]; lia)
    exact ⟨r, mem_coe.mpr (mem_univ r), by simp only [← hr, compl_compl]⟩

/-- If the columns of an invertible matrix are eigenvectors of the Laplacian, and one eigenvalue is
zero, then the product of the others is the number of vertices times the number of spanning
trees. -/
theorem card_mul_treeCount (G : SimpleGraph V) [DecidableRel G.Adj] {U : Matrix V V ℝ}
    {μ : V → ℝ} (hU : U.det ≠ 0) (h : G.lapMatrix ℝ * U = U * diagonal μ) {o : V} (ho : μ o = 0) :
    (Fintype.card V : ℝ) * treeCount G = ∏ v ∈ {o}ᶜ, μ v := by
  have : Nonempty V := ⟨o⟩
  have hchar : (G.lapMatrix ℝ).charpoly = (diagonal μ).charpoly :=
    mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hU) (C_det_mul_charpoly_of_mul_eq_mul h)
  have h1 := charpoly_coeff_eq_sum_minors (G.lapMatrix ℝ) _ (Nat.sub_le (Fintype.card V) 1)
  rw [hchar, charpoly_coeff_eq_sum_minors (diagonal μ) _ (Nat.sub_le (Fintype.card V) 1)] at h1
  have h2 := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h1
  rw [sum_powersetCard_pred, sum_powersetCard_pred, sum_eq_single o] at h2
  · rw [submatrix_diagonal _ _ Subtype.val_injective, det_diagonal] at h2
    have h3 (r : V) : ((G.lapMatrix ℝ).submatrix (Subtype.val : ({r}ᶜ : Finset V) → V)
        Subtype.val).det = treeCount G := by
      let e : {v // v ≠ r} ≃ ({r}ᶜ : Finset V) := Equiv.subtypeEquivRight (by simp)
      have h4 := congrArg (Int.cast : ℤ → ℝ) (det_lapMatrix_submatrix G r)
      rw [Int.cast_det] at h4
      rw [← det_submatrix_equiv_self e, submatrix_submatrix]
      refine Eq.trans (congrArg det ?_) h4
      ext i j
      simp [e, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, diagonal_apply,
        SimpleGraph.adjMatrix_apply]
    rw [sum_congr rfl fun r _ ↦ h3 r, sum_const, card_univ, nsmul_eq_mul] at h2
    rw [← h2]
    exact prod_coe_sort ({o}ᶜ : Finset V) μ
  · intro r _ hr
    rw [submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]
    exact prod_eq_zero (i := ⟨o, by simpa using hr.symm⟩) (mem_univ _) ho
  · simp

omit [Fintype V] [DecidableEq V] in
/-- Isomorphic graphs have the same number of spanning trees. -/
theorem treeCount_congr {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    treeCount G = treeCount G' := by
  refine Nat.card_congr
    { toFun := fun T ↦ ⟨T.1.comap e.symm, fun x y h ↦ ?_, ?_⟩
      invFun := fun T ↦ ⟨T.1.comap e, fun x y h ↦ ?_, ?_⟩
      left_inv := fun T ↦ Subtype.ext ?_
      right_inv := fun T ↦ Subtype.ext ?_ }
  · exact e.symm.map_adj_iff.mp (T.2.1 h)
  · exact (SimpleGraph.Iso.comap e.symm.toEquiv T.1).isTree_iff.mpr T.2.2
  · exact e.map_adj_iff.mp (T.2.1 h)
  · exact (SimpleGraph.Iso.comap e.toEquiv T.1).isTree_iff.mpr T.2.2
  · ext x y
    simp
  · ext x y
    simp

end General

/-! ### The cube -/

variable {d n : ℕ}

/-- A point of the cube as a point of `ℤ^d`. -/
def pos (x : Fin d → Fin n) : Fin d → ℤ := fun i ↦ ((x i : ℕ) : ℤ)

theorem pos_injective : Function.Injective (pos (d := d) (n := n)) := fun x y h ↦
  funext fun i ↦ Fin.ext (by
    have := congrFun h i
    simp only [pos] at this
    exact_mod_cast this)

theorem mem_cube_iff {y : Fin d → ℤ} : y ∈ cube d n ↔ ∃ x : Fin d → Fin n, pos x = y := by
  constructor
  · intro h
    refine ⟨fun i ↦ ⟨(y i).toNat, by have := h i; lia⟩, funext fun i ↦ ?_⟩
    have := h i
    simp only [pos]
    lia
  · rintro ⟨x, rfl⟩ i
    simp [pos]

/-- The cube as a graph on `Fin d → Fin n`. -/
def boxGraph (d n : ℕ) : SimpleGraph (Fin d → Fin n) := (grid d).comap pos

theorem treeCount_cube : treeCount ((grid d).induce (cube d n)) = treeCount (boxGraph d n) := by
  let e : (Fin d → Fin n) ≃ cube d n := Equiv.ofBijective
    (fun x ↦ ⟨pos x, mem_cube_iff.mpr ⟨x, rfl⟩⟩)
    ⟨fun x y h ↦ pos_injective (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := mem_cube_iff.mp hy
      exact ⟨x, rfl⟩⟩
  exact (treeCount_congr ⟨e, Iff.rfl⟩).symm

private theorem unit_injective : Function.Injective (unit (d := d)) := by
  intro i j h
  have := congrFun h i
  by_contra hij
  simp [unit, Ne.symm hij] at this

private theorem unit_ne_neg (i j : Fin d) : unit i ≠ -unit j := by
  intro h
  have := congrFun h i
  simp only [unit, Pi.neg_apply] at this
  split_ifs at this <;> lia

/-- The indicator of adjacency in `ℤ^d` as a sum over directions. -/
theorem adj_eq_sum (x y : Fin d → ℤ) [Decidable ((grid d).Adj x y)] :
    (if (grid d).Adj x y then 1 else 0 : ℝ) =
      ∑ i, ((if y = x + unit i then 1 else 0) + if y = x - unit i then 1 else 0) := by
  split_ifs with h
  · obtain ⟨i, h | h⟩ := h
    · subst h
      rw [sum_eq_single i]
      · simp [sub_eq_add_neg, unit_ne_neg]
      · intro j _ hj
        simp [sub_eq_add_neg, unit_ne_neg, unit_injective.eq_iff, hj.symm]
      · simp
    · obtain rfl : y = x - unit i := eq_sub_of_add_eq h.symm
      rw [sum_eq_single i]
      · simp [sub_eq_add_neg, (unit_ne_neg _ _).symm]
      · intro j _ hj
        simp [sub_eq_add_neg, (unit_ne_neg _ _).symm, unit_injective.eq_iff, hj.symm]
      · simp
  · symm
    refine sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right fun h' ↦ h ⟨i, Or.inl h'⟩,
      ite_eq_right fun h' ↦ h ⟨i, Or.inr (by rw [h', sub_add_cancel])⟩, add_zero]

/-- A sum over the neighbors in the cube, for a function that vanishes at the neighbors outside. -/
theorem sum_neighbors [DecidableRel (boxGraph d n).Adj] (x : Fin d → Fin n) (g : (Fin d → ℤ) → ℝ)
    (hp : ∀ i, pos x + unit i ∉ cube d n → g (pos x + unit i) = 0)
    (hm : ∀ i, pos x - unit i ∉ cube d n → g (pos x - unit i) = 0) :
    ∑ y ∈ (boxGraph d n).neighborFinset x, g (pos y) =
      ∑ i, (g (pos x + unit i) + g (pos x - unit i)) := by
  classical
  have hsum (w : Fin d → ℤ) (hw : w ∉ cube d n → g w = 0) :
      ∑ y : Fin d → Fin n, (if pos y = w then 1 else 0) * g (pos y) = g w := by
    by_cases h : w ∈ cube d n
    · obtain ⟨y, rfl⟩ := mem_cube_iff.mp h
      rw [sum_eq_single y (fun z _ hz ↦ by rw [ite_eq_right fun h ↦ hz (pos_injective h), zero_mul])
        (by simp)]
      simp
    · rw [hw h]
      exact sum_eq_zero fun y _ ↦ by
        rw [ite_eq_right fun h' ↦ h (mem_cube_iff.mpr ⟨y, h'⟩), zero_mul]
  have h1 : ∑ y ∈ (boxGraph d n).neighborFinset x, g (pos y) =
      ∑ y : Fin d → Fin n, (if (grid d).Adj (pos x) (pos y) then 1 else 0) * g (pos y) := by
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext y
    simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
    rfl
  rw [h1]
  simp only [adj_eq_sum, sum_mul, add_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_add_distrib, hsum _ (hp i), hsum _ (hm i)]

/-! ### Cosines -/

/-- An eigenvector of the Laplacian of a path. -/
def wave (n j : ℕ) (a : ℤ) : ℝ := cos (π * j * (a + 1 / 2) / n)

theorem wave_add_wave (n j : ℕ) (a : ℤ) :
    wave n j (a + 1) + wave n j (a - 1) = 2 * cos (π * j / n) * wave n j a := by
  have h1 : π * j * (((a + 1 : ℤ) : ℝ) + 1 / 2) / n = π * j * (a + 1 / 2) / n + π * j / n := by
    push_cast
    ring
  have h2 : π * j * (((a - 1 : ℤ) : ℝ) + 1 / 2) / n = π * j * (a + 1 / 2) / n - π * j / n := by
    push_cast
    ring
  rw [wave, wave, wave, h1, h2, cos_add, cos_sub]
  ring

theorem wave_neg_one (n j : ℕ) : wave n j (0 - 1) = wave n j 0 := by
  rw [wave, wave, ← cos_neg]
  congr 1
  push_cast
  ring

theorem wave_last [NeZero n] (j : ℕ) {a : ℤ} (ha : a + 1 = n) :
    wave n j (a + 1) = wave n j a := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ha' : (a : ℝ) = n - 1 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast ha
  have h1 : π * j * (((a + 1 : ℤ) : ℝ) + 1 / 2) / n = π * j / (2 * n) + j * π := by
    rw [ha]
    field_simp
    push_cast
    ring
  have h2 : π * j * ((a : ℝ) + 1 / 2) / n = -(π * j / (2 * n)) + j * π := by
    rw [ha']
    field_simp
    ring
  rw [wave, wave, h1, h2, cos_add_nat_mul_pi, cos_add_nat_mul_pi, cos_neg]

/-- An eigenvector of the Laplacian of the cube, as a function on `ℤ^d`. -/
def product (n : ℕ) (j : Fin d → Fin n) (y : Fin d → ℤ) : ℝ := ∏ i, wave n (j i) (y i)

/-- An eigenvalue of the Laplacian of the cube. -/
def eigenvalue (n : ℕ) (j : Fin d → Fin n) : ℝ := ∑ i, (2 - 2 * cos (π * (j i : ℕ) / n))

private theorem product_eq (j : Fin d → Fin n) (y y' : Fin d → ℤ) (i : Fin d)
    (h : ∀ k ≠ i, y' k = y k) :
    product n j y' = wave n (j i) (y' i) * ∏ k ∈ {i}ᶜ, wave n (j k) (y k) := by
  rw [product, Fintype.prod_eq_mul_prod_compl i]
  congr 1
  exact prod_congr rfl fun k hk ↦ by rw [h k (by simpa using hk)]

private theorem add_unit_of_ne (y : Fin d → ℤ) {i k : Fin d} (h : k ≠ i) :
    (y + unit i) k = y k := by simp [unit, h.symm]

private theorem sub_unit_of_ne (y : Fin d → ℤ) {i k : Fin d} (h : k ≠ i) :
    (y - unit i) k = y k := by simp [unit, h.symm]

/-- Products of cosines are eigenvectors of the Laplacian of the cube. -/
theorem lapMatrix_mulVec_product [NeZero n] [DecidableRel (boxGraph d n).Adj]
    (j x : Fin d → Fin n) :
    ((boxGraph d n).lapMatrix ℝ *ᵥ fun y ↦ product n j (pos y)) x =
      eigenvalue n j * product n j (pos x) := by
  have hadd (i : Fin d) : (pos x + unit i) i = pos x i + 1 := by simp [unit]
  have hsub (i : Fin d) : (pos x - unit i) i = pos x i - 1 := by simp [unit]
  have hself (i : Fin d) := product_eq j (pos x) (pos x) i fun _ _ ↦ rfl
  have hp (i : Fin d) := product_eq j (pos x) (pos x + unit i) i fun _ ↦ add_unit_of_ne _
  have hm (i : Fin d) := product_eq j (pos x) (pos x - unit i) i fun _ ↦ sub_unit_of_ne _
  have hx (i : Fin d) : 0 ≤ pos x i ∧ pos x i < n := mem_cube_iff.mpr ⟨x, rfl⟩ i
  rw [SimpleGraph.lapMatrix_mulVec_apply',
    sum_neighbors x (fun y ↦ product n j (pos x) - product n j y), eigenvalue, sum_mul]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [hp, hm, hself i, hadd, hsub]
    linear_combination -(∏ k ∈ {i}ᶜ, wave n (j k) (pos x k)) * wave_add_wave n (j i) (pos x i)
  · intro i hi
    have : pos x i + 1 = n := by
      by_contra h
      refine hi fun k ↦ ?_
      by_cases hk : k = i
      · subst hk
        rw [hadd]
        have := hx k
        lia
      · rw [add_unit_of_ne _ hk]
        exact hx k
    rw [hp, hself i, hadd, wave_last _ this, sub_self]
  · intro i hi
    have : pos x i = 0 := by
      by_contra h
      refine hi fun k ↦ ?_
      by_cases hk : k = i
      · subst hk
        rw [hsub]
        have := hx k
        lia
      · rw [sub_unit_of_ne _ hk]
        exact hx k
    rw [hm, hself i, hsub, this, wave_neg_one, sub_self]

/-! ### Diagonalization -/

/-- The matrix of eigenvectors of the Laplacian of the cube. -/
def waves (d n : ℕ) : Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ :=
  of fun x j ↦ product n j (pos x)

theorem lapMatrix_mul_waves [NeZero n] [DecidableRel (boxGraph d n).Adj] :
    (boxGraph d n).lapMatrix ℝ * waves d n = waves d n * diagonal (eigenvalue n) := by
  ext x j
  rw [mul_diagonal, mul_comm]
  exact lapMatrix_mulVec_product j x

theorem wave_zero_pos {j : ℕ} (hj : j < n) : 0 < wave n j 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hj' : (j : ℝ) < n := by exact_mod_cast hj
  have h : π * j * (((0 : ℤ) : ℝ) + 1 / 2) / n = π / 2 * (j / n) := by
    push_cast
    ring
  rw [wave, h]
  have h1 : (j : ℝ) / n < 1 := (div_lt_one hn).mpr hj'
  have h0 : 0 ≤ (j : ℝ) / n := by positivity
  refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [pi_pos]

theorem eigenvalue_injective [NeZero n] :
    Function.Injective (eigenvalue n : (Fin 1 → Fin n) → ℝ) := by
  intro j k h
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hmem (l : Fin n) : π * (l : ℕ) / n ∈ Set.Icc 0 π := by
    have : ((l : ℕ) : ℝ) ≤ n := by exact_mod_cast l.2.le
    exact ⟨by positivity, by rw [div_le_iff₀ hn]; gcongr⟩
  simp only [eigenvalue, univ_unique, sum_singleton] at h
  have h1 := injOn_cos (hmem (j default)) (hmem (k default)) (by linarith)
  rw [div_left_inj₀ hn.ne', mul_right_inj' pi_ne_zero] at h1
  ext i
  rw [Subsingleton.elim i default]
  exact_mod_cast h1

private theorem det_waves_one [NeZero n] : (waves 1 n).det ≠ 0 := by
  classical
  have h : LinearIndependent ℝ (waves 1 n).col :=
    Module.End.eigenvectors_linearIndependent' (toLin' ((boxGraph 1 n).lapMatrix ℝ))
      (eigenvalue n) eigenvalue_injective _ fun j ↦ by
        rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
        refine ⟨?_, fun h ↦ ?_⟩
        · rw [toLin'_apply]
          ext x
          exact lapMatrix_mulVec_product j x
        · have h1 := congrFun h 0
          have h2 : (waves 1 n).col j 0 = wave n (j 0) 0 := by
            simp [waves, product, pos, col]
          rw [h2] at h1
          exact (wave_zero_pos (j 0).2).ne' h1
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp h)).ne_zero

/-- The matrix of products of cosines is invertible. -/
theorem det_waves [NeZero n] : (waves d n).det ≠ 0 := by
  let W : Matrix (Fin n) (Fin n) ℝ := of fun a j ↦ wave n j (a : ℕ)
  have hW : W * W⁻¹ = 1 := by
    refine mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ?_)
    have h : W = (waves 1 n).submatrix (Equiv.funUnique (Fin 1) (Fin n)).symm
        (Equiv.funUnique (Fin 1) (Fin n)).symm := by
      ext a j
      simp [W, waves, product, pos]
    rw [h, det_submatrix_equiv_self]
    exact det_waves_one
  let W' : Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ := of fun j x ↦ ∏ i, W⁻¹ (j i) (x i)
  have h : waves d n * W' = 1 := by
    ext x y
    have h1 : ∏ i, ∑ k, W (x i) k * W⁻¹ k (y i) = (waves d n * W') x y := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
      exact sum_congr rfl fun j _ ↦ prod_mul_distrib
    rw [← h1, Matrix.one_apply]
    have h2 (i : Fin d) : ∑ k, W (x i) k * W⁻¹ k (y i) = if x i = y i then 1 else 0 := by
      rw [← Matrix.mul_apply, hW, Matrix.one_apply]
    simp only [h2, Fintype.prod_boole, funext_iff]
    by_cases h3 : ∀ i, x i = y i <;> simp [h3]
  have := congrArg det h
  rw [det_mul, det_one] at this
  exact left_ne_zero_of_mul_eq_one this

/-- **Spanning trees of a cube.** `n ^ d` times the number of spanning trees of `{0, …, n - 1}^d` is
the product of the nonzero eigenvalues `∑ (2 - 2 cos (π j_i / n))` of its Laplacian. -/
theorem pow_mul_treeCount_cube [NeZero n] :
    (n : ℝ) ^ d * treeCount ((grid d).induce (cube d n)) =
      ∏ j ∈ ({0}ᶜ : Finset (Fin d → Fin n)), eigenvalue n j := by
  classical
  rw [treeCount_cube, ← card_mul_treeCount (boxGraph d n) det_waves lapMatrix_mul_waves
    (o := 0) (by simp [eigenvalue])]
  simp

end StatMech.CutCount.TreeSpectrum
