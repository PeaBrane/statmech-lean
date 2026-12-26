module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import StatMech.FK.Tiles.ProductCut

/-!
# The angular extraction inequality from a transfer bound

A cut through a clear diagonal slab has two exterior lists of choices. The middle operator
already includes the sum over the stencil positions. In the notation of the angular transfer
estimate its decay exponent is `1 + ρ` or `1 - ρ`. The two reflected diagrams have Gram kernels
in the physical reflection metric. We sum with the complex coefficients before taking norms.

The identification of these kernels with the physical diagrams, and the angular operator
estimate itself, are hypotheses.
-/

@[expose] public section
noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.Tiles.Diagram.Angle

variable {I J K E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {xs : List I} {ys : List J} {ks : List K}
  {a : I → ℂ} {b : J → ℂ} {c : K → ℂ} {u : I → E} {v : J → F}
  {P : I → J → ℂ} {L : I → I → ℂ} {R : J → J → ℂ}
  {n : ℕ} {C d : ℝ}

/-- A matrix element between linear combinations. The second list represents the future
reflected into the past, so that the coefficient in the original diagram is `conj (b j)`. -/
def pairing (xs : List I) (ys : List J) (a : I → ℂ) (b : J → ℂ) (P : I → J → ℂ) : ℂ :=
  ((xs ×ˢ ys).map fun p ↦ a p.1 * conj (b p.2) * P p.1 p.2).sum

private theorem pairing_eq {w : I → F}
    (h : ∀ i ∈ xs, ∀ j ∈ ys, P i j = ⟪v j, w i⟫_ℂ) :
    pairing xs ys a b P = ⟪(ys.map fun j ↦ b j • v j).sum, (xs.map fun i ↦ a i • w i).sum⟫_ℂ := by
  have row (i : I) (hi : i ∈ xs) :
      (ys.map fun j ↦ a i * conj (b j) * P i j).sum =
        ⟪(ys.map fun j ↦ b j • v j).sum, a i • w i⟫_ℂ := by
    induction ys with
    | nil => simp
    | cons j ys ih =>
      specialize ih (fun i hi t ht ↦ h i hi t (List.mem_cons_of_mem _ ht))
      simp only [List.map_cons, List.sum_cons, inner_add_left, ih,
        h i hi j List.mem_cons_self, inner_smul_left, inner_smul_right]
      ring
  unfold pairing
  induction xs with
  | nil => simp
  | cons i xs ih =>
    specialize ih (fun t ht ↦ h t (List.mem_cons_of_mem _ ht))
      (fun t ht ↦ row t (List.mem_cons_of_mem _ ht))
    simp only [List.product_cons, List.map_append, List.map_map, Function.comp_def, List.sum_append,
      List.map_cons, List.sum_cons, inner_add_right, ih, row i List.mem_cons_self]

/-- Transfer across the whole stencil, including the relative phases of its summands. -/
def block (ks : List K) (c : K → ℂ) (T : K → E →L[ℂ] F) : E →L[ℂ] F :=
  (ks.map fun k ↦ c k • T k).sum

/-- Entrywise factorization implies the grouped identity used for the parent. -/
theorem block_entry {T : K → E →L[ℂ] F} {x : E} {y : F} {p : K → ℂ}
    (h : ∀ k ∈ ks, p k = ⟪y, T k x⟫_ℂ) :
    (ks.map fun k ↦ c k * p k).sum = ⟪y, block ks c T x⟫_ℂ := by
  induction ks with
  | nil => simp [block]
  | cons k ks ih =>
    specialize ih (fun t ht ↦ h t (List.mem_cons_of_mem _ ht))
    simp only [block, List.map_cons, List.sum_cons, add_apply, smul_apply, inner_add_right,
      inner_smul_right, h k List.mem_cons_self] at ih ⊢
    rw [ih]

private theorem norm_pairing {W : I → I → ℂ}
    (h : ∀ i ∈ xs, ∀ j ∈ xs, W i j = ⟪u j, u i⟫_ℂ) :
    ‖pairing xs xs a a W‖ = ‖(xs.map fun i ↦ a i • u i).sum‖ ^ 2 := by
  rw [pairing_eq h, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, sq_abs]

/-- Squared extraction estimate for normalized kernels. Only the combined transfer has to
satisfy the rate. No uniform estimate on the exterior vectors or their sums is required. -/
theorem bound {T : E →L[ℂ] F} (hn : 0 < n) (hT : ‖T‖ ≤ exp C * (n : ℝ) ^ (-d))
    (hP : ∀ i ∈ xs, ∀ j ∈ ys, P i j = ⟪v j, T (u i)⟫_ℂ)
    (hL : ∀ i ∈ xs, ∀ j ∈ xs, L i j = ⟪u j, u i⟫_ℂ)
    (hR : ∀ i ∈ ys, ∀ j ∈ ys, R i j = ⟪v j, v i⟫_ℂ) :
    ‖pairing xs ys a b P‖ ^ 2 ≤ exp (2 * (C - d * log n)) *
      (‖pairing xs xs a a L‖ * ‖pairing ys ys b b R‖) := by
  have rate : ‖T‖ ≤ exp (C - d * log n) := by
    rw [rpow_def_of_pos (Nat.cast_pos.mpr hn), ← exp_add, mul_neg, mul_comm (log n)] at hT
    exact hT
  let x := (xs.map fun i ↦ a i • u i).sum
  let y := (ys.map fun j ↦ b j • v j).sum
  have main : pairing xs ys a b P = ⟪y, T x⟫_ℂ := by
    rw [pairing_eq (w := fun i ↦ T (u i)) hP]
    simp only [x, y, map_list_sum, List.map_map, Function.comp_def, map_smul]
  rw [main, norm_pairing hL, norm_pairing hR]
  have ht := (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right rate (norm_nonneg x))
  have h := (norm_inner_le_norm (𝕜 := ℂ) y (T x)).trans
    (mul_le_mul_of_nonneg_left ht (norm_nonneg y))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [two_mul, exp_add]
  dsimp [x, y]
  ring

open ProductCut
variable {M : ℕ} [NeZero M] {lam : ℝ} {Z : ℂ} {N A B : Comb M}
  {D : I → J → K → Diagram M} {U : I → I → Diagram M} {V : J → J → Diagram M}

private theorem value_terms {W : I → J → Diagram M} (h : N.Perm (terms xs ys a b W)) :
    N.value lam / Z =
      ((xs ×ˢ ys).map fun p ↦ a p.1 * b p.2 * ((W p.1 p.2).value lam / Z)).sum := by
  unfold Comb.value
  rw [(h.map _).sum_eq, terms, List.map_map]
  generalize xs ×ˢ ys = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, add_div, ih, Function.comp_apply, mul_div_assoc]

private theorem group_middle (ps : List I) (ks : List K) (a : I → ℂ) (c : K → ℂ)
    (p : I → K → ℂ) :
    ((ps ×ˢ ks).map fun t ↦ a t.1 * c t.2 * p t.1 t.2).sum =
      (ps.map fun i ↦ a i * (ks.map fun k ↦ c k * p i k).sum).sum := by
  induction ps with
  | nil => simp
  | cons i ps ih =>
    simp only [List.product_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, List.map_map, Function.comp_def]
    apply congrArg (· + _)
    clear ih
    induction ks with
    | nil => simp
    | cons k ks ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        mul_add, ih, mul_assoc]

/-- The middle positions are summed at fixed exterior indices. This also accounts for
repeated diagrams and for permutations of the list of terms. -/
theorem value_parent (hN : N.Perm (terms (xs ×ˢ ys) ks (fun p ↦ a p.1 * conj (b p.2)) c
    (fun p ↦ D p.1 p.2))) :
    N.value lam / Z = pairing xs ys a b
      (fun i j ↦ (ks.map fun k ↦ c k * ((D i j k).value lam / Z)).sum) := by
  rw [value_terms hN]
  exact group_middle (xs ×ˢ ys) ks (fun p ↦ a p.1 * conj (b p.2)) c
    (fun p k ↦ (D p.1 p.2 k).value lam / Z)

/-- The Gram kernel includes every off-diagonal pair of independent choices. -/
theorem value_child (hA : A.Perm (terms xs xs a (fun i ↦ conj (a i)) U)) :
    A.value lam / Z = pairing xs xs a a (fun i j ↦ (U i j).value lam / Z) :=
  value_terms hA

/-- **The norm inequality in (I6)** for the three actual combinations. It suffices to have
one transfer for the grouped stencil, the normalized Gram entries of the two children, and
a common nonzero vacuum. The grouped identity allows local changes of path before estimation.
For a termwise identification it follows from `block_entry`. -/
theorem extract {T : E →L[ℂ] F} (hn : 0 < n) (hZ : Z ≠ 0) (hT : ‖T‖ ≤ exp C * (n : ℝ) ^ (-d))
    (hN : N.Perm (terms (xs ×ˢ ys) ks (fun p ↦ a p.1 * conj (b p.2)) c (fun p ↦ D p.1 p.2)))
    (hA : A.Perm (terms xs xs a (fun i ↦ conj (a i)) U))
    (hB : B.Perm (terms ys ys b (fun j ↦ conj (b j)) V))
    (hP : ∀ i ∈ xs, ∀ j ∈ ys,
      (ks.map fun k ↦ c k * ((D i j k).value lam / Z)).sum = ⟪v j, T (u i)⟫_ℂ)
    (hL : ∀ i ∈ xs, ∀ j ∈ xs, (U i j).value lam / Z = ⟪u j, u i⟫_ℂ)
    (hR : ∀ i ∈ ys, ∀ j ∈ ys, (V i j).value lam / Z = ⟪v j, v i⟫_ℂ) :
    ‖N.value lam‖ ^ 2 ≤ exp (2 * (C - d * log n)) * (‖A.value lam‖ * ‖B.value lam‖) := by
  have h := bound (a := a) (b := b) hn hT hP hL hR
  rw [← value_parent hN, ← value_child hA, ← value_child hB, norm_div, norm_div, norm_div,
    div_pow, div_mul_div_comm, ← mul_div_assoc, ← sq ‖Z‖,
    div_le_div_iff_of_pos_right (pow_pos (norm_pos_iff.mpr hZ) 2)] at h
  exact h

end StatMech.Tiles.Diagram.Angle
