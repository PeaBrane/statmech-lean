module

public import StatMech.Percolation.CutCount.LatticeSubmodular

/-!
# Covolume of spaces determined by few directions

Let `U` be a space of finitely supported functions on `X × {1, …, d}` such that any `j` directions
determine a function of `U`. The restriction of an integral basis to `j` directions then has a
positive integral Gram determinant. Choosing the `j` directions of least weight gives two lower
bounds for the covolume of `U`.
-/

@[expose] public section
noncomputable section
open Finset Matrix Module Real
namespace StatMech.CutCount.LatticeInvariant
open LatticeGram LatticeSubmodular LatticeDet

variable {X : Type*} {d : ℕ}

/-- The values in the directions of `J` determine the functions of `U`. -/
def Determined (U : Submodule ℚ (X × Fin d →₀ ℚ)) (J : Finset (Fin d)) : Prop :=
  ∀ f ∈ U, (∀ x, ∀ i ∈ J, f (x, i) = 0) → f = 0

theorem Determined.mono {U W : Submodule ℚ (X × Fin d →₀ ℚ)} {J : Finset (Fin d)}
    (h : Determined W J) (hU : U ≤ W) : Determined U J := fun f hf ↦ h f (hU hf)

/-- The functions of `U` live on edges that start in `K`. -/
def SupportedOn (U : Submodule ℚ (X × Fin d →₀ ℚ)) (K : Finset X) : Prop :=
  ∀ f ∈ U, ∀ e, f e ≠ 0 → e.1 ∈ K

theorem finrank_le {U : Submodule ℚ (X × Fin d →₀ ℚ)} {K : Finset X} (hK : SupportedOn U K)
    {J : Finset (Fin d)} (hJ : Determined U J) : finrank ℚ U ≤ #J * #K := by
  let r : U →ₗ[ℚ] (J × K → ℚ) :=
    { toFun := fun f e ↦ (f : X × Fin d →₀ ℚ) (e.2, e.1)
      map_add' := fun f g ↦ by ext; simp
      map_smul' := fun c f ↦ by ext; simp }
  have hr : Function.Injective r := by
    refine (injective_iff_map_eq_zero r).mpr fun f hf ↦ Subtype.ext (hJ f f.2 fun x i hi ↦ ?_)
    by_contra h
    exact h (congrFun hf (⟨i, hi⟩, ⟨x, hK f f.2 _ h⟩))
  have h := LinearMap.finrank_le_finrank_of_injective hr
  simpa using h

/-- Some `k` of `d` weights have at most their share of the total. -/
theorem exists_light (t : Fin d → ℝ) (k m : ℕ) (h : k + m = d) :
    ∃ J : Finset (Fin d), #J = k ∧ d * ∑ i ∈ J, t i ≤ k * ∑ i, t i := by
  induction m generalizing k with
  | zero => exact ⟨univ, by simp [← h], by simp [← h]⟩
  | succ m ih =>
    obtain ⟨J, hJ, hs⟩ := ih (k + 1) (by omega)
    have hne : J.Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi, hmax⟩ := exists_max_image J t hne
    refine ⟨J.erase i, by rw [card_erase_of_mem hi, hJ, Nat.add_sub_cancel], ?_⟩
    have h1 : ∑ x ∈ J, t x ≤ (k + 1) * t i := by
      have := sum_le_card_nsmul J t (t i) hmax
      rw [hJ, nsmul_eq_mul] at this
      exact_mod_cast this
    have h2 : ∑ x ∈ J.erase i, t x = ∑ x ∈ J, t x - t i := by
      rw [← add_sum_erase J t hi]
      ring
    push_cast at hs
    have hk : (0 : ℝ) < k + 1 := by positivity
    have h3 : (k + 1) * (d * ∑ x ∈ J.erase i, t x) ≤ k * (d * ∑ x ∈ J, t x) := by
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d)]
    have h4 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) k)
    refine le_of_mul_le_mul_left ?_ hk
    calc _ ≤ _ := h3
      _ ≤ _ := h4
      _ = _ := by ring

section Bounds

variable {U : Submodule ℚ (X × Fin d →₀ ℚ)} [FiniteDimensional ℚ U] {K : Finset X}

/-- The lattice basis of `U` as a matrix over the edges that start in `K`. -/
def mat (U : Submodule ℚ (X × Fin d →₀ ℚ)) [FiniteDimensional ℚ U] (K : Finset X) :
    Matrix (Fin (finrank ℤ (lat U))) (K ×ˢ (univ : Finset (Fin d)) : Finset (X × Fin d)) ℝ :=
  rows ℝ (K ×ˢ univ) fun i ↦ (latBasis U i : X × Fin d →₀ ℤ)

theorem det_mat (hK : SupportedOn U K) : (mat U K * (mat U K)ᵀ).det = gram U := by
  have h := gramDet_eq ℝ (F := K ×ˢ univ) (v := fun i ↦ (latBasis U i : X × Fin d →₀ ℤ))
    fun i e he ↦ mem_product.mpr
      ⟨hK _ (mem_lat.mp (latBasis U i).2) e (by simpa using he), mem_univ _⟩
  rw [mat, ← h, ← gram_eq (latBasis U)]
  norm_cast

theorem one_le_det_sel (hK : SupportedOn U K) {J : Finset (Fin d)} (hJ : Determined U J) :
    1 ≤ (sel (mat U K) (fun e ↦ e.1.2 ∈ J) * (sel (mat U K) fun e ↦ e.1.2 ∈ J)ᵀ).det := by
  classical
  set b := latBasis U
  let w := fun i ↦ (b i : X × Fin d →₀ ℤ).filter fun e ↦ e.2 ∈ J
  have hw (i e) : w i e = if e.2 ∈ J then (b i : X × Fin d →₀ ℤ) e else 0 :=
    Finsupp.filter_apply _ _ _
  have hind : LinearIndependent ℚ fun i ↦ toRat (w i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine Fintype.linearIndependent_iff.mp (linearIndependent_basis b) g (hJ _
      (U.sum_mem fun i _ ↦ U.smul_mem _ (b i).2) fun x k hk ↦ ?_)
    have h := DFunLike.congr_fun hg (x, k)
    simpa [Finset.sum_apply', hw, hk] using h
  have h1 := one_le_gramDet hind
  have h2 := gramDet_eq ℝ (F := K ×ˢ univ) (v := w) fun i e he ↦ mem_product.mpr
    ⟨hK _ (mem_lat.mp (b i).2) e (by
      have h := Finsupp.mem_support_iff.mp he
      rw [hw] at h
      simpa using (ite_ne_right_iff.mp h).2), mem_univ _⟩
  have h3 : sel (rows ℝ (K ×ˢ univ) w) (fun e ↦ e.1.2 ∈ J) =
      sel (mat U K) fun e ↦ e.1.2 ∈ J := by
    ext i e
    simp only [sel, rows, mat, submatrix_apply, hw, ite_eq_left e.2, id]
    rfl
  have h4 : sel (rows ℝ (K ×ˢ univ) w) (fun e ↦ ¬e.1.2 ∈ J) = 0 := by
    ext i e
    simp only [sel, rows, submatrix_apply, hw, ite_eq_right e.2, id, Matrix.zero_apply,
      Int.cast_zero]
  rw [← sel_mul _ fun e ↦ e.1.2 ∈ J, h3, h4, Matrix.zero_mul, add_zero] at h2
  rw [← h2]
  exact_mod_cast h1

/-- The weight of a direction in the projection onto `U`. -/
def weight (U : Submodule ℚ (X × Fin d →₀ ℚ)) [FiniteDimensional ℚ U] (K : Finset X)
    (i : Fin d) : ℝ := ∑ e, if e.1.2 = i then proj (mat U K) e e else 0

theorem sum_weight (J : Finset (Fin d)) :
    ∑ i ∈ J, weight U K i = ∑ e : {e // (fun e : (K ×ˢ (univ : Finset (Fin d)) :
      Finset (X × Fin d)) ↦ e.1.2 ∈ J) e}, proj (mat U K) e e := by
  simp only [weight]
  rw [sum_comm]
  simp only [sum_ite_eq]
  rw [← sum_filter]
  exact sum_subtype _ (by simp) _

theorem sum_weight_univ (hK : SupportedOn U K) : ∑ i, weight U K i = finrank ℚ U := by
  have h1 : (mat U K * (mat U K)ᵀ).det ≠ 0 := by
    rw [det_mat hK]
    exact (gram_pos U).ne'
  have h2 := trace_proj h1
  rw [← card_basis (latBasis U), ← h2]
  simp only [weight]
  rw [sum_comm]
  simp [trace]

theorem finrank_lat (U : Submodule ℚ (X × Fin d →₀ ℚ)) [FiniteDimensional ℚ U] :
    finrank ℤ (lat U) = finrank ℚ U := by
  rw [← card_basis (latBasis U), Fintype.card_fin]

/-- Lower bound for the covolume of a space determined by any `j` directions, per dimension. -/
theorem primal (hK : SupportedOn U K) {j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d)
    (h : ∀ J : Finset (Fin d), #J = j → Determined U J) :
    finrank ℚ U * log (d / j) ≤ log (gram U) := by
  obtain ⟨J, hJ, hs⟩ := exists_light (weight U K) j (d - j) (by omega)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hd' : (0 : ℝ) < d := by exact_mod_cast hj.trans hjd
  have h1 := primal_bound (one_le_det_sel hK (h J hJ)) (div_pos hj' hd')
  rw [det_mat hK, ← sum_weight, Fintype.card_fin, finrank_lat] at h1
  rw [sum_weight_univ hK] at hs
  have h2 : (∑ i ∈ J, weight U K i) / (j / d) ≤ finrank ℚ U := by
    rw [div_le_iff₀ (div_pos hj' hd'), mul_div_assoc', le_div_iff₀ hd']
    linarith
  have h3 : log ((d : ℝ) / j) = -log (j / d) := by rw [← log_inv, inv_div]
  rw [h3]
  linarith

theorem card_outside (J : Finset (Fin d)) (K : Finset X) :
    Fintype.card {e // ¬(fun e : (K ×ˢ (univ : Finset (Fin d)) : Finset (X × Fin d)) ↦
      e.1.2 ∈ J) e} = #Jᶜ * #K := by
  rw [← Fintype.card_coe Jᶜ, ← Fintype.card_coe K, ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun e ↦ (⟨e.1.1.2, mem_compl.mpr e.2⟩, ⟨e.1.1.1, (mem_product.mp e.1.2).1⟩)
      invFun := fun e ↦ ⟨⟨(e.2, e.1), mem_product.mpr ⟨e.2.2, mem_univ _⟩⟩, mem_compl.mp e.1.2⟩
      left_inv := fun e ↦ rfl
      right_inv := fun e ↦ rfl }

/-- Lower bound for the covolume of a space determined by any `j < d` directions, per vertex. The
error is the number of dimensions that are missing from the maximum `j #K`. -/
theorem dual (hK : SupportedOn U K) {j c : ℕ} (hc : 1 ≤ c) (hjc : j + c = d)
    (h : ∀ J : Finset (Fin d), #J = j → Determined U J) :
    #K * (c * log (d / c)) - (j * #K - finrank ℚ U) ≤ log (gram U) := by
  classical
  obtain ⟨J, hJ, hs⟩ := exists_light (weight U K) j c hjc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hc.trans (by omega : c ≤ d)
  have h1 := dual_bound (one_le_det_sel hK (h J hJ)) (div_pos hc' hd')
  have h2 : #Jᶜ = c := by
    rw [card_compl, Fintype.card_fin]
    omega
  have h3 : ∑ i ∈ Jᶜ, weight U K i = ∑ e : {e // ¬(fun e : (K ×ˢ (univ : Finset (Fin d)) :
      Finset (X × Fin d)) ↦ e.1.2 ∈ J) e}, proj (mat U K) e e := by
    simp only [weight]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_compl]
    rw [← sum_filter]
    exact sum_subtype _ (by simp) _
  rw [det_mat hK, ← h3, card_outside, h2] at h1
  have h4 := sum_add_sum_compl J (weight U K)
  rw [sum_weight_univ hK] at h4 hs
  have h5 : (d : ℝ) = j + c := by exact_mod_cast hjc.symm
  have h6 : (c : ℝ) * finrank ℚ U ≤ d * ∑ i ∈ Jᶜ, weight U K i := by
    have : ∑ i ∈ Jᶜ, weight U K i = finrank ℚ U - ∑ i ∈ J, weight U K i := by linarith
    rw [this, mul_sub]
    nlinarith
  have h7 : (((c * #K : ℕ) : ℝ) - ∑ i ∈ Jᶜ, weight U K i) / (c / d) ≤
      d * #K - finrank ℚ U := by
    rw [div_le_iff₀ (div_pos hc' hd'), mul_div_assoc', le_div_iff₀ hd']
    push_cast
    linarith
  have h8 : log ((d : ℝ) / c) = -log (c / d) := by rw [← log_inv, inv_div]
  rw [h8]
  push_cast at h1 h7
  have h9 : (d : ℝ) * #K = j * #K + c * #K := by rw [h5]; ring
  linarith

end Bounds

end StatMech.CutCount.LatticeInvariant
