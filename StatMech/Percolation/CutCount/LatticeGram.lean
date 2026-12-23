module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Localization.Module
public import StatMech.Percolation.CutCount.Defs
public import StatMech.Percolation.CutCount.LatticeDet

/-!
# Integral vectors of a rational space and their covolume

The integral vectors of a finite-dimensional space `U` of finitely supported rational functions form
a free lattice. Every integral basis of `U` has Gram determinant at least `gram U`, and a basis of
the lattice attains it.
-/

@[expose] public section
noncomputable section
open Finset Matrix Module
namespace StatMech.CutCount.LatticeGram

variable {E ι κ : Type*}

/-! ### Gram determinants as matrix products -/

/-- The vectors `v i` as rows over the coordinates in `F`. -/
def rows (R : Type*) [IntCast R] (F : Finset E) (v : ι → E →₀ ℤ) : Matrix ι F R :=
  fun i e ↦ ((v i e : ℤ) : R)

/-- A finite set of coordinates that contains all supports. -/
theorem exists_support [Finite ι] (v : ι → E →₀ ℤ) : ∃ F : Finset E, ∀ i, (v i).support ⊆ F := by
  classical
  have := Fintype.ofFinite ι
  exact ⟨univ.biUnion fun i ↦ (v i).support, fun i ↦
    subset_biUnion_of_mem (fun i ↦ (v i).support) (mem_univ i)⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem gramDet_eq (R : Type*) [CommRing R] {F : Finset E} {v : ι → E →₀ ℤ}
    (h : ∀ i, (v i).support ⊆ F) :
    ((gramDet v : ℤ) : R) = (rows R F v * (rows R F v)ᵀ).det := by
  rw [gramDet, Int.cast_det]
  congr 1
  ext i j
  rw [Matrix.map_apply, of_apply, Finsupp.sum_of_support_subset _ (h i) _ (by simp),
    Matrix.mul_apply, ← sum_coe_sort F]
  push_cast
  rfl

@[simp] theorem toRat_apply (v : E →₀ ℤ) (e : E) : toRat v e = v e := by simp [toRat]

omit [DecidableEq ι] in
theorem linearIndependent_iff {v : ι → E →₀ ℤ} {F : Finset E} (h : ∀ i, (v i).support ⊆ F) :
    LinearIndependent ℚ (fun i ↦ toRat (v i)) ↔
      ∀ g : ι → ℚ, g ᵥ* rows ℚ F v = 0 → g = 0 := by
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun g ↦ ?_
  have : ∑ i, g i • toRat (v i) = 0 ↔ g ᵥ* rows ℚ F v = 0 := by
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · ext e
      have := DFunLike.congr_fun hg (e : E)
      simpa [vecMul, dotProduct, rows, Finset.sum_apply'] using this
    · ext e
      by_cases he : e ∈ F
      · have := congrFun hg ⟨e, he⟩
        simpa [vecMul, dotProduct, rows, Finset.sum_apply'] using this
      · have h0 (i : ι) : v i e = 0 := by
          by_contra h1
          exact he (h i (Finsupp.mem_support_iff.mpr h1))
        simp [Finset.sum_apply', h0]
  rw [this]
  exact imp_congr_right fun _ ↦ funext_iff.symm

/-- The Gram determinant is nonzero exactly for independent vectors. -/
theorem gramDet_ne_zero_iff {v : ι → E →₀ ℤ} :
    gramDet v ≠ 0 ↔ LinearIndependent ℚ fun i ↦ toRat (v i) := by
  obtain ⟨F, hF⟩ := exists_support v
  rw [linearIndependent_iff hF, ← Int.cast_ne_zero (α := ℚ), gramDet_eq ℚ hF]
  refine ⟨fun h g hg ↦ ?_, fun h h0 ↦ ?_⟩
  · refine eq_zero_of_vecMul_eq_zero h ?_
    rw [← vecMul_vecMul, hg, zero_vecMul]
  · obtain ⟨x, hx, h1⟩ := exists_vecMul_eq_zero_iff.mpr h0
    refine hx (h x ?_)
    have h2 := congrArg (· ⬝ᵥ x) h1
    simp only [← vecMul_vecMul, vecMul_transpose, zero_dotProduct] at h2
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_self_eq_zero] at h2
    exact h2

theorem gramDet_nonneg (v : ι → E →₀ ℤ) : 0 ≤ gramDet v := by
  obtain ⟨F, hF⟩ := exists_support v
  have h := (LatticeDet.gram_posSemidef (rows ℝ F v)).det_nonneg
  rw [← gramDet_eq ℝ hF] at h
  exact_mod_cast h

theorem one_le_gramDet {v : ι → E →₀ ℤ} (h : LinearIndependent ℚ fun i ↦ toRat (v i)) :
    1 ≤ gramDet v :=
  (gramDet_nonneg v).lt_of_ne (gramDet_ne_zero_iff.mpr h).symm

theorem gramDet_reindex (e : κ ≃ ι) (v : ι → E →₀ ℤ) : gramDet (fun k ↦ v (e k)) = gramDet v :=
  det_submatrix_equiv_self e (of fun i j ↦ (v i).sum fun x a ↦ a * v j x)

/-- An integral change of basis multiplies the Gram determinant by a square. -/
theorem gramDet_combination {v w : ι → E →₀ ℤ} (M : Matrix ι ι ℤ)
    (h : ∀ i, v i = ∑ j, M i j • w j) : gramDet v = M.det ^ 2 * gramDet w := by
  classical
  obtain ⟨F, hF⟩ := exists_support (Sum.elim v w)
  have hv := gramDet_eq ℤ (v := v) fun i ↦ hF (Sum.inl i)
  have hw := gramDet_eq ℤ (v := w) fun i ↦ hF (Sum.inr i)
  have hM : rows ℤ F v = M * rows ℤ F w := by
    ext i e
    simp [rows, h i, Matrix.mul_apply, Finset.sum_apply']
  simp only [Int.cast_id] at hv hw
  rw [hv, hw, hM, transpose_mul, Matrix.mul_assoc, det_mul, ← Matrix.mul_assoc, det_mul,
    det_transpose]
  ring

/-! ### The lattice of integral vectors -/

/-- An integral vector as a rational one, as a linear map. -/
def ratMap : (E →₀ ℤ) →ₗ[ℤ] (E →₀ ℚ) where
  toFun := toRat
  map_add' u v := by ext; simp
  map_smul' c u := by ext; simp

theorem ratMap_injective : Function.Injective (ratMap (E := E)) := by
  intro u v h
  ext e
  have := DFunLike.congr_fun h e
  simpa [ratMap] using this

/-- The integral vectors of `U`. -/
def lat (U : Submodule ℚ (E →₀ ℚ)) : Submodule ℤ (E →₀ ℤ) :=
  (U.restrictScalars ℤ).comap ratMap

theorem mem_lat {U : Submodule ℚ (E →₀ ℚ)} {v : E →₀ ℤ} : v ∈ lat U ↔ toRat v ∈ U := Iff.rfl

/-- A finite-dimensional space has finite support. -/
theorem exists_support_submodule (U : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U] :
    ∃ F : Finset E, ∀ f ∈ U, f.support ⊆ F := by
  classical
  obtain ⟨S, hS⟩ := (Submodule.fg_top U).mp Module.Finite.fg_top
  refine ⟨S.biUnion Finsupp.support, fun f hf ↦ ?_⟩
  have h : U ≤ Finsupp.supported ℚ ℚ (S.biUnion Finsupp.support : Set E) := by
    rw [← hS, Submodule.span_le]
    intro g hg
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    exact_mod_cast subset_biUnion_of_mem Finsupp.support hg
  exact_mod_cast (Finsupp.mem_supported ℚ f).mp (h hf)

scoped instance finite_lat (U : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U] :
    Module.Finite ℤ (lat U) := by
  obtain ⟨F, hF⟩ := exists_support_submodule U
  let r : lat U →ₗ[ℤ] (F → ℤ) :=
    { toFun := fun v e ↦ (v : E →₀ ℤ) e
      map_add' := fun u v ↦ by ext; simp
      map_smul' := fun c v ↦ by ext; simp }
  refine Module.Finite.of_injective r fun u v h ↦ Subtype.ext (Finsupp.ext fun e ↦ ?_)
  by_cases he : e ∈ F
  · exact congrFun h ⟨e, he⟩
  · have h0 (w : lat U) : (w : E →₀ ℤ) e = 0 := by
      have h1 := fun h2 ↦ he (hF _ (mem_lat.mp w.2) h2)
      simpa using h1
    rw [h0, h0]

/-- Every rational vector has an integral multiple. -/
theorem exists_int_multiple (f : E →₀ ℚ) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ v : E →₀ ℤ, toRat v = (N : ℚ) • f := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by ext; simp⟩
  | add f g hf hg =>
    obtain ⟨N, hN, v, hv⟩ := hf
    obtain ⟨M, hM, w, hw⟩ := hg
    refine ⟨N * M, mul_ne_zero hN hM, M • v + N • w, ?_⟩
    ext e
    have h1 := DFunLike.congr_fun hv e
    have h2 := DFunLike.congr_fun hw e
    simp only [toRat_apply, Finsupp.smul_apply, smul_eq_mul] at h1 h2
    simp only [toRat_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    push_cast
    rw [h1, h2]
    ring
  | single e q =>
    refine ⟨q.den, by exact_mod_cast q.den_ne_zero, Finsupp.single e q.num, ?_⟩
    ext x
    rw [toRat_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · simp [mul_comm, Rat.mul_den_eq_num]
    · simp

omit [Fintype ι] [DecidableEq ι] in
/-- A lattice basis is a rational basis. -/
theorem linearIndependent_basis {U : Submodule ℚ (E →₀ ℚ)} (b : Basis ι ℤ (lat U)) :
    LinearIndependent ℚ fun i ↦ toRat (b i : E →₀ ℤ) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  exact (b.linearIndependent.map' (lat U).subtype (Submodule.ker_subtype _)).map' ratMap
    (LinearMap.ker_eq_bot.mpr ratMap_injective)

omit [DecidableEq ι] in
theorem span_basis {U : Submodule ℚ (E →₀ ℚ)} (b : Basis ι ℤ (lat U)) :
    Submodule.span ℚ (Set.range fun i ↦ toRat (b i : E →₀ ℤ)) = U := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
  · rintro _ ⟨i, rfl⟩
    exact (b i).2
  · obtain ⟨N, hN, v, hv⟩ := exists_int_multiple f
    have hv' : v ∈ lat U := by
      rw [mem_lat, hv]
      exact U.smul_mem _ hf
    have h1 : toRat v = ∑ i, (b.repr ⟨v, hv'⟩ i : ℚ) • toRat (b i : E →₀ ℤ) := by
      have h2 := congrArg (fun w : lat U ↦ ratMap (w : E →₀ ℤ)) (b.sum_repr ⟨v, hv'⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h2
      refine Eq.trans h2.symm (sum_congr rfl fun i _ ↦ ?_)
      exact (Int.cast_smul_eq_zsmul ℚ _ _).symm
    have h3 : f = (N : ℚ)⁻¹ • toRat v := by
      rw [hv, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hN), one_smul]
    rw [h3, h1]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

omit [DecidableEq ι] in
theorem card_basis {U : Submodule ℚ (E →₀ ℚ)} (b : Basis ι ℤ (lat U)) :
    Fintype.card ι = finrank ℚ U := by
  have := finrank_span_eq_card (linearIndependent_basis b)
  rw [span_basis b] at this
  exact this.symm

/-- Every integral basis has Gram determinant at least `gram U`. -/
theorem gram_le {U : Submodule ℚ (E →₀ ℚ)} {v : ι → E →₀ ℤ}
    (h : LinearIndependent ℚ fun i ↦ toRat (v i)) (hU : ∀ i, toRat (v i) ∈ U)
    (hc : Fintype.card ι = finrank ℚ U) : (gram U : ℤ) ≤ gramDet v := by
  let e : Fin (finrank ℚ U) ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  have h1 : gram U ≤ (gramDet v).toNat := by
    refine Nat.sInf_le ⟨fun k ↦ v (e k), ?_, fun k ↦ hU _, ?_⟩
    · exact h.comp e e.injective
    · rw [gramDet_reindex, Int.toNat_of_nonneg (gramDet_nonneg v)]
  have h2 := Int.toNat_of_nonneg (gramDet_nonneg v)
  omega

/-- A basis of the lattice of integral vectors attains `gram U`. -/
theorem gram_eq {U : Submodule ℚ (E →₀ ℚ)} (b : Basis ι ℤ (lat U)) :
    (gram U : ℤ) = gramDet fun i ↦ (b i : E →₀ ℤ) := by
  refine le_antisymm (gram_le (linearIndependent_basis b) (fun i ↦ (b i).2) (card_basis b)) ?_
  let e : Fin (finrank ℚ U) ≃ ι := (Fintype.equivFinOfCardEq (card_basis b)).symm
  have hne : {k : ℕ | ∃ v : Fin (finrank ℚ U) → E →₀ ℤ, LinearIndependent ℚ (fun i ↦ toRat (v i)) ∧
      (∀ i, toRat (v i) ∈ U) ∧ (k : ℤ) = gramDet v}.Nonempty :=
    ⟨(gramDet fun k ↦ (b (e k) : E →₀ ℤ)).toNat, _,
      (linearIndependent_basis b).comp e e.injective, fun k ↦ (b (e k)).2,
      Int.toNat_of_nonneg (gramDet_nonneg _)⟩
  obtain ⟨v, hv, hU, hk⟩ := Nat.sInf_mem hne
  change ((gram U : ℕ) : ℤ) = _ at hk
  let b' := b.reindex e.symm
  have h1 := gramDet_combination (v := v) (w := fun k ↦ (b' k : E →₀ ℤ))
    (fun i j ↦ b'.repr ⟨v i, hU i⟩ j) fun i ↦ by
      have := congrArg (lat U).subtype (b'.sum_repr ⟨v i, hU i⟩)
      rw [map_sum] at this
      exact this.symm
  have h2 : gramDet (fun k ↦ (b' k : E →₀ ℤ)) = gramDet fun i ↦ (b i : E →₀ ℤ) := by
    simpa [b'] using gramDet_reindex e fun i ↦ (b i : E →₀ ℤ)
  rw [hk, h1, h2]
  have h3 : gramDet v ≠ 0 := gramDet_ne_zero_iff.mpr hv
  rw [h1] at h3
  have h4 := left_ne_zero_of_mul h3
  have h5 := gramDet_nonneg fun i ↦ (b i : E →₀ ℤ)
  nlinarith [Int.one_le_abs h4, sq_nonneg (Matrix.det fun i j ↦ b'.repr ⟨v i, hU i⟩ j),
    (sq_nonneg (Matrix.det fun i j ↦ b'.repr ⟨v i, hU i⟩ j)).lt_of_ne h4.symm]

/-- The lattice of integral vectors has a basis indexed by `Fin`. -/
def latBasis (U : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U] :
    Basis (Fin (finrank ℤ (lat U))) ℤ (lat U) := finBasis ℤ (lat U)

theorem one_le_gram (U : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U] : 1 ≤ gram U := by
  have h := one_le_gramDet (linearIndependent_basis (latBasis U))
  rw [← gram_eq (latBasis U)] at h
  exact_mod_cast h

theorem gram_bot : gram (⊥ : Submodule ℚ (E →₀ ℚ)) = 1 := by
  have h := gram_le (U := (⊥ : Submodule ℚ (E →₀ ℚ))) (v := (Empty.elim : Empty → E →₀ ℤ))
    linearIndependent_empty_type (by simp) (by simp)
  rw [gramDet, det_isEmpty] at h
  have := one_le_gram (⊥ : Submodule ℚ (E →₀ ℚ))
  omega

end StatMech.CutCount.LatticeGram
