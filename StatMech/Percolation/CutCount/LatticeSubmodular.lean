module

public import StatMech.Percolation.CutCount.LatticeGram

/-!
# Covolumes of sums and intersections

The squared covolume of the integral vectors is submodular. It follows that a space of least
dimension among those of negative energy `log (gram U) - κ dim U` makes the energy of every sum of
its images decrease at a fixed rate per dimension.
-/

@[expose] public section
noncomputable section
open Finset Matrix Module Real
namespace StatMech.CutCount.LatticeSubmodular
open LatticeGram

variable {E α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-! ### Submodularity -/

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem rows_elim (F : Finset E) (a : α → E →₀ ℤ) (b : β → E →₀ ℤ) :
    rows ℝ F (Sum.elim a b) = fromRows (rows ℝ F a) (rows ℝ F b) := by
  ext i e
  cases i <;> rfl

theorem gramDet_submodular {a : α → E →₀ ℤ} {b : β → E →₀ ℤ} {c : γ → E →₀ ℤ}
    (hb : LinearIndependent ℚ fun i ↦ toRat (Sum.elim a b i))
    (h : LinearIndependent ℚ fun i ↦ toRat (Sum.elim a (Sum.elim b c) i)) :
    gramDet (Sum.elim a (Sum.elim b c)) * gramDet a ≤
      gramDet (Sum.elim a b) * gramDet (Sum.elim a c) := by
  classical
  obtain ⟨F, hF⟩ := exists_support (Sum.elim a (Sum.elim b c))
  have ha : LinearIndependent ℚ fun i ↦ toRat (a i) := hb.comp Sum.inl Sum.inl_injective
  have e1 := gramDet_eq ℝ hF
  have e2 := gramDet_eq ℝ (F := F) (v := a) fun i ↦ hF (Sum.inl i)
  have e3 := gramDet_eq ℝ (F := F) (v := Sum.elim a b) (by
    rintro (i | i)
    exacts [hF (Sum.inl i), hF (Sum.inr (Sum.inl i))])
  have e4 := gramDet_eq ℝ (F := F) (v := Sum.elim a c) (by
    rintro (i | i)
    exacts [hF (Sum.inl i), hF (Sum.inr (Sum.inr i))])
  have h1 := Int.cast_ne_zero (α := ℝ).mpr (gramDet_ne_zero_iff.mpr ha)
  have h2 := Int.cast_ne_zero (α := ℝ).mpr (gramDet_ne_zero_iff.mpr hb)
  have h3 := Int.cast_ne_zero (α := ℝ).mpr (gramDet_ne_zero_iff.mpr h)
  rw [e2] at h1
  rw [e3, rows_elim] at h2
  rw [e1, rows_elim, rows_elim] at h3
  have h4 := LatticeDet.det_submodular h1 h2 h3
  rw [← rows_elim, ← rows_elim, ← rows_elim, ← rows_elim, ← e1, ← e2, ← e3, ← e4] at h4
  exact_mod_cast h4

omit [Fintype α] [DecidableEq α] in
/-- A lattice basis of a subspace extends to one of the whole space. -/
theorem exists_extension {U W : Submodule ℚ (E →₀ ℚ)} (h : U ≤ W) [FiniteDimensional ℚ W]
    (a : Basis α ℤ (lat U)) : ∃ (m : ℕ) (b : Basis (α ⊕ Fin m) ℤ (lat W)),
      ∀ i, (b (Sum.inl i) : E →₀ ℤ) = a i := by
  let N : Submodule ℤ (lat W) := (lat U).comap (lat W).subtype
  have hle : lat U ≤ lat W := fun v hv ↦ h hv
  have ht : IsTorsionFree ℤ (lat W ⧸ N) := by
    refine IsTorsionFree.of_smul_eq_zero fun r x hx ↦ ?_
    obtain ⟨v, rfl⟩ := N.mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    by_cases hr : r = 0
    · exact Or.inl hr
    refine Or.inr ?_
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have h1 : ratMap (r • (v : E →₀ ℤ)) ∈ U := hx
    rw [map_smul, ← Int.cast_smul_eq_zsmul ℚ] at h1
    exact (U.smul_mem_iff (Int.cast_ne_zero.mpr hr)).mp h1
  let e := Submodule.comapSubtypeEquivOfLe hle
  refine ⟨_, (a.map e.symm).sumQuot (finBasis ℤ (lat W ⧸ N)), fun i ↦ ?_⟩
  rw [Basis.sumQuot_inl]
  rfl

/-- **Submodularity** of the squared covolume. -/
theorem gram_submodular (U W : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U]
    [FiniteDimensional ℚ W] : gram (U ⊔ W) * gram (U ⊓ W) ≤ gram U * gram W := by
  have : FiniteDimensional ℚ ↥(U ⊓ W) := Submodule.finiteDimensional_inf_left U W
  let a := latBasis (U ⊓ W)
  obtain ⟨m, b, hb⟩ := exists_extension inf_le_left a
  obtain ⟨n, c, hc⟩ := exists_extension inf_le_right a
  let a' := fun i ↦ (a i : E →₀ ℤ)
  let b' := fun i ↦ (b (Sum.inr i) : E →₀ ℤ)
  let c' := fun i ↦ (c (Sum.inr i) : E →₀ ℤ)
  have eb : (fun i ↦ (b i : E →₀ ℤ)) = Sum.elim a' b' := by
    ext (i | i) : 1
    exacts [hb i, rfl]
  have ec : (fun i ↦ (c i : E →₀ ℤ)) = Sum.elim a' c' := by
    ext (i | i) : 1
    exacts [hc i, rfl]
  have gb := gram_eq b
  have gc := gram_eq c
  have ga := gram_eq a
  have ib := linearIndependent_basis b
  have sb := span_basis b
  have sc := span_basis c
  have cb := card_basis b
  have cc := card_basis c
  have ca := card_basis a
  rw [eb] at gb
  rw [ec] at gc
  replace ib : LinearIndependent ℚ fun i ↦ toRat (Sum.elim a' b' i) := by rwa [← eb]
  replace sb : Submodule.span ℚ (Set.range fun i ↦ toRat (Sum.elim a' b' i)) = U := by rwa [← eb]
  replace sc : Submodule.span ℚ (Set.range fun i ↦ toRat (Sum.elim a' c' i)) = W := by rwa [← ec]
  set v := Sum.elim a' (Sum.elim b' c') with hv
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hcard : Fintype.card (Fin (finrank ℤ (lat (U ⊓ W))) ⊕ Fin m ⊕ Fin n) =
      finrank ℚ ↥(U ⊔ W) := by
    simp only [Fintype.card_sum] at cb cc ⊢
    omega
  have hsub : U ⊔ W ≤ Submodule.span ℚ (Set.range fun i ↦ toRat (v i)) := by
    refine sup_le (sb.ge.trans ?_) (sc.ge.trans ?_)
    · refine Submodule.span_mono ?_
      rintro _ ⟨i | i, rfl⟩
      exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr (Sum.inl i), rfl⟩]
    · refine Submodule.span_mono ?_
      rintro _ ⟨i | i, rfl⟩
      exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr (Sum.inr i), rfl⟩]
  have hmem (i) : toRat (v i) ∈ U ⊔ W := by
    rcases i with i | i | i
    · exact Submodule.mem_sup_left (a i).2.1
    · exact Submodule.mem_sup_left (b (Sum.inr i)).2
    · exact Submodule.mem_sup_right (c (Sum.inr i)).2
  have hind : LinearIndependent ℚ fun i ↦ toRat (v i) := by
    rw [linearIndependent_iff_card_le_finrank_span, hcard]
    have : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun i ↦ toRat (v i))) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    exact Submodule.finrank_mono hsub
  have h1 := gram_le hind hmem hcard
  have h2 := gramDet_submodular ib hind
  have h3 : 0 ≤ gramDet a' := gramDet_nonneg _
  have h4 : ((gram (U ⊔ W) * gram (U ⊓ W) : ℕ) : ℤ) ≤ (gram U * gram W : ℕ) := by
    push_cast
    rw [gb, gc, ga]
    exact (mul_le_mul_of_nonneg_right h1 h3).trans h2
  exact_mod_cast h4

/-! ### Energy -/

/-- The energy of a space: the logarithm of its squared covolume minus `κ` times its dimension. -/
def energy (κ : ℝ) (U : Submodule ℚ (E →₀ ℚ)) : ℝ := log (gram U) - κ * finrank ℚ U

theorem gram_pos (U : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U] : (0 : ℝ) < gram U := by
  exact_mod_cast one_le_gram U

theorem energy_bot (κ : ℝ) : energy κ (⊥ : Submodule ℚ (E →₀ ℚ)) = 0 := by
  simp [energy, gram_bot]

theorem energy_submodular (κ : ℝ) (U W : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U]
    [FiniteDimensional ℚ W] :
    energy κ (U ⊔ W) + energy κ (U ⊓ W) ≤ energy κ U + energy κ W := by
  have : FiniteDimensional ℚ ↥(U ⊓ W) := Submodule.finiteDimensional_inf_left U W
  have h1 : (gram (U ⊔ W) * gram (U ⊓ W) : ℝ) ≤ gram U * gram W := by
    exact_mod_cast gram_submodular U W
  have h2 := log_le_log (mul_pos (gram_pos _) (gram_pos _)) h1
  rw [log_mul (gram_pos _).ne' (gram_pos _).ne', log_mul (gram_pos _).ne' (gram_pos _).ne'] at h2
  have h3 : (finrank ℚ ↥(U ⊔ W) + finrank ℚ ↥(U ⊓ W) : ℝ) = finrank ℚ U + finrank ℚ W := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U W
  have h4 := congrArg (κ * ·) h3
  simp only [mul_add] at h4
  simp only [energy]
  linarith

/-- **Growth.** Let the spaces `W i` have dimension `r` and energy `-c`, and let all their proper
subspaces have nonnegative energy. Then every finite sum of them has energy at most `-c / r` per
dimension. -/
theorem energy_sup_le {I : Type*} {κ c : ℝ} {r : ℕ} (W : I → Submodule ℚ (E →₀ ℚ))
    [∀ i, FiniteDimensional ℚ (W i)] (hr : ∀ i, finrank ℚ (W i) = r)
    (hW : ∀ i, energy κ (W i) = -c) (hc : 0 ≤ c) (hmin : ∀ i, ∀ V < W i, 0 ≤ energy κ V)
    (s : Finset I) : r * energy κ (s.sup W) ≤ -c * finrank ℚ ↥(s.sup W) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (∅ : Finset I).sup W = ⊥ := sup_empty
    rw [h0, energy_bot, finrank_bot]
    simp
  | insert i s _ ih =>
    rw [sup_insert, sup_comm]
    set V := s.sup W
    by_cases h : W i ≤ V
    · rwa [sup_eq_left.mpr h]
    have h1 := energy_submodular κ V (W i)
    have h2 := hmin i (V ⊓ W i) (inf_le_right.lt_of_ne fun h' ↦ h (inf_eq_right.mp h'))
    have h3 : (finrank ℚ ↥(V ⊔ W i) : ℝ) ≤ finrank ℚ V + r := by
      rw [← hr i]
      exact_mod_cast Submodule.finrank_add_le_finrank_add_finrank V (W i)
    rw [hW] at h1
    have h4 : energy κ (V ⊔ W i) ≤ energy κ V - c := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) r)
    have h6 := mul_le_mul_of_nonneg_left h3 hc
    linarith

/-! ### Extension by short vectors -/

/-- If short integral vectors span `Z`, then `Z` has not much larger covolume than a subspace of
almost the same dimension. -/
theorem gram_le_of_span {Z : Submodule ℚ (E →₀ ℚ)} [FiniteDimensional ℚ Z] {B : ℝ} (hB : 1 ≤ B)
    {S : Set (E →₀ ℤ)} (hS : ∀ w ∈ S, (gramDet fun _ : Unit ↦ w : ℝ) ≤ B)
    (hZ : Submodule.span ℚ (toRat '' S) = Z) (k : ℕ) :
    ∀ U ≤ Z, finrank ℚ Z ≤ finrank ℚ U + k → (gram Z : ℝ) ≤ gram U * B ^ k := by
  induction k with
  | zero =>
    intro U hU hk
    rw [Submodule.eq_of_le_of_finrank_le hU hk, pow_zero, mul_one]
  | succ k ih =>
    intro U hU hk
    have : FiniteDimensional ℚ U := Submodule.finiteDimensional_of_le hU
    have hB0 : 0 ≤ B := one_pos.le.trans hB
    by_cases h : ∀ w ∈ S, toRat w ∈ U
    · have : Z = U := by
        refine le_antisymm ?_ hU
        rw [← hZ, Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        exact h w hw
      rw [this]
      exact le_mul_of_one_le_right (gram_pos U).le (one_le_pow₀ hB)
    push Not at h
    obtain ⟨w, hw, hwU⟩ := h
    set L := Submodule.span ℚ {toRat w} with hL
    have hwZ : toRat w ∈ Z := hZ ▸ Submodule.subset_span ⟨w, hw, rfl⟩
    have hLZ : L ≤ Z := by rwa [hL, Submodule.span_singleton_le_iff_mem]
    have hw0 : toRat w ≠ 0 := fun h0 ↦ hwU (h0 ▸ U.zero_mem)
    have hlt : U < U ⊔ L := by
      refine left_lt_sup.mpr fun h ↦ hwU (h ?_)
      exact Submodule.mem_span_singleton_self _
    have h1 := ih (U ⊔ L) (sup_le hU hLZ) (by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega)
    have h2 : (gram (U ⊔ L) * gram (U ⊓ L) : ℝ) ≤ gram U * gram L := by
      exact_mod_cast gram_submodular U L
    have : FiniteDimensional ℚ ↥(U ⊓ L) := Submodule.finiteDimensional_inf_left U L
    have h3 : (1 : ℝ) ≤ gram (U ⊓ L) := by exact_mod_cast one_le_gram (U ⊓ L)
    have h4 : (gram L : ℝ) ≤ B := by
      refine le_trans ?_ (hS w hw)
      exact_mod_cast gram_le (U := L) (v := fun _ : Unit ↦ w)
        (LinearIndependent.of_subsingleton () hw0) (fun _ ↦ Submodule.mem_span_singleton_self _)
        (by rw [hL, finrank_span_singleton hw0, Fintype.card_unit])
    have h5 : (gram (U ⊔ L) : ℝ) ≤ gram U * B :=
      (le_mul_of_one_le_right (gram_pos _).le h3).trans
        (h2.trans (mul_le_mul_of_nonneg_left h4 (gram_pos U).le))
    calc (gram Z : ℝ) ≤ gram (U ⊔ L) * B ^ k := h1
      _ ≤ gram U * B * B ^ k := mul_le_mul_of_nonneg_right h5 (pow_nonneg hB0 k)
      _ = gram U * B ^ (k + 1) := by ring

/-! ### Relabeling the coordinates -/

/-- A permutation of the coordinates, acting on rational vectors. -/
def act (σ : E ≃ E) : (E →₀ ℚ) ≃ₗ[ℚ] (E →₀ ℚ) := Finsupp.domLCongr σ

@[simp] theorem act_apply (σ : E ≃ E) (f : E →₀ ℚ) (e : E) : act σ f e = f (σ.symm e) := rfl

/-- The image of a space under a permutation of the coordinates. -/
def image (σ : E ≃ E) (U : Submodule ℚ (E →₀ ℚ)) : Submodule ℚ (E →₀ ℚ) :=
  U.map (act σ : (E →₀ ℚ) →ₗ[ℚ] (E →₀ ℚ))

theorem mem_image {σ : E ≃ E} {U : Submodule ℚ (E →₀ ℚ)} {f : E →₀ ℚ} :
    f ∈ image σ U ↔ act σ.symm f ∈ U := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    have : act σ.symm (act σ g) = g := by ext; simp
    exact this.symm ▸ hg
  · intro h
    refine ⟨_, h, ?_⟩
    ext e
    simp

theorem finrank_image (σ : E ≃ E) (U : Submodule ℚ (E →₀ ℚ)) :
    finrank ℚ (image σ U) = finrank ℚ U := (act σ).finrank_map_eq U

scoped instance (σ : E ≃ E) (U : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U] :
    FiniteDimensional ℚ (image σ U) := by
  unfold image
  infer_instance

theorem image_image (σ τ : E ≃ E) (U : Submodule ℚ (E →₀ ℚ)) :
    image σ (image τ U) = image (τ.trans σ) U := by
  ext f
  have : act τ.symm (act σ.symm f) = act (τ.trans σ).symm f := by ext; simp
  rw [mem_image, mem_image, mem_image, this]

theorem image_refl (U : Submodule ℚ (E →₀ ℚ)) : image (Equiv.refl E) U = U := by
  ext f
  have : act (Equiv.refl E).symm f = f := by ext; simp
  rw [mem_image, this]

theorem image_mono (σ : E ≃ E) {U W : Submodule ℚ (E →₀ ℚ)} (h : U ≤ W) :
    image σ U ≤ image σ W := Submodule.map_mono h

theorem gram_image_le (σ : E ≃ E) (U : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U] :
    gram (image σ U) ≤ gram U := by
  let b := latBasis U
  let v := fun i ↦ (b i : E →₀ ℤ).equivMapDomain σ
  have hv (i) : toRat (v i) = act σ (toRat (b i : E →₀ ℤ)) := by
    ext e
    simp [v]
  have h1 : gramDet v = gramDet fun i ↦ (b i : E →₀ ℤ) := by
    rw [gramDet, gramDet]
    congr 1
    ext i j
    simp [v, Finsupp.sum, Finsupp.equivMapDomain]
  have h2 := gram_le (U := image σ U) (v := v) (by
      simp only [hv]
      exact (linearIndependent_basis b).map' _ (act σ).ker)
    (fun i ↦ by
      rw [hv]
      exact Submodule.mem_map_of_mem (b i).2)
    (by rw [finrank_image, card_basis b])
  rw [h1, ← gram_eq b] at h2
  exact_mod_cast h2

/-- The covolume does not depend on the labels of the coordinates. -/
theorem gram_image (σ : E ≃ E) (U : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U] :
    gram (image σ U) = gram U := by
  refine (gram_image_le σ U).antisymm ?_
  have h := gram_image_le σ.symm (image σ U)
  rwa [image_image, Equiv.self_trans_symm, image_refl] at h

theorem energy_image (κ : ℝ) (σ : E ≃ E) (U : Submodule ℚ (E →₀ ℚ)) [FiniteDimensional ℚ U] :
    energy κ (image σ U) = energy κ U := by
  rw [energy, energy, gram_image, finrank_image]

end StatMech.CutCount.LatticeSubmodular
