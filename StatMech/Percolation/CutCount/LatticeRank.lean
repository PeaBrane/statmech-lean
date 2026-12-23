module

public import Mathlib.Algebra.Group.UniqueProds.VectorSpace
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import StatMech.Percolation.CutCount.LatticeSymmetry

/-!
# The dimension of a sum of many translates

Let `j` be the least number of directions that determine the hull of a space of cycles. Inside a
cube of side `m` the images of this space span a space whose dimension is at least `j (m - C)^d`.
The reason is that the hull contains `j` elements with triangular direction components, whose
translates are independent because Laurent polynomials have no zero divisors.
-/

@[expose] public section
noncomputable section
open Finset Module
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount.LatticeRank
open LatticeSubmodular LatticeInvariant LatticeSymmetry

variable {d : ℕ}

/-! ### Boxes and finite parts of the hull -/

/-- The integer points with all coordinates in `[l, u)`. -/
def box (d : ℕ) (l u : ℤ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Ico l u

theorem mem_box {l u : ℤ} {x : Fin d → ℤ} : x ∈ box d l u ↔ ∀ i, l ≤ x i ∧ x i < u := by
  simp [box]

theorem card_box (l u : ℤ) : #(box d l u) = (u - l).toNat ^ d := by simp [box]

/-- The sum of the images of `U` under motions with translation vector in a box. -/
def part (U : Submodule ℚ (Edge d →₀ ℚ)) (l u : ℤ) : Submodule ℚ (Edge d →₀ ℚ) :=
  (box d l u ×ˢ univ).sup fun m ↦ image (move m) U

scoped instance (U : Submodule ℚ (Edge d →₀ ℚ)) [FiniteDimensional ℚ U] (l u : ℤ) :
    FiniteDimensional ℚ (part U l u) := by
  unfold part
  infer_instance

theorem image_le_part {U : Submodule ℚ (Edge d →₀ ℚ)} {l u : ℤ} {m : Motion d}
    (hm : m.1 ∈ box d l u) : image (move m) U ≤ part U l u :=
  le_sup (f := fun m ↦ image (move m) U) (mem_product.mpr ⟨hm, mem_univ _⟩)

theorem part_le_hull (U : Submodule ℚ (Edge d →₀ ℚ)) (l u : ℤ) : part U l u ≤ hull U :=
  Finset.sup_le fun m _ ↦ le_iSup (fun m ↦ image (move m) U) m

theorem part_mono (U : Submodule ℚ (Edge d →₀ ℚ)) {l u l' u' : ℤ} (hl : l' ≤ l) (hu : u ≤ u') :
    part U l u ≤ part U l' u' := by
  refine Finset.sup_le fun m hm ↦ image_le_part (mem_box.mpr fun i ↦ ?_)
  have := mem_box.mp (mem_product.mp hm).1 i
  omega

/-- Every element of the hull lies in a finite part. -/
theorem exists_part {U : Submodule ℚ (Edge d →₀ ℚ)} {f : Edge d →₀ ℚ} (hf : f ∈ hull U) :
    ∃ C : ℕ, f ∈ part U (-C) C := by
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hf
  let C := s.sup fun m ↦ univ.sup fun i ↦ (m.1 i).natAbs + 1
  refine ⟨C, (iSup₂_le fun m hm ↦ image_le_part (mem_box.mpr fun i ↦ ?_)) hs⟩
  have h1 : (m.1 i).natAbs + 1 ≤ C :=
    (le_sup (f := fun i ↦ (m.1 i).natAbs + 1) (mem_univ i)).trans
      (le_sup (f := fun m : Motion d ↦ univ.sup fun i ↦ (m.1 i).natAbs + 1) hm)
  omega

/-- The translation by `a`. -/
def shift (a : Fin d → ℤ) : Edge d ≃ Edge d := move (a, Equiv.refl _)

theorem act_shift_apply (a : Fin d → ℤ) (f : Edge d →₀ ℚ) (x : Fin d → ℤ) (i : Fin d) :
    act (shift a) f (x, i) = f (x - a, i) := rfl

theorem act_shift_mem {U : Submodule ℚ (Edge d →₀ ℚ)} {l u l' u' : ℤ} {a : Fin d → ℤ}
    (ha : a ∈ box d l' u') {f : Edge d →₀ ℚ} (hf : f ∈ part U l u) :
    act (shift a) f ∈ part U (l + l') (u + u') := by
  have h : (part U l u).map (act (shift a) : (Edge d →₀ ℚ) →ₗ[ℚ] (Edge d →₀ ℚ)) ≤
      part U (l + l') (u + u') := by
    rw [Submodule.map_le_iff_le_comap]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [← Submodule.map_le_iff_le_comap]
    have h1 := image_image (shift a) (move m) U
    rw [shift, move_trans] at h1
    refine h1.le.trans (image_le_part (mem_box.mpr fun i ↦ ?_))
    have h2 := mem_box.mp (mem_product.mp hm).1 i
    have h3 := mem_box.mp ha i
    change _ ≤ m.1 i + a i ∧ m.1 i + a i < _
    omega
  exact h (Submodule.mem_map_of_mem hf)

/-! ### Independence of translates -/

/-- The component of a function on edges in one direction, as a Laurent polynomial. -/
def component (f : Edge d →₀ ℚ) (k : Fin d) : AddMonoidAlgebra ℚ (Fin d → ℤ) :=
  .ofCoeff (f.comapDomain (fun x ↦ (x, k)) fun _ _ _ _ h ↦ congrArg Prod.fst h)

theorem coeff_component (f : Edge d →₀ ℚ) (k : Fin d) (x : Fin d → ℤ) :
    (component f k).coeff x = f (x, k) := rfl

/-- Translates of elements with triangular direction components are independent. -/
theorem linearIndependent_shift {J : Finset (Fin d)} {v : J → Edge d →₀ ℚ}
    (hv : ∀ k : J, ∀ x, ∀ i ∈ J, i ≠ k → v k (x, i) = 0) (hv' : ∀ k : J, ∃ x, v k (x, k) ≠ 0)
    (A : Finset (Fin d → ℤ)) :
    LinearIndependent ℚ fun p : J × A ↦ act (shift p.2.1) (v p.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  rintro g hg ⟨k, a⟩
  let P : AddMonoidAlgebra ℚ (Fin d → ℤ) := ∑ b : A, .single b.1 (g (k, b))
  have h1 : P * component (v k) k = 0 := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun x ↦ ?_)
    have h2 := DFunLike.congr_fun hg (x, k.1)
    rw [Finset.sum_apply', Fintype.sum_prod_type, sum_eq_single k] at h2
    · rw [sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) h2
      rw [AddMonoidAlgebra.coeff_single_mul_apply, coeff_component, Finsupp.smul_apply,
        act_shift_apply, smul_eq_mul, neg_add_eq_sub]
    · intro i _ hi
      refine sum_eq_zero fun b _ ↦ ?_
      rw [Finsupp.smul_apply, act_shift_apply, hv i _ k k.2 fun h ↦ hi (Subtype.ext h.symm),
        smul_zero]
    · simp
  have h2 : component (v k) k ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := hv' k
    have := DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff h) x
    exact hx this
  have h3 := (mul_eq_zero.mp h1).resolve_right h2
  have h4 := DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff h3) a.1
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', sum_eq_single a] at h4
  · simpa using h4
  · intro b _ hb
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    exact fun h ↦ hb (Subtype.ext h)
  · simp

/-- **The rank of the hull.** A nonzero space `U` of cycles has a number `1 ≤ j ≤ d - 1` such that
any `j` directions determine the hull of `U`, and the images of `U` with translation vector in
`[l, u)^d` span at least `j (u - l - C)^d` dimensions. -/
theorem exists_rank {U : Submodule ℚ (Edge d →₀ ℚ)} [FiniteDimensional ℚ U] (h0 : U ≠ ⊥)
    (hU : U ≤ cycles d) : ∃ j : ℕ, 1 ≤ j ∧ j + 1 ≤ d ∧
      (∀ J : Finset (Fin d), #J = j → Determined (hull U) J) ∧
      ∃ C : ℕ, ∀ l u : ℤ, j * (u - l - C).toNat ^ d ≤ finrank ℚ (part U l u) := by
  classical
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hd : 1 ≤ d := by
    by_contra h
    refine hf0 (Finsupp.ext fun e ↦ ?_)
    have := e.2.2
    omega
  let P : ℕ → Prop := fun j ↦ ∃ J : Finset (Fin d), #J = j ∧ Determined (hull U) J
  have hP : P (d - 1) := by
    obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d))) (n := d - 1)
      (by simp)
    exact ⟨J, hJ, (determined_cycles hJ).mono (hull_le_cycles hU)⟩
  have hex : ∃ j, P j := ⟨_, hP⟩
  set j := Nat.find hex with hj
  obtain ⟨J, hJ, hJd⟩ := Nat.find_spec hex
  have hmin (K : Finset (Fin d)) (hK : #K < j) : ¬Determined (hull U) K :=
    fun h ↦ Nat.find_min hex hK ⟨K, rfl, h⟩
  have hj1 : 1 ≤ j := by
    by_contra h
    have hJ0 : J = ∅ := card_eq_zero.mp (by omega)
    exact hf0 (hJd f (le_hull U hf) (by simp [hJ0]))
  have hj2 : j ≤ d - 1 := Nat.find_min' hex hP
  refine ⟨j, hj1, by omega, fun K hK ↦ determined_of_card (hJ.trans hK.symm) hJd, ?_⟩
  have hv (k : J) : ∃ v ∈ hull U, (∀ x, ∀ i ∈ J, i ≠ k → v (x, i) = 0) ∧
      ∃ x, v (x, k.1) ≠ 0 := by
    have h1 := hmin (J.erase k) (by
      rw [card_erase_of_mem k.2, hJ]
      omega)
    simp only [Determined] at h1
    push Not at h1
    obtain ⟨v, hv, hv0, hne⟩ := h1
    refine ⟨v, hv, fun x i hi hik ↦ hv0 x i (mem_erase.mpr ⟨hik, hi⟩), ?_⟩
    by_contra! h2
    refine hne (hJd v hv fun x i hi ↦ ?_)
    by_cases hik : i = k
    · rw [hik, h2]
    · exact hv0 x i (mem_erase.mpr ⟨hik, hi⟩)
  choose v hvU hv0 hv1 using hv
  choose C hC using fun k ↦ exists_part (hvU k)
  refine ⟨2 * univ.sup C, fun l u ↦ ?_⟩
  set D := univ.sup C with hD
  let A := box d (l + D) (u - D)
  have hmem (p : J × A) : act (shift p.2.1) (v p.1) ∈ part U l u := by
    have h1 : C p.1 ≤ D := le_sup (mem_univ p.1)
    exact part_mono U (by omega) (by omega) (act_shift_mem p.2.2 (hC p.1))
  have h2 := linearIndependent_shift hv0 hv1 A
  have h3 : LinearIndependent ℚ fun p : J × A ↦
      (⟨act (shift p.2.1) (v p.1), hmem p⟩ : part U l u) :=
    LinearIndependent.of_comp (part U l u).subtype h2
  have h4 := h3.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hJ, card_box] at h4
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ d)) h4
  omega

end StatMech.CutCount.LatticeRank
