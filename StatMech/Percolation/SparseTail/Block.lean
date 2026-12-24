module

public import StatMech.Percolation.SparseTail.Cube
public import StatMech.Percolation.SparseTail.Marks

/-!
# The first block

The interval `{1, …, N}` with the points of a sparse cube as marked points is a first block for the
renormalization. If one cluster contains almost all rich points of the cube, then the block is good.
In two copies of the block a proportion of at least `ϑ² / 8` of the points is rich in both, except
with probability `2 exp (-ϑ² 2^m / 4)`, where `ϑ` is the probability of a rich point.

* `SparseCube.marks`: the block.
* `SparseCube.captured_subset_good`: the block is good.
* `SparseCube.real_thin_le`: points that are rich in both copies.
* `SparseCube.card_place_le`: the number of points of the cube at the same place.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
namespace StatMech.Excess.SparseCube
open Digits Fibres Majority
open Renorm (local_rich seenFrom_mem_rich)
open TwoClusters (seenFrom)

variable {K : ℕ → ℝ≥0} {N R n m k y d : ℕ} {E : ℕ → ℕ} {F : Fin k → ℕ} {δ δ' : ℝ}

/-- The interval `{1, …, N}` with the points of the cube as marked points. -/
def marks (h : Shape N R m k E F) (hy : Middle N y) (n : ℕ) :
    Marks ((Fin k → Bool) × (Fin m → Bool)) where
  size := N
  pos := place F E y
  rich c := Rich R n ((place F E y c : ℤ) + 1)
  pos_lt c := by
    have := (h.place_le hy c).2
    omega
  local_rich c := by
    have h₁ := h.place_le hy c
    have h₂ := h.window_le
    have h₃ := hy.1
    exact local_rich (by omega) (by omega)

/-- If one cluster contains almost all rich points, then the block is good. -/
theorem captured_subset_good (h : Shape N R m k E F) (hy : Middle N y) (hδ : 3 * δ ≤ δ') :
    Captured N R n m F E y (3 * δ * (2 ^ k * 2 ^ m)) ⊆ (marks h hy n).Good N {0} δ' := by
  rintro ω ⟨t, ht⟩
  refine ⟨t, le_trans (Nat.cast_le.mpr (card_le_card_of_injOn Prod.snd (fun e he ↦ ?_)
    fun e he e' he' hee ↦ ?_)) (ht.trans ?_)⟩
  · obtain ⟨he₀, h₁, h₂⟩ := mem_filter.mp he
    have h₀ : e.1 = 0 := mem_singleton.mp (mem_product.mp he₀).1
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · have h₁ : seenFrom e.1 ω ∈ Rich R n ((place F E y e.2 : ℤ) + 1) := h₁
      rwa [h₀, seenFrom_mem_rich, Nat.cast_zero, add_zero] at h₁
    · rw [h₀, zero_add] at h₂
      exact h₂
  · have h₁ := mem_singleton.mp (mem_product.mp (mem_filter.mp he).1).1
    have h₂ := mem_singleton.mp (mem_product.mp (mem_filter.mp he').1).1
    exact Prod.ext (h₁.trans h₂.symm) hee
  · refine (mul_le_mul_of_nonneg_right hδ (by positivity)).trans_eq ?_
    simp [Fintype.card_prod]

/-- Two points of a fibre and their windows. -/
theorem lt_abs_place_sub (h : Shape N R m k E F) (u : Fin k → Bool) {z z' : Fin m → Bool}
    (hne : z ≠ z') : 2 * (R : ℤ) <
      |((place F E y (u, z) + 1 : ℕ) : ℤ) - (place F E y (u, z') + 1 : ℕ)| := by
  have h₁ := le_two_mul_abs_lift_sub h.growth hne
  have h₂ : (8 * R : ℤ) < E 0 := by exact_mod_cast h.window
  have h₃ : ((place F E y (u, z) + 1 : ℕ) : ℤ) - (place F E y (u, z') + 1 : ℕ) =
      (offset E z : ℤ) - offset E z' := by
    simp only [place]
    push_cast
    ring
  rw [h₃]
  linarith [Int.natCast_nonneg R]

/-- **Points that are rich in both copies.** -/
theorem real_thin_le (K : ℕ → ℝ≥0) (h : Shape N R m k E F) (hy : Middle N y) (n : ℕ) (hd : N ≤ d) :
    (lineLaw K).real ((marks h hy n).Thin d ((lineLaw K).real (Rich R n 0) ^ 2 / 8)) ≤
      2 * Real.exp (-((lineLaw K).real (Rich R n 0) ^ 2 / 4 * 2 ^ m)) := by
  set ϑ := (lineLaw K).real (Rich R n 0) with hϑ
  let x (u : Fin k → Bool) (z : Fin m → Bool) : ℕ := place F E y (u, z) + 1
  let Y (u : Fin k → Bool) : Set (Config 1) :=
    {ω | (#{z | ω ∈ Rich R n (x u z) ∧ ω ∈ Rich R n ((x u z : ℤ) + d)} : ℝ) ≤ ϑ ^ 2 / 4 * 2 ^ m}
  have hY (u : Fin k → Bool) : (lineLaw K).real (Y u) ≤ Real.exp (-(ϑ ^ 2 / 4 * 2 ^ m)) := by
    have h₁ := real_few_pairs_le (R := R) (d := d) K n (x := x u)
      (fun z z' hne ↦ lt_abs_place_sub h u hne) fun z z' _ ↦ by
        have h₂ := (h.place_le hy (u, z')).2
        have h₃ := h.window_le
        have h₄ := (h.place_le hy (u, z)).1
        have h₅ := hy.1
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        simp only [x]
        push_cast
        omega
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h₁
    push_cast at h₁
    exact h₁
  have hmany := real_many_le (lineLaw K) univ Y (a := (2 : ℝ) ^ k / 2) (by positivity)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hmany.trans ?_)
  · by_contra hno
    have hno : (#{u | ω ∈ Y u} : ℝ) < 2 ^ k / 2 := not_le.mp hno
    have hω : (#{c | ω ∈ (marks h hy n).rich c ∧ seenFrom d ω ∈ (marks h hy n).rich c} : ℝ) <
      ϑ ^ 2 / 8 * Fintype.card ((Fin k → Bool) × (Fin m → Bool)) := hω
    refine hω.not_ge ?_
    have h₁ : (#{c | ω ∈ (marks h hy n).rich c ∧ seenFrom d ω ∈ (marks h hy n).rich c} : ℝ) =
        ∑ u, (#{z | ω ∈ Rich R n (x u z) ∧ ω ∈ Rich R n ((x u z : ℤ) + d)} : ℝ) := by
      simp only [card_filter, Fintype.sum_prod_type]
      push_cast
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun z _ ↦ ?_
      refine if_congr (and_congr ?_ ?_) rfl rfl
      · exact iff_of_eq (congrArg (ω ∈ Rich R n ·) (by simp only [x]; push_cast; rfl))
      · refine seenFrom_mem_rich.trans (iff_of_eq (congrArg (ω ∈ Rich R n ·) ?_))
        simp only [x]
        push_cast
        rfl
    have h₂ : (2 : ℝ) ^ k = #{u | ω ∈ Y u} + #{u | ω ∉ Y u} := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin k → Bool))) fun u ↦ ω ∈ Y u
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      exact_mod_cast this.symm
    rw [h₁]
    calc ϑ ^ 2 / 8 * (Fintype.card ((Fin k → Bool) × (Fin m → Bool)) : ℕ)
        = 2 ^ k / 2 * (ϑ ^ 2 / 4 * 2 ^ m) := by
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          push_cast
          ring
      _ ≤ #{u | ω ∉ Y u} * (ϑ ^ 2 / 4 * 2 ^ m) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ∑ u with ω ∉ Y u, ϑ ^ 2 / 4 * 2 ^ m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u with ω ∉ Y u,
            (#{z | ω ∈ Rich R n (x u z) ∧ ω ∈ Rich R n ((x u z : ℤ) + d)} : ℝ) :=
          sum_le_sum fun u hu ↦ (not_le.mp (mem_filter.mp hu).2).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
  · refine (div_le_div_of_nonneg_right (sum_le_sum fun u _ ↦ hY u) (by positivity)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

/-- The number of points of the cube at the same place. -/
theorem card_place_le {b : ℕ} (hb : ∀ v, #{u | lift F u = v} ≤ b) (v : ℕ) :
    #{c : (Fin k → Bool) × (Fin m → Bool) | place F E y c = v} ≤ 2 ^ m * b := by
  rw [card_filter, Fintype.sum_prod_type_right]
  refine (sum_le_sum fun z _ ↦ ?_).trans_eq (b := ∑ _z : Fin m → Bool, b) (by simp)
  rw [← card_filter]
  refine (card_le_card fun u hu ↦ ?_).trans (hb (v - y - offset E z))
  have : place F E y (u, z) = v := (mem_filter.mp hu).2
  simp only [place] at this
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

end StatMech.Excess.SparseCube
