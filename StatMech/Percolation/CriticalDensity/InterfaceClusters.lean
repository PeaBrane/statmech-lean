module

public import StatMech.Percolation.CriticalDensity.Defs

/-!
# Dense clusters in two sets of points

Clusters are the fibers of a labelling. If the large clusters have density at most `θ + ζ` in two
sets and the density of connected pairs is nearly `θ²`, then one cluster has density nearly `θ` in
both sets. A cluster of density more than half of that of all large clusters is unique.
-/
@[expose] public section
noncomputable section
open Classical Finset
open StatMech.Network (openBonds)
open Peapods.LongRange (Config)
namespace StatMech.Excess.Interface

variable {V γ : Type*} [Fintype V] [DecidableEq V] (κ : V → γ)

/-- The points with the label of `x`. -/
def cls (x : V) : Finset V := univ.filter fun y ↦ κ x = κ y

/-- The points of `I` whose cluster has at least `A` points. -/
def big (A : ℕ) (I : Finset V) : Finset V := I.filter fun x ↦ A ≤ (cls κ x).card

variable {κ}

omit [DecidableEq V] in
theorem mem_cls {x y : V} : y ∈ cls κ x ↔ κ x = κ y := by simp [cls]

omit [DecidableEq V] in
theorem cls_congr {x y : V} (h : κ x = κ y) : cls κ x = cls κ y := by simp [cls, h]

omit [DecidableEq V] in
theorem disjoint_cls {x y : V} (h : κ x ≠ κ y) : Disjoint (cls κ x) (cls κ y) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ h ((mem_cls.mp h₁).trans (mem_cls.mp h₂).symm)

/-- A large cluster meets a set in large points. -/
theorem cls_inter_subset_big {A : ℕ} {x : V} (h : A ≤ (cls κ x).card) (I : Finset V) :
    cls κ x ∩ I ⊆ big κ A I := fun y hy ↦ by
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hy
  exact mem_filter.mpr ⟨h₂, by rwa [← cls_congr (mem_cls.mp h₁)]⟩

/-- The connected pairs in `I × I'` lie in small clusters or in pairs of large points. -/
theorem sum_card_inter_le (A : ℕ) (I I' : Finset V) :
    ∑ u ∈ I, (cls κ u ∩ I').card ≤ A * I.card + (big κ A I).card * (big κ A I').card := by
  rw [← sum_filter_add_sum_filter_not I (fun u ↦ A ≤ (cls κ u).card), add_comm]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ A fun u hu ↦ ?_).trans ?_
    · exact (card_le_card inter_subset_left).trans (not_le.mp (mem_filter.mp hu).2).le
    · rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  · exact (sum_le_card_nsmul _ _ (big κ A I').card fun u hu ↦
      card_le_card (cls_inter_subset_big (mem_filter.mp hu).2 I')).trans_eq (smul_eq_mul _ _)

/-- A cluster that fills more than half of the density available to large clusters is unique. -/
theorem eq_of_dense {A : ℕ} {I : Finset V} {s : ℝ} {x y : V} (hA : A ≤ s)
    (hx : s ≤ (cls κ x ∩ I).card) (hy : s ≤ (cls κ y ∩ I).card)
    (hI : ((big κ A I).card : ℝ) < 2 * s) : κ x = κ y := by
  by_contra h
  have big_of {z : V} (hz : s ≤ (cls κ z ∩ I).card) : A ≤ (cls κ z).card :=
    Nat.cast_le (α := ℝ).mp (hA.trans (hz.trans (Nat.cast_le.mpr (card_le_card inter_subset_left))))
  have h₁ : (cls κ x ∩ I).card + (cls κ y ∩ I).card ≤ (big κ A I).card := by
    rw [← card_union_of_disjoint
      ((disjoint_cls h).mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset (cls_inter_subset_big (big_of hx) I)
      (cls_inter_subset_big (big_of hy) I))
  have h₂ : ((cls κ x ∩ I).card : ℝ) + (cls κ y ∩ I).card ≤ (big κ A I).card := by
    exact_mod_cast h₁
  linarith

/-- If nearly the fraction `θ²` of the pairs in `I × I'` is connected and large clusters have
density little more than `θ` in both sets, then one cluster has density nearly `θ` in both. -/
theorem exists_common {A : ℕ} {I I' : Finset V} {θ η L : ℝ} (hθ : θ ≤ 1) (hη : 0 < η)
    (hηθ : 3 * η < θ) (hL : 0 < L) (hI : I.card ≤ L) (hA : A ≤ θ * η / 3 * L)
    (hb : (big κ A I).card ≤ (θ + θ * η / 3) * L) (hb' : (big κ A I').card ≤ (θ + θ * η / 3) * L)
    (hS : (θ ^ 2 - θ * η / 3) * L ^ 2 ≤ ∑ u ∈ I, ((cls κ u ∩ I').card : ℝ)) :
    ∃ x, (θ - 3 * η) * L ≤ (cls κ x ∩ I).card ∧ (θ - 3 * η) * L ≤ (cls κ x ∩ I').card := by
  have hθ₀ : 0 < θ := by linarith
  set ζ := θ * η / 3 with hζ
  have hζ₀ : 0 < ζ := by positivity
  have hsplit : ∑ u ∈ I, ((cls κ u ∩ I').card : ℝ) ≤
      ζ * L * L + ∑ u ∈ big κ A I, ((cls κ u ∩ I').card : ℝ) := by
    rw [← sum_filter_add_sum_filter_not I (fun u ↦ A ≤ (cls κ u).card), add_comm]
    refine add_le_add ?_ le_rfl
    refine (sum_le_card_nsmul _ _ (A : ℝ) fun u hu ↦ ?_).trans ?_
    · exact Nat.cast_le.mpr
        ((card_le_card inter_subset_left).trans (not_le.mp (mem_filter.mp hu).2).le)
    · rw [nsmul_eq_mul, mul_comm]
      refine mul_le_mul hA ((Nat.cast_le.mpr (card_filter_le _ _)).trans hI) (Nat.cast_nonneg _)
        (by positivity)
  have hne : (big κ A I).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsplit
    have h₁ : (θ ^ 2 - 2 * ζ) * L ^ 2 ≤ 0 := by nlinarith
    have h₂ : 0 < θ ^ 2 - 2 * ζ := by rw [hζ]; nlinarith
    have : 0 < (θ ^ 2 - 2 * ζ) * L ^ 2 := by positivity
    linarith
  obtain ⟨x, hx, hmax⟩ := exists_max_image (big κ A I) (fun u ↦ (cls κ u ∩ I').card) hne
  have hxA : A ≤ (cls κ x).card := (mem_filter.mp hx).2
  set β : ℝ := ((cls κ x ∩ I').card : ℝ)
  set α : ℝ := ((cls κ x ∩ I).card : ℝ)
  have hβ₀ : 0 ≤ β := Nat.cast_nonneg _
  have key {y : ℝ} (hy : (θ ^ 2 - 2 * ζ) * L ^ 2 ≤ (θ + ζ) * L * y) : (θ - η) * L ≤ y := by
    have h₁ : (θ - η) * (θ + ζ) ≤ θ ^ 2 - 2 * ζ := by
      have : η * θ = 3 * ζ := by rw [hζ]; ring
      nlinarith [mul_pos hη hζ₀]
    have h₂ : (θ - η) * L * ((θ + ζ) * L) ≤ y * ((θ + ζ) * L) := by
      have := mul_le_mul_of_nonneg_right h₁ (sq_nonneg L)
      nlinarith
    exact le_of_mul_le_mul_right h₂ (by positivity)
  have hβ : (θ - η) * L ≤ β := by
    refine key ?_
    have h₁ : ∑ u ∈ big κ A I, ((cls κ u ∩ I').card : ℝ) ≤ (θ + ζ) * L * β := by
      refine (sum_le_card_nsmul _ _ β fun u hu ↦ Nat.cast_le.mpr (hmax u hu)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hb hβ₀
    nlinarith
  have hβb : β ≤ (big κ A I').card := Nat.cast_le.mpr (card_le_card (cls_inter_subset_big hxA I'))
  have hother (u) (hu : u ∈ big κ A I) (hux : κ x ≠ κ u) :
      ((cls κ u ∩ I').card : ℝ) ≤ (ζ + η) * L := by
    have h₁ : (cls κ x ∩ I').card + (cls κ u ∩ I').card ≤ (big κ A I').card := by
      rw [← card_union_of_disjoint ((disjoint_cls hux).mono inter_subset_left inter_subset_left)]
      exact card_le_card (union_subset (cls_inter_subset_big hxA I')
        (cls_inter_subset_big (mem_filter.mp hu).2 I'))
    have h₂ : β + ((cls κ u ∩ I').card : ℝ) ≤ (big κ A I').card := by
      have := Nat.cast_le (α := ℝ).mpr h₁
      rwa [Nat.cast_add] at this
    linarith
  have hα : (θ - η) * L ≤ α + (ζ + η) * L := by
    refine key ?_
    have h₁ : ∑ u ∈ big κ A I, ((cls κ u ∩ I').card : ℝ) ≤
        (θ + ζ) * L * α + (θ + ζ) * L * ((ζ + η) * L) := by
      rw [← sum_filter_add_sum_filter_not (big κ A I) (fun u ↦ κ x = κ u)]
      refine add_le_add ?_ ?_
      · refine (sum_le_card_nsmul _ _ β fun u hu ↦ ?_).trans ?_
        · rw [← cls_congr (mem_filter.mp hu).2]
        · rw [nsmul_eq_mul, mul_comm]
          refine mul_le_mul (hβb.trans hb') (Nat.cast_le.mpr (card_le_card fun u hu ↦ ?_))
            (Nat.cast_nonneg _) (by positivity)
          obtain ⟨h₁, h₂⟩ := mem_filter.mp hu
          exact mem_inter.mpr ⟨mem_cls.mpr h₂, (mem_filter.mp h₁).1⟩
      · refine (sum_le_card_nsmul _ _ ((ζ + η) * L) fun u hu ↦
          hother u (mem_filter.mp hu).1 (mem_filter.mp hu).2).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (card_filter_le _ _)).trans hb) (by positivity)
    nlinarith
  refine ⟨x, ?_, ?_⟩
  · have : ζ * L ≤ η * L := by
      refine mul_le_mul_of_nonneg_right ?_ hL.le
      rw [hζ]
      nlinarith
    change _ ≤ α
    linarith
  · change _ ≤ β
    nlinarith

/-- The internal clusters are the fibers of the labelling by components. -/
theorem internalCluster_eq_cls (n : ℕ) (ω : Config 1) (x : Fin n) :
    internalCluster n ω x = cls ((interval n).block (openBonds (see 0 n ω))) x := rfl

end StatMech.Excess.Interface
