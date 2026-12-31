module

public import StatMech.SpinGlass.PowerLaw.MetricData

/-!
# Counting exceptional child pairs

This is the counting step in Pei, *Power-law spin-glass order on positive-density sets
without moment assumptions*, Theorem 1. Each light draw costs its threshold once per
child. For close pairs, disjointness lets us charge the actual sites to one ball.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.SpinGlass.PowerLaw.Metric

variable {V : Type*}

private theorem mass_nonneg (A : Finset V) : 0 ≤ mass A := Nat.cast_nonneg _

private theorem mass_pos {A : Finset V} (hA : A.Nonempty) : 0 < mass A :=
  Nat.cast_pos.mpr (card_pos.mpr hA)

private theorem overlap_bound {A : Finset V} (hA : A.Nonempty) (s : Pair V) :
    |overlap A s| ≤ 1 := by
  have hs (b : Bool) : |Tilt.sign b| = 1 := by cases b <;> simp [Tilt.sign]
  rw [overlap, abs_div, abs_of_pos (mass_pos hA), div_le_iff₀ (mass_pos hA), one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul, hs, mass]

private theorem sum_mass [DecidableEq V] {D : Blocks V}
    (hd : Set.PairwiseDisjoint (↑D : Set (Finset V)) id) :
    ∑ B ∈ D, mass B = mass (D.biUnion id) := by
  simp only [mass, card_biUnion hd, id_eq, Nat.cast_sum]

private theorem sum_mass_inter [DecidableEq V] {D : Blocks V}
    (hd : Set.PairwiseDisjoint (↑D : Set (Finset V)) id) (S : Finset V) :
    ∑ B ∈ D, mass (B ∩ S) ≤ mass S := by
  have count (B : Finset V) :
      mass (B ∩ S) = ∑ i ∈ id B, if i ∈ S then (1 : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter]
    simp [mass]
  simp_rw [count]
  rw [← sum_biUnion hd, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one,
    mass, Nat.cast_le]
  exact card_le_card inter_subset_right

variable [Fintype V] [DecidableEq V] {P C : Blocks V}

private theorem neg_bound (μ : Law V) {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) :
    neg μ A B ≤ 1 := by
  unfold neg
  refine le_trans (μ.expect_mono ?_) (μ.expect_const (1 : ℝ)).le
  intro s
  refine max_le zero_le_one ((neg_le_abs _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (overlap_bound hA s)).trans (overlap_bound hB s)

variable [MetricSpace V]

-- Once the first child is heavy, charge the second light draw and all close sites.
private theorem count_second (μ : Law V) {D : Blocks V} {a r w U e : ℝ}
    (hd : Set.PairwiseDisjoint (↑D : Set (Finset V)) id)
    (hn : ∀ B ∈ D, B.Nonempty) (hw : ∀ B ∈ D, Narrow B w)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hv : ∀ i : V, mass (ball i (r + 2*w)) ≤ U)
    (A : Finset V) (hA : A ∈ D)
    (hf : ∀ B ∈ D, a ≤ mass B → Far A B r → neg μ A B ≤ e) :
    ∑ B ∈ D, mass B * neg μ A B ≤ (∑ B ∈ D, mass B) * e + D.card * a + U := by
  obtain ⟨i, hi⟩ := hn A hA
  let S := ball i (r + 2*w)
  have bound (B : Finset V) (hB : B ∈ D) :
      mass B * neg μ A B ≤ mass B * e + a + mass (B ∩ S) := by
    have hb := mass_nonneg B
    have h1 := mul_le_of_le_one_right hb (neg_bound μ (hn A hA) (hn B hB))
    rcases le_total (mass B) a with hlight | hheavy
    · exact h1.trans <| le_add_of_le_of_nonneg
        (le_add_of_nonneg_of_le (mul_nonneg hb he) hlight) (mass_nonneg _)
    by_cases hsub : B ⊆ S
    · rw [inter_eq_left.mpr hsub]
      exact h1.trans (le_add_of_nonneg_left (add_nonneg (mul_nonneg hb he) ha))
    have hfar : Far A B r := by
      intro x hx y hy
      by_contra! hxy
      apply hsub
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      linarith only [dist_triangle i x j, dist_triangle x y j, hw A hA i hi x hx,
        hw B hB y hy j hj, hxy]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hf B hB hheavy hfar) hb) ha)
      (mass_nonneg _)
  refine (sum_le_sum bound).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
  exact add_le_add_right ((sum_mass_inter hd S).trans (hv i)) _

/-- Sum the heavy, separated estimate over a refinement. Each of the two light draws
costs at most `C.card * a`, and close draws cost at most `U` per parent. -/
theorem count_load (μ : Law V) (h : Refines C P) {a r w U e : ℝ}
    (ha : 0 ≤ a) (hU : 0 ≤ U) (he : 0 ≤ e)
    (hw : ∀ A ∈ C, Narrow A w)
    (hv : ∀ i : V, mass (ball i (r + 2*w)) ≤ U)
    (hf : ∀ I ∈ P, ∀ A ∈ below C I, ∀ B ∈ below C I,
      a ≤ mass A → a ≤ mass B → Far A B r → neg μ A B ≤ e) :
    load μ C P ≤ pop V * e + 2 * C.card * a + P.card * U := by
  have parent (I : Finset V) (hI : I ∈ P) :
      (∑ A ∈ below C I, ∑ B ∈ below C I, mass A * mass B * neg μ A B) / mass I ≤
        mass I * e + 2 * (below C I).card * a + U := by
    let D := below C I
    have sub : D ⊆ C := filter_subset _ _
    have hd : Set.PairwiseDisjoint (↑D : Set (Finset V)) id :=
      fun _ hA _ hB hne ↦ h.fine.separate (sub hA) (sub hB) hne
    have hn : ∀ A ∈ D, A.Nonempty := fun A hA ↦ h.fine.inhabited A (sub hA)
    have hm : ∑ A ∈ D, mass A = mass I := by rw [sum_mass hd, h.covers I hI]
    have row (A : Finset V) (hA : A ∈ D) :
        ∑ B ∈ D, mass A * mass B * neg μ A B ≤
          mass A * (mass I * e + D.card * a + U) + a * mass I := by
      rcases le_total (mass A) a with hlight | hheavy
      · refine le_add_of_nonneg_of_le (mul_nonneg (mass_nonneg A)
          (add_nonneg (add_nonneg (mul_nonneg (mass_nonneg I) he)
            (mul_nonneg (Nat.cast_nonneg _) ha)) hU)) ?_
        rw [← hm, mul_sum]
        refine sum_le_sum fun B hB ↦ ?_
        exact (mul_le_of_le_one_right (mul_nonneg (mass_nonneg A) (mass_nonneg B))
          (neg_bound μ (hn A hA) (hn B hB))).trans
          (mul_le_mul_of_nonneg_right hlight (mass_nonneg B))
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg ha (mass_nonneg I))
      simp_rw [mul_assoc (mass A)]
      rw [← mul_sum, ← hm]
      exact mul_le_mul_of_nonneg_left
        (count_second μ hd hn (fun B hB ↦ hw B (sub hB)) ha he hv A hA
          (fun B hB ↦ hf I hI A hA B hB hheavy)) (mass_nonneg A)
    rw [div_le_iff₀ (mass_pos (h.coarse.inhabited I hI))]
    refine (sum_le_sum row).trans_eq ?_
    rw [sum_add_distrib, ← sum_mul, hm, sum_const, nsmul_eq_mul]
    ring
  have total : ∑ I ∈ P, mass I = pop V := by
    rw [sum_mass h.coarse.separate, h.coarse.full, mass, card_univ, pop]
  have children : ∑ I ∈ P, ((below C I).card : ℝ) = C.card := by
    have hc := card_biUnion h.separate
    rw [h.exhaust] at hc
    exact_mod_cast hc.symm
  unfold load
  refine (sum_le_sum parent).trans_eq ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, total, ← sum_mul, ← mul_sum, children,
    sum_const, nsmul_eq_mul]

end StatMech.SpinGlass.PowerLaw.Metric
