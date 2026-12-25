module

public import StatMech.FK.Separation.Upper

/-!
# The effect of the field `B` on the two sums over `D`

Without a root, a configuration in `D` has two distinct large clusters that show this. If the one
with the smaller field is inactive, at most half of the field on the large clusters is lost. A
lower bound for both sums follows by Jensen's inequality.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Separation
open Network

variable {V E : Type*} {v : E → ℝ}

/-- Jensen's inequality for the logarithm. -/
theorem jensen_total (hv : ∀ e, 0 ≤ v e) {C R : Finset E} {m l F : Finset E → ℝ}
    (hm : ∀ X, 0 ≤ m X) (h : ∀ X, C ⊆ X → m X * Real.exp (l X) ≤ F X)
    (hM : 0 < total v C R m) :
    total v C R (fun X ↦ m X * l X) ≤
      total v C R m * (Real.log (total v C R F) - Real.log (total v C R m)) := by
  have hS : 0 < total v C R F := by
    refine lt_of_lt_of_le ?_ (total_mono hv h)
    obtain ⟨A, hA, hne⟩ := exists_ne_zero_of_sum_ne_zero hM.ne'
    have hw := bondMass_nonneg hv A
    refine sum_pos' (fun B _ ↦ mul_nonneg (bondMass_nonneg hv B)
      (mul_nonneg (hm _) (Real.exp_nonneg _))) ⟨A, hA, ?_⟩
    rw [← mul_assoc]
    exact mul_pos ((mul_nonneg hw (hm _)).lt_of_ne' hne) (Real.exp_pos _)
  set M := total v C R m
  set S := total v C R F
  set c := Real.log S - Real.log M with hc
  have hec : Real.exp (-c) * S = M := by
    rw [hc, neg_sub, Real.exp_sub, Real.exp_log hS, Real.exp_log hM, div_mul_cancel₀ _ hS.ne']
  have key : total v C R (fun X ↦ m X * l X) ≤
      total v C R (fun X ↦ Real.exp (-c) * F X + (c - 1) * m X) := by
    refine total_mono hv fun X hX ↦ ?_
    have h₁ := Real.add_one_le_exp (l X - c)
    have h₂ : m X * (l X - c + 1) ≤ Real.exp (-c) * F X := by
      calc _ ≤ m X * Real.exp (l X - c) := mul_le_mul_of_nonneg_left h₁ (hm X)
        _ = Real.exp (-c) * (m X * Real.exp (l X)) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h X hX) (Real.exp_nonneg _)
    linarith
  rw [total_add, total_const_mul, total_const_mul] at key
  change _ ≤ Real.exp (-c) * S + (c - 1) * M at key
  rw [hec] at key
  linarith

variable {d : Data V}

/-- The field on the large clusters. -/
def Data.bigSum (d : Data V) (C : Finset (Finset V)) : ℝ :=
  ∑ K ∈ C, if d.large K then d.bSum K else 0

/-- The generating functions of the small clusters. -/
def Data.smallLog (d : Data V) (r : ℝ) (C : Finset (Finset V)) : ℝ :=
  ∑ K ∈ C, if d.large K then 0 else colorLog d.q (r * d.bSum K)

/-- The part of the exponent that is left after the choice of the inactive cluster. -/
def Data.lowerLog (d : Data V) (r : ℝ) (C : Finset (Finset V)) : ℝ :=
  ∑ K ∈ C, if d.large K then r * d.bSum K / (10 * d.q) else colorLog d.q (r * d.bSum K)

theorem lowerLog_eq (r : ℝ) (C : Finset (Finset V)) :
    d.lowerLog r C = r / (10 * d.q) * d.bigSum C + d.smallLog r C := by
  rw [Data.lowerLog, Data.bigSum, Data.smallLog, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun K _ ↦ ?_
  split_ifs <;> ring

section Pointwise
variable (h : d.Valid) (hroot : d.root = none)
include h hroot

omit h in
theorem not_rooted_none (K : Finset V) : ¬ d.rooted K := fun ⟨s, hs, _⟩ ↦ by
  simp [hroot] at hs

/-- The centered factor of a cluster with a free color. -/
theorem freeFactor_mul (r : ℝ) (K : Finset V) :
    d.freeFactor r K * Real.exp (-(r * d.bSum K / d.q)) =
      d.q * Real.exp (colorLog d.q (r * d.bSum K)) := by
  rw [exp_colorLog h.one_le, Data.freeFactor, ite_eq_right (not_rooted_none hroot K)]

variable [Fintype V] {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c)
include hc

/-- All large clusters are inactive. -/
theorem le_minusT : d.sepWeight C * Real.exp (d.t / d.q * d.bigSum C + d.smallLog d.t C) ≤
    d.minusT C * Real.exp (d.t * (∑ x, d.B x) / d.q) := by
  have hq := h.q_pos
  unfold Data.sepWeight Data.minusT
  split_ifs
  swap
  · simp
  rw [← sum_bSum (d := d) hc, Data.bigSum, Data.smallLog, mul_sum, ← sum_add_distrib,
    Real.exp_sum, mul_sum, sum_div, Real.exp_sum, ← prod_const, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_le_prod₀ (fun K _ ↦ by positivity) fun K _ ↦ ?_
  unfold Data.smallFactor
  split_ifs with hl
  · exact absurd ‹_› (not_rooted_none hroot K)
  · refine (congrArg (fun x ↦ d.q * Real.exp x) ?_).le
    ring
  · have e := freeFactor_mul h hroot (-d.t) K
    rw [show -(-d.t * d.bSum K / d.q) = d.t * d.bSum K / d.q by ring] at e
    rw [e, mul_zero, zero_add, neg_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (colorLog_le_neg h.one_le
      (by linarith [h.t_le, h.t_pos]) (mul_nonneg h.t_pos.le (h.bSum_nonneg K)))) hq.le

/-- One large cluster is inactive, and it carries at most half of the field. -/
theorem le_plusT :
    d.sepWeight C * Real.exp (-(d.t / (2 * d.q)) * d.bigSum C + d.smallLog d.t C) ≤
      d.plusT C * Real.exp (-(d.t * (∑ x, d.B x) / d.q)) := by
  have hq := h.q_pos
  have ht := h.t_pos
  by_cases hs : d.sep C
  swap
  · rw [Data.sepWeight, ite_eq_right hs, zero_mul]
    exact mul_nonneg (h.plusT_nonneg C) (Real.exp_nonneg _)
  -- A witness with at most half of the field.
  obtain ⟨X, hX, hw, hXB⟩ : ∃ X ∈ C, d.witness C X ∧ 2 * d.bSum X ≤ d.bigSum C := by
    obtain ⟨K, hK, hKl, L, hL, hne, hLl, hPM⟩ := hs
    have hsum : d.bSum K + d.bSum L ≤ d.bigSum C := by
      rw [← sum_pair hne.symm]
      calc ∑ M ∈ {K, L}, d.bSum M = ∑ M ∈ {K, L}, if d.large M then d.bSum M else 0 := by
            refine sum_congr rfl fun M hM ↦ ?_
            rcases mem_insert.mp hM with rfl | hM
            · rw [ite_eq_left hKl]
            · rw [mem_singleton.mp hM, ite_eq_left hLl]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
            (insert_subset hK (singleton_subset_iff.mpr hL)) fun M _ _ ↦ by
              split_ifs
              · exact h.bSum_nonneg M
              · exact le_rfl
    rcases le_total (d.bSum K) (d.bSum L) with hle | hle
    · exact ⟨K, hK, ⟨hKl, L, hL, hne, hLl, hPM⟩, by linarith⟩
    · exact ⟨L, hL, ⟨hLl, K, hK, hne.symm, hKl, hPM.symm.imp And.symm And.symm⟩, by linarith⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Data.le_plusT hX hw) (Real.exp_nonneg _))
  rw [Data.plusValue, ite_eq_right (not_rooted_none hroot X), Data.sepWeight, ite_eq_left hs,
    ← sum_bSum (d := d) hc]
  have e₁ : Real.exp (-(d.t * (∑ K ∈ C, d.bSum K) / d.q)) =
      Real.exp (-(d.t * d.bSum X / d.q)) *
        ∏ K ∈ C.erase X, Real.exp (-(d.t * d.bSum K / d.q)) := by
    rw [← add_sum_erase C _ hX, ← Real.exp_sum, ← Real.exp_add, sum_neg_distrib, ← sum_div,
      ← mul_sum]
    ring_nf
  have e₂ : d.smallLog d.t C ≤ ∑ K ∈ C.erase X, colorLog d.q (d.t * d.bSum K) := by
    rw [Data.smallLog, ← add_sum_erase C _ hX, ite_eq_left hw.1, zero_add]
    refine sum_le_sum fun K _ ↦ ?_
    split_ifs
    · exact colorLog_nonneg h.one_le (mul_nonneg ht.le (h.bSum_nonneg K))
    · exact le_rfl
  have e₃ : -(d.t / (2 * d.q)) * d.bigSum C ≤ -(d.t * d.bSum X / d.q) := by
    have := mul_le_mul_of_nonneg_left hXB (by positivity : 0 ≤ d.t / (2 * d.q))
    have e : d.t / (2 * d.q) * (2 * d.bSum X) = d.t * d.bSum X / d.q := by
      field_simp
    linarith
  calc _ ≤ d.q ^ #C * Real.exp (-(d.t * d.bSum X / d.q) +
        ∑ K ∈ C.erase X, colorLog d.q (d.t * d.bSum K)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add e₃ e₂)) (by positivity)
    _ = d.q * Real.exp (-(d.t * d.bSum X / d.q)) *
        ∏ K ∈ C.erase X, d.q * Real.exp (colorLog d.q (d.t * d.bSum K)) := by
      rw [prod_mul_distrib, prod_const, Real.exp_add, Real.exp_sum, ← card_erase_add_one hX,
        pow_succ]
      ring
    _ = d.q * Real.exp (-(d.t * d.bSum X / d.q)) *
        ((∏ K ∈ C.erase X, d.freeFactor d.t K) *
          ∏ K ∈ C.erase X, Real.exp (-(d.t * d.bSum K / d.q))) := by
      rw [← prod_mul_distrib]
      congr 1
      exact prod_congr rfl fun K _ ↦ (freeFactor_mul h hroot d.t K).symm
    _ = _ := by
      rw [e₁]
      ring

end Pointwise

variable [Fintype V] {G : Network V E}

/-- The lower bound for the effect of `B` on the sums `plusT` and `minusT`. -/
theorem lower_bound (h : d.Valid) (hroot : d.root = none) (hv : ∀ e, 0 ≤ v e)
    {C R : Finset E} (hD : 0 < cellSum v G C R d.sepWeight) :
    cellSum v G C R (fun C ↦ d.sepWeight C * d.lowerLog d.t C) ≤
      cellSum v G C R d.sepWeight * (3 / 5 * (Real.log (cellSum v G C R d.plusT) -
          Real.log (cellSum v G C R d.sepWeight) - d.t * (∑ x, d.B x) / d.q) +
        2 / 5 * (Real.log (cellSum v G C R d.minusT) -
          Real.log (cellSum v G C R d.sepWeight) + d.t * (∑ x, d.B x) / d.q)) ∧
      0 < cellSum v G C R d.plusT ∧ 0 < cellSum v G C R d.minusT := by
  have hq := h.q_pos
  set S := d.t * (∑ x, d.B x) / d.q
  have hw := fun X ↦ sepWeight_nonneg (d := d) hq.le (G.clusters X)
  have j₁ := jensen_total (v := v) hv (C := C) (R := R) hw
    (l := fun X ↦ -(d.t / (2 * d.q)) * d.bigSum (G.clusters X) + d.smallLog d.t (G.clusters X))
    (F := fun X ↦ d.plusT (G.clusters X) * Real.exp (-S))
    (fun X _ ↦ le_plusT h hroot (G.isCells X)) hD
  have j₂ := jensen_total (v := v) hv (C := C) (R := R) hw
    (l := fun X ↦ d.t / d.q * d.bigSum (G.clusters X) + d.smallLog d.t (G.clusters X))
    (F := fun X ↦ d.minusT (G.clusters X) * Real.exp S)
    (fun X _ ↦ le_minusT h hroot (G.isCells X)) hD
  have c₁ : ∀ (F : Finset (Finset V) → ℝ) (a : ℝ),
      total v C R (fun X ↦ F (G.clusters X) * a) = cellSum v G C R F * a := fun F a ↦ by
    simp only [mul_comm _ a]
    exact total_const_mul a
  -- Both sums are positive, since they are at least a multiple of the weight of `D`.
  have pos : ∀ F : Finset (Finset V) → ℝ, (∀ C, 0 ≤ F C) → (∀ C, d.sep C → 0 < F C) →
      0 < cellSum v G C R F := by
    intro F hF hF'
    obtain ⟨A, hA, hne⟩ := exists_ne_zero_of_sum_ne_zero hD.ne'
    refine sum_pos' (fun B _ ↦ mul_nonneg (bondMass_nonneg hv B) (hF _)) ⟨A, hA, ?_⟩
    have hs : d.sep (G.clusters (C ∪ A)) := by
      by_contra hs
      refine hne ?_
      change bondMass v A * d.sepWeight (G.clusters (C ∪ A)) = 0
      rw [Data.sepWeight, ite_eq_right hs, mul_zero]
    exact mul_pos ((bondMass_nonneg hv A).lt_of_ne' (left_ne_zero_of_mul hne)) (hF' _ hs)
  have p₁ : 0 < cellSum v G C R d.plusT := by
    refine pos _ h.plusT_nonneg fun C hs ↦ ?_
    obtain ⟨K, hK, hw⟩ := hs
    refine lt_of_lt_of_le ?_ (Data.le_plusT hK hw)
    rw [Data.plusValue, ite_eq_right (not_rooted_none hroot K)]
    exact mul_pos hq (prod_pos fun L _ ↦ h.freeFactor_pos _ L)
  have p₂ : 0 < cellSum v G C R d.minusT := by
    refine pos _ h.minusT_nonneg fun C hs ↦ ?_
    rw [Data.minusT, ite_eq_left hs]
    refine prod_pos fun K _ ↦ ?_
    unfold Data.smallFactor
    rw [ite_eq_right (not_rooted_none hroot K)]
    split_ifs
    · exact hq
    · exact h.freeFactor_pos _ K
  refine ⟨?_, p₁, p₂⟩
  rw [c₁, Real.log_mul p₁.ne' (Real.exp_pos _).ne', Real.log_exp] at j₁
  rw [c₁, Real.log_mul p₂.ne' (Real.exp_pos _).ne', Real.log_exp] at j₂
  have e : cellSum v G C R (fun C ↦ d.sepWeight C * d.lowerLog d.t C) =
      3 / 5 * total v C R (fun X ↦ d.sepWeight (G.clusters X) *
        (-(d.t / (2 * d.q)) * d.bigSum (G.clusters X) + d.smallLog d.t (G.clusters X))) +
      2 / 5 * total v C R (fun X ↦ d.sepWeight (G.clusters X) *
        (d.t / d.q * d.bigSum (G.clusters X) + d.smallLog d.t (G.clusters X))) := by
    rw [← total_const_mul, ← total_const_mul, ← total_add]
    refine total_congr fun X _ ↦ ?_
    change d.sepWeight (G.clusters X) * d.lowerLog d.t (G.clusters X) = _
    rw [lowerLog_eq]
    field_simp
    ring
  rw [e]
  change _ ≤ cellSum v G C R d.sepWeight * (_ - Real.log (cellSum v G C R d.sepWeight)) at j₁ j₂
  linarith

end StatMech.Separation
