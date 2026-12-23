module

public import StatMech.Percolation.CriticalDensity.Threshold

/-!
# Percolation from one large cluster in a block

If the rates are at least `b / d ^ 2` for large `d`, with `b` large, then one block that contains an
internal cluster of positive density with probability close to `1` gives an infinite cluster.
Compared with `theta_pos_of_dense_block`, the cluster need not fill the block evenly, but `b` has to
be large.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
open Peapods.LongRange (Config InfiniteAt)
namespace StatMech.Excess

open ThresholdBlocks ThresholdLayers ThresholdRenorm Threshold

namespace LayerCriterion

variable {K : ℕ → ℝ≥0} {L n₀ : ℕ} {b t : ℝ} {i j : ℤ} {C C' : Finset (Fin L)}

/-- With one cell, a block is filled at density `t` by a set with at least `t L` points. -/
theorem filled_one_iff : Filled 1 t C ↔ t * L ≤ C.card := by
  have hcell : cell L 1 0 = univ := by
    ext x
    have := x.isLt
    simp [cell]
  constructor
  · exact fun h ↦ h.le_card one_pos
  · intro h u hu
    obtain rfl : u = 0 := by omega
    rwa [hcell, inter_univ, card_univ, Fintype.card_fin]

/-- With one cell, a block is dense if some internal cluster has at least `t L` points. -/
theorem denseEvent_one (L : ℕ) (t : ℝ) :
    denseEvent L 1 t = {ω | ∃ x : Fin L, t * L ≤ (internalCluster L ω x).card} := by
  ext ω
  exact exists_congr fun x ↦ filled_one_iff

/-- The total rate between large sets in neighboring blocks is of order `b t ^ 2`. The last `n₀`
points of the left set are left out. -/
theorem le_between_of_next (hbt : 0 < b * t ^ 2) (ht : 0 ≤ t)
    (hK : ∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) (hL : 0 < L) (hn : 2 * n₀ ≤ t * L)
    (hC : t * L ≤ C.card) (hC' : t * L ≤ C'.card) (hij : j = i + 1) :
    b * t ^ 2 / 16 ≤ between K L i j C C' := by
  set C₁ := C.filter fun x : Fin L ↦ (x : ℕ) + n₀ < L with hC₁
  have hdrop : ((C.filter fun x : Fin L ↦ ¬ (x : ℕ) + n₀ < L).card : ℝ) ≤ n₀ := by
    refine Nat.cast_le.mpr ?_
    rw [← card_map Fin.valEmbedding]
    refine (card_le_card (t := Ico (L - n₀) L) fun k hk ↦ ?_).trans ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hk
      have h1 := (mem_filter.mp hx).2
      have h2 := x.isLt
      simp only [Fin.valEmbedding_apply, Finset.mem_Ico]
      omega
    · rw [Nat.card_Ico]
      omega
  have hsplit : (C₁.card : ℝ) + (C.filter fun x : Fin L ↦ ¬ (x : ℕ) + n₀ < L).card = C.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := C) fun x : Fin L ↦ (x : ℕ) + n₀ < L
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h1 : t / 2 * L ≤ C₁.card := by linarith
  have h2 : t / 2 * L ≤ C'.card := by nlinarith
  have h3 := le_between (i := i) (j := j) (K := K) (C := C₁) (C' := C') (a := b * t ^ 2 / 4)
    (b := b) (t := t / 2) (n₀ := n₀) (by positivity) (by positivity) (le_of_eq (by ring)) hK hL
    (c := 2) two_pos h1 h2 fun x hx y _ ↦ by
      have hx' := (mem_filter.mp hx).2
      have hy := y.isLt
      have key : ((i * L + (x : ℕ)) - (j * L + (y : ℕ)) : ℤ) = (x : ℕ) - (L + (y : ℕ)) := by
        rw [hij]
        ring
      rw [key]
      have h5 : n₀ ≤ ((x : ℕ) - (L + (y : ℕ)) : ℤ).natAbs ∧
          ((x : ℕ) - (L + (y : ℕ)) : ℤ).natAbs ≤ 2 * L := by omega
      exact ⟨h5.1, by exact_mod_cast h5.2⟩
  calc b * t ^ 2 / 16 = b * t ^ 2 / 4 / 2 ^ 2 := by ring
    _ ≤ between K L i j C₁ C' := h3
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
        sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

theorem le_between_of_neighbors (hbt : 0 < b * t ^ 2) (ht : 0 ≤ t)
    (hK : ∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) (hL : 0 < L) (hn : 2 * n₀ ≤ t * L)
    (hC : t * L ≤ C.card) (hC' : t * L ≤ C'.card) (hij : |i - j| = 1) :
    b * t ^ 2 / 16 ≤ between K L i j C C' := by
  rcases (_root_.abs_eq zero_le_one).mp hij with h | h
  · rw [between_symm]
    exact le_between_of_next hbt ht hK hL hn hC' hC (by omega)
  · exact le_between_of_next hbt ht hK hL hn hC hC' (by omega)

end LayerCriterion

open LayerCriterion

/-- **One large cluster in a block.** There are `pstar < 1` and `D` with the following property. Let
`K d ≥ b / d ^ 2` for `d ≥ n₀`, with `b t ^ 2 ≥ 2` and `b t ^ 2 ≥ 16 D` for some `t ∈ [0, 1]`, and
let `2 n₀ ≤ t L`. If with probability at least `pstar` some internal cluster of `{0, …, L - 1}` has
at least `t L` points, then the infinite cluster has positive density. -/
theorem theta_pos_of_large_cluster : ∃ pstar D : ℝ, pstar < 1 ∧
    ∀ (K : ℕ → ℝ≥0) (L n₀ : ℕ) (b t : ℝ), 0 < L → 0 ≤ t → t ≤ 1 → 2 * n₀ ≤ t * L →
      2 ≤ b * t ^ 2 → 16 * D ≤ b * t ^ 2 → (∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) →
      pstar ≤ (lineLaw K).real {ω | ∃ x : Fin L, t * L ≤ (internalCluster L ω x).card} →
      0 < theta K := by
  obtain ⟨pstar, D, h1, h⟩ :=
    SiteBond.exists_infinite_cluster_of_environment one_lt_two (ε := 1 / 2) (by norm_num)
  refine ⟨pstar, D, h1, fun K L n₀ b t hL ht ht1 hn hab hD hK hp ↦ ?_⟩
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hnL : n₀ ≤ L := by
    have : (n₀ : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  have hgood (i : ℤ) : pstar ≤ (lineLaw K).real (good L 1 t i) := by
    rw [lineLaw_good K i]
    refine hp.trans_eq ?_
    rw [← denseEvent_one]
    rfl
  have key := h (Config 1) (lineLaw K) (good L 1 t) (joinProb K L 1 t) measurableSet_good
    (iIndepSet_good K) hgood
    (fun w i j hi hj hij ↦ by
      refine le_trans ?_ (le_joinProb K w fun h ↦ by simp [h] at hij)
      have h2 := LayerCriterion.le_between_of_neighbors (zero_lt_two.trans_le hab) ht hK hL hn
        (filled_one_iff.mp (filled_chosen hi)) (filled_one_iff.mp (filled_chosen hj)) hij
      have h3 : D ≤ b * t ^ 2 / 16 := by linarith
      have h4 := h3.trans h2
      gcongr)
    (fun w i j hi hj hij ↦ by
      refine le_trans ?_ (le_joinProb K w fun h ↦ by simp [h] at hij)
      have h2 := le_between_of_two_le zero_lt_two ht hab hK hL one_pos hnL
        (filled_chosen hi) (filled_chosen hj) hij
      rw [neg_div]
      gcongr) 0
  set A : Set (Config 1) := ⋃ x : Fin L, InfiniteAt (site L 0 x)
  have hA : MeasurableSet A :=
    .iUnion fun x ↦ Peapods.LongRange.measurableSet_infiniteAt (site L 0 x)
  have hle : ENNReal.ofReal (1 - 1 / 2) ≤ lineLaw K A := by
    have hs := measurable_splice (inside L)
    have hprod : lineLaw K A =
        ∫⁻ w, lineLaw K {η | splice (inside L) (w, η) ∈ A} ∂lineLaw K := by
      conv_lhs => rw [lineLaw, ← map_splice (inside L), Measure.map_apply hs hA]
      exact Measure.prod_apply (hs hA)
    rw [hprod]
    refine key.trans (lintegral_mono fun w ↦ ?_)
    rw [← map_bridge, Measure.map_apply (Measurable.of_eval fun f ↦ measurable_to_bool ?_)
      (SiteBond.measurableSet_infinite_section _ 0)]
    · exact measure_mono fun η hη ↦ infiniteAt_of_cluster hη
    · have : (fun η ↦ decide (η ∈ bridge L 1 t w f)) ⁻¹' {true} = bridge L 1 t w f := by
        ext η
        simp
      rw [this]
      exact measurableSet_bridge w f
  refine (theta_nonneg K).lt_of_ne fun h0 ↦ ?_
  have hz : lineLaw K A = 0 := measure_iUnion_null fun x ↦ by
    have := lineLaw_infiniteAt K (site L 0 x)
    rwa [← h0, measureReal_eq_zero_iff] at this
  rw [hz, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  norm_num at hle

end StatMech.Excess
