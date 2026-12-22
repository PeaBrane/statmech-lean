module

public import StatMech.Percolation.CriticalDensity.InterfaceDefect
public import StatMech.Percolation.CriticalDensity.Ceiling

/-!
# The number of mesh blocks with a large defect

The mean of the sum of all defects is a sum over pairs of points two or three blocks apart. When the
ceiling holds, all defects are nearly nonnegative, so few of them are large.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Config)
namespace StatMech.Excess.Interface
open CellPairs (Apart)

variable {K : ℕ → ℝ≥0} {n : ℕ}

/-- The components of an interval as a labelling of its points. -/
def label (n : ℕ) (ξ : IntervalEdge n → Bool) : Fin n → (interval n).Cluster (openBonds ξ) :=
  (interval n).block (openBonds ξ)

/-- The large clusters have density at most `θ + ζ` in every block, up to `ζ L`. -/
def Ceil (n A L o : ℕ) (θ ζ : ℝ) {γ : Type*} (κ : Fin n → γ) : Prop :=
  ∀ j, ((big κ A (blk n L o j)).card : ℝ) ≤ θ * (blk n L o j).card + ζ * L

theorem blk_eq_empty {L o j : ℕ} (h : (n + o) / L < j) : blk n L o j = ∅ := by
  refine filter_eq_empty_iff.mpr fun x _ hx ↦ ?_
  have := Nat.div_le_div_right (c := L) (Nat.add_le_add_right x.2.le o)
  omega

/-- The ceiling fails in some block with probability at most the number of blocks times the bound
for one block. -/
theorem lineLaw_not_ceil_le {A L o B : ℕ} (hL : 0 < L) (hB : (n + o) / L < B) {ζ δ : ℝ}
    (hζ : 0 ≤ ζ) (h : ∀ I : Finset (Fin n), I.card ≤ L → (lineLaw K).real {ω | theta K * I.card +
      ζ * L < ((I.filter fun x ↦ A ≤ (internalCluster n ω x).card).card : ℝ)} ≤ δ) :
    (lineLaw K).real {ω | ¬Ceil n A L o (theta K) ζ (label n (see 0 n ω))} ≤ B * δ := by
  have hsub : {ω | ¬Ceil n A L o (theta K) ζ (label n (see 0 n ω))} ⊆ ⋃ j ∈ range B,
      {ω | theta K * (blk n L o j).card + ζ * L <
        (((blk n L o j).filter fun x ↦ A ≤ (internalCluster n ω x).card).card : ℝ)} := by
    intro ω hω
    have hω : ¬Ceil n A L o (theta K) ζ (label n (see 0 n ω)) := hω
    unfold Ceil at hω
    push Not at hω
    obtain ⟨j, hj⟩ := hω
    refine Set.mem_biUnion (x := j) (mem_coe.mpr (mem_range.mpr ?_)) hj
    by_contra hjB
    rw [blk_eq_empty (by omega)] at hj
    simp only [big, filter_empty, card_empty, Nat.cast_zero, mul_zero, zero_add] at hj
    have : 0 ≤ ζ * L := by positivity
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ δ fun j _ ↦ h _ (card_blk_le hL o j)).trans_eq ?_
  rw [card_range, nsmul_eq_mul]

/-- Markov's inequality for the number of blocks with a large defect. -/
theorem lineLaw_many_defects_le {A L o B M : ℕ} (hL : 0 < L) (hB : (n + o) / L < B) {ζ t C : ℝ}
    (hζ₀ : 0 ≤ ζ) (hζ : 8 * ζ * B ≤ 1) (hA : A ≤ ζ * L) (ht : 0 ≤ t)
    (hC : (∑ e : IntervalEdge n, if Apart L o e.1.1 e.1.2 then
      theta K ^ 2 - linkProb (interval n) (rate K n) e.1.1 e.1.2 else 0) ≤ C * (L : ℝ) ^ 2)
    (hP : 2 * B * (lineLaw K).real {ω | ¬Ceil n A L o (theta K) ζ (label n (see 0 n ω))} ≤ 1) :
    t * M * (lineLaw K).real {ω | Ceil n A L o (theta K) ζ (label n (see 0 n ω)) ∧
      M ≤ ((range B).filter fun i ↦
        t * (L : ℝ) ^ 2 < blockDefect (label n (see 0 n ω)) (theta K) L o i).card} ≤ C + 2 := by
  set θ := theta K
  have hθ₀ : 0 ≤ θ := theta_nonneg K
  have hθ : θ ≤ 1 := theta_le_one K
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hB₁ : (1 : ℝ) ≤ B := Nat.one_le_cast.mpr (Nat.one_le_of_lt hB)
  have hζ₁ : ζ ≤ 1 := by nlinarith
  have hle (j : ℕ) : ((blk n L o j).card : ℝ) ≤ L := Nat.cast_le.mpr (card_blk_le hL o j)
  let u : IntervalEdge n → ℝ := fun e ↦ rate K n e
  have hu : 0 ≤ u := fun _ ↦ NNReal.coe_nonneg _
  let G : (IntervalEdge n → Bool) → ℕ → ℝ := fun ξ i ↦ blockDefect (label n ξ) θ L o i
  let bad : (IntervalEdge n → Bool) → ℝ := fun ξ ↦ if ¬Ceil n A L o θ ζ (label n ξ) then 1 else 0
  let many : (IntervalEdge n → Bool) → ℝ := fun ξ ↦ if Ceil n A L o θ ζ (label n ξ) ∧
    M ≤ ((range B).filter fun i ↦ t * (L : ℝ) ^ 2 < G ξ i).card then 1 else 0
  have hmean : bitMean u (fun ξ ↦ ∑ i ∈ range B, G ξ i) ≤ C * (L : ℝ) ^ 2 := by
    refine le_trans (le_of_eq ?_) hC
    have h₁ (ξ) : ∑ i ∈ range B, G ξ i = ∑ e : IntervalEdge n, if Apart L o e.1.1 e.1.2 then
        θ ^ 2 - (if (interval n).Linked (openBonds ξ) e.1.1 e.1.2 then 1 else 0) else 0 :=
      sum_blockDefect hB
    simp only [h₁]
    rw [bitMean_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    split_ifs with h
    · rw [bitMean_sub, bitMean_const, linkProb_eq]
    · exact bitMean_const _ _
  have hpt (ξ) : t * (L : ℝ) ^ 2 * M * many ξ ≤
      (∑ i ∈ range B, G ξ i + 8 * ζ * B * (L : ℝ) ^ 2) + 2 * B * (L : ℝ) ^ 2 * bad ξ := by
    by_cases hc : Ceil n A L o θ ζ (label n ξ)
    · have hb : bad ξ = 0 := ite_eq_right (not_not.mpr hc)
      have hG (i : ℕ) : 0 ≤ G ξ i + 8 * ζ * (L : ℝ) ^ 2 := by
        have h₂ := pairDefect_ge hθ₀ hθ hζ₀ hζ₁ (hle i) (hle (i + 2)) hA (hc i) (hc (i + 2))
        have h₃ := pairDefect_ge hθ₀ hθ hζ₀ hζ₁ (hle i) (hle (i + 3)) hA (hc i) (hc (i + 3))
        change 0 ≤ blockDefect (label n ξ) θ L o i + _
        unfold blockDefect
        linarith
      have hsum : ∑ i ∈ range B, G ξ i + 8 * ζ * B * (L : ℝ) ^ 2 =
          ∑ i ∈ range B, (G ξ i + 8 * ζ * (L : ℝ) ^ 2) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        ring
      rw [hb, mul_zero, add_zero, hsum]
      by_cases hm : M ≤ ((range B).filter fun i ↦ t * (L : ℝ) ^ 2 < G ξ i).card
      · have h₁ : many ξ = 1 := ite_eq_left ⟨hc, hm⟩
        rw [h₁, mul_one]
        have h₂ : ((range B).filter fun i ↦ t * (L : ℝ) ^ 2 < G ξ i).card • (t * (L : ℝ) ^ 2) ≤
            ∑ i ∈ (range B).filter fun i ↦ t * (L : ℝ) ^ 2 < G ξ i, (G ξ i + 8 * ζ * (L : ℝ) ^ 2) :=
          card_nsmul_le_sum _ _ _ fun i hi ↦ by
            have := (mem_filter.mp hi).2
            have : 0 ≤ 8 * ζ * (L : ℝ) ^ 2 := by positivity
            linarith
        rw [nsmul_eq_mul] at h₂
        have h₃ := sum_le_sum_of_subset_of_nonneg
          (filter_subset (fun i ↦ t * (L : ℝ) ^ 2 < G ξ i) (range B)) fun i _ _ ↦ hG i
        have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hm)
          (by positivity : 0 ≤ t * (L : ℝ) ^ 2)
        linarith
      · have h₁ : many ξ = 0 := ite_eq_right fun h ↦ hm h.2
        rw [h₁, mul_zero]
        exact sum_nonneg fun i _ ↦ hG i
    · have hb : bad ξ = 1 := ite_eq_left hc
      have h₁ : many ξ = 0 := ite_eq_right fun h ↦ hc h.1
      have h₂ : ∑ _i ∈ range B, (-2 * (L : ℝ) ^ 2) ≤ ∑ i ∈ range B, G ξ i := by
        refine sum_le_sum fun i _ ↦ ?_
        have h₂ := neg_le_pairDefect (κ := label n ξ) (θ := θ) (hle i) (hle (i + 2))
        have h₃ := neg_le_pairDefect (κ := label n ξ) (θ := θ) (hle i) (hle (i + 3))
        change _ ≤ blockDefect (label n ξ) θ L o i
        unfold blockDefect
        linarith
      rw [sum_const, card_range, nsmul_eq_mul] at h₂
      have h₃ : 0 ≤ 8 * ζ * B * (L : ℝ) ^ 2 := by positivity
      rw [hb, h₁]
      linarith
  have hE := bitMean_le hu hpt
  rw [bitMean_const_mul, bitMean_add, bitMean_add, bitMean_const, bitMean_const_mul] at hE
  have hbad : bitMean u bad =
      (lineLaw K).real {ω | ¬Ceil n A L o θ ζ (label n (see 0 n ω))} :=
    bitMean_ite K 0 n fun ξ ↦ ¬Ceil n A L o θ ζ (label n ξ)
  have hmany : bitMean u many = (lineLaw K).real {ω | Ceil n A L o θ ζ (label n (see 0 n ω)) ∧
      M ≤ ((range B).filter fun i ↦ t * (L : ℝ) ^ 2 <
        blockDefect (label n (see 0 n ω)) θ L o i).card} :=
    bitMean_ite K 0 n fun ξ ↦ Ceil n A L o θ ζ (label n ξ) ∧
      M ≤ ((range B).filter fun i ↦ t * (L : ℝ) ^ 2 < G ξ i).card
  rw [hbad, hmany] at hE
  have h₁ := mul_le_mul_of_nonneg_right hζ (sq_nonneg (L : ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hP (sq_nonneg (L : ℝ))
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (L : ℝ) ^ 2)
  linarith

end StatMech.Excess.Interface
