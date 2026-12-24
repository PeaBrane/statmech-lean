module

public import StatMech.Percolation.PowersOfTwo.Merge

/-!
# From large clusters in blocks to an infinite cluster

* `theta_pos_of_clusters`: if arbitrarily large blocks have a cluster of positive density with
  probability at least `1 / 2`, then there is an infinite cluster.
* `Base.half_le_real_cluster`: a block whose loss is small with probability at least `3 / 4` has a
  cluster of positive density with probability at least `1 / 2`.
* `Base.mean_le`: a bound for the mean loss in terms of the probability of a larger loss.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange
namespace StatMech.Excess.Renorm
open TwoClusters (seenFrom connected_seenFrom)

variable {K : ℕ → ℝ≥0}

/-- If blocks of arbitrarily large size have a cluster of positive density with probability at least
`1 / 2`, then there is an infinite cluster. -/
theorem theta_pos_of_clusters {κ : ℝ} (hκ : 0 < κ) (h : ∀ N : ℕ, ∃ S ≥ N, 1 / 2 ≤ (lineLaw K).real
    {ω | ∃ t, κ * 2 ^ S ≤ #((range (2 ^ S)).filter fun x ↦ Joined (2 ^ S) ω t x)}) :
    0 < theta K := by
  have key (A : ℕ) : κ / 2 ≤ (lineLaw K).real (LargeAt A) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (A / κ)
    obtain ⟨S, hS, hP⟩ := h N
    have hA : (A : ℝ) ≤ κ * 2 ^ S := by
      rw [div_le_iff₀ hκ] at hN
      have h₁ : (N : ℝ) ≤ 2 ^ S := by
        exact_mod_cast hS.trans (Nat.lt_two_pow_self (n := S)).le
      nlinarith
    have hY (x : ℕ) : MeasurableSet {ω | seenFrom (x + 1) ω ∈ LargeAt A} :=
      measurable_seenFrom _ (measurableSet_largeAt A)
    have hM := Interface.card_events_markov (μ := lineLaw K) (range (2 ^ S))
      (Y := fun x ↦ {ω | seenFrom (x + 1) ω ∈ LargeAt A}) hY (p := (lineLaw K).real (LargeAt A))
      (fun x _ ↦ (real_seenFrom K _ (measurableSet_largeAt A)).le) (t := κ * 2 ^ S) (by positivity)
    have hsub : {ω | ∃ t, κ * 2 ^ S ≤ #((range (2 ^ S)).filter fun x ↦ Joined (2 ^ S) ω t x)} ⊆
        {ω | κ * 2 ^ S ≤ #((range (2 ^ S)).filter fun x ↦
          ω ∈ {ω | seenFrom (x + 1) ω ∈ LargeAt A})} := by
      rintro ω ⟨t, ht⟩
      refine ht.trans (Nat.cast_le.mpr (card_le_card fun x hx ↦ ?_))
      obtain ⟨hx, hj⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hx, ?_⟩
      have hcard : A ≤ #((range (2 ^ S)).filter fun y ↦ Joined (2 ^ S) ω t y) := by
        exact_mod_cast hA.trans ht
      obtain ⟨T, hT, rfl⟩ := exists_subset_card_eq hcard
      refine ⟨T.image fun y ↦ point (1 + (y : ℕ)) - point (x + 1 : ℕ), ?_, fun z hz ↦ ?_⟩
      · refine card_image_of_injective _ fun y y' hyy ↦ ?_
        have := point_injective (sub_left_injective hyy)
        omega
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        obtain ⟨h₁, h₂, h₃⟩ := hj.symm.trans (mem_filter.mp (hT hy)).2
        refine connected_seenFrom ?_
        have := connected_of_linked h₃
        rwa [show ((x + 1 : ℕ) : ℤ) = 1 + (x : ℕ) by push_cast; ring]
    have hle := hP.trans ((measureReal_mono hsub).trans hM)
    rw [card_range] at hle
    push_cast at hle
    rw [mul_comm κ, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ S ≠ 0), le_div_iff₀ hκ] at hle
    linarith
  refine (half_pos hκ).trans_le (ge_of_tendsto' (tendsto_large K) fun A ↦ ?_)
  rw [← lineLaw_largeAt]
  exact key A

namespace Base

variable (B : Base) {S : ℕ}

/-- The mean loss is at most `c` plus the probability that the loss exceeds `c m`. -/
theorem mean_le (K : ℕ → ℝ≥0) (hS : B.s ≤ S) {c : ℝ} (hc : 0 ≤ c) :
    B.mean K S ≤ c + B.tail K S c := by
  have hm : (0 : ℝ) < #(B.pts S) := Nat.cast_pos.mpr (B.card_pts_pos hS)
  have hA := (B.local_exceeds hS c).measurableSet
  have hi : Integrable (B.share S) (lineLaw K) := by
    simpa only [seenFrom_zero] using B.integrable_share K hS 0
  have hi' : Integrable (fun ω ↦ {ω | c * #(B.pts S) < B.loss S ω}.indicator (1 : Config 1 → ℝ) ω)
      (lineLaw K) := (integrable_const (1 : ℝ)).indicator hA
  refine (integral_mono hi ((integrable_const c).add hi') fun ω ↦ ?_).trans_eq ?_
  · simp only [Pi.add_apply]
    by_cases hω : ω ∈ {ω | c * #(B.pts S) < B.loss S ω}
    · rw [Set.indicator_of_mem hω]
      exact (B.share_mem_Icc S ω).2.trans (le_add_of_nonneg_left hc)
    · rw [Set.indicator_of_notMem hω, add_zero, share, div_le_iff₀ hm]
      exact not_lt.mp hω
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const c) hi', integral_indicator_one hA]
    simp [tail]

/-- A small loss and many rich points give a large cluster. -/
theorem half_le_real_cluster (K : ℕ → ℝ≥0) (hS : B.s ≤ S) {p : ℝ}
    (hp : p = (lineLaw K).real (Rich B.R B.n 0) ^ 2) (hp₀ : 0 < p)
    (h₁ : B.tail K S (p / 16) ≤ 1 / 4) (h₂ : 4 * (4 * B.R + 1) / (p ^ 2 * #(B.pts S)) ≤ 1 / 4) :
    1 / 2 ≤ (lineLaw K).real {ω | ∃ t, p / 4 * #(B.pts S) ≤
      #((range (2 ^ S)).filter fun x ↦ Joined (2 ^ S) ω t x)} := by
  have hm : (0 : ℝ) < #(B.pts S) := Nat.cast_pos.mpr (B.card_pts_pos hS)
  have h₃ := (B.real_few_le K hS le_rfl hp hp₀).trans h₂
  set G := {ω : Config 1 | ∃ t, p / 4 * #(B.pts S) ≤
      #((range (2 ^ S)).filter fun x ↦ Joined (2 ^ S) ω t x)}
  have hcover : (Set.univ : Set (Config 1)) ⊆ G ∪ ({ω | p / 16 * #(B.pts S) < B.loss S ω} ∪
      {ω | (#(B.both S (2 ^ S) ω) : ℝ) ≤ p / 2 * #(B.pts S)}) := fun ω _ ↦ by
    by_cases hl : p / 16 * #(B.pts S) < B.loss S ω
    · exact .inr (.inl hl)
    by_cases hf : (#(B.both S (2 ^ S) ω) : ℝ) ≤ p / 2 * #(B.pts S)
    · exact .inr (.inr hf)
    refine .inl ⟨B.top S ω, ?_⟩
    have hsub : B.both S (2 ^ S) ω ⊆
        ((range (2 ^ S)).filter fun x ↦ Joined (2 ^ S) ω (B.top S ω) x) ∪
          (B.pts S).filter fun x : ℕ ↦
            ω ∈ Rich B.R B.n (x + 1) ∧ ¬Joined (2 ^ S) ω (B.top S ω) x := fun x hx ↦ by
      obtain ⟨hx, hr, -⟩ := mem_filter.mp hx
      by_cases hj : Joined (2 ^ S) ω (B.top S ω) x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hj.2.1, hj⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, hr, hj⟩)
    have hle := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hsub).trans (card_union_le _ _))
    have hlost : #((B.pts S).filter fun x : ℕ ↦
        ω ∈ Rich B.R B.n (x + 1) ∧ ¬Joined (2 ^ S) ω (B.top S ω) x) = B.loss S ω :=
      (B.top_spec S ω).2
    rw [hlost] at hle
    push_cast at hle
    have : 0 < p * #(B.pts S) := by positivity
    linarith [not_lt.mp hl, not_le.mp hf]
  have h := (measureReal_mono (μ := lineLaw K) hcover).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_univ] at h
  have h₁' : (lineLaw K).real {ω | p / 16 * #(B.pts S) < B.loss S ω} ≤ 1 / 4 := h₁
  linarith

end Base

end StatMech.Excess.Renorm
