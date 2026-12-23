module

public import StatMech.Percolation.CriticalDensity.InterfaceBasic
public import StatMech.Percolation.HeavierKernels.LayerLevel

/-!
# Deletion of a layer of large couplings

The layer consists of the rates `J d`, `d ≤ N`, that are at least the `⌈ε N⌉`-th largest one, cut
down to this common value. Its deletion lowers the excess of an interval of length `N` by a sum of
connection probabilities. At a scale where the deficit grows little this sum has order `N²`, and
then some internal cluster has positive density with positive probability.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Config)
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

open Interface

variable {J K D : ℕ → ℝ≥0} {ε : ℝ} {N : ℕ}

namespace LayerDeletion

/-! ### The layer -/

/-- The rates `J d`, `1 ≤ d ≤ N`, that are at least the `⌈ε N⌉`-th largest one, all cut down to this
value, times `β`. -/
def layer (J : ℕ → ℝ≥0) (β : ℝ≥0) (ε : ℝ) (N d : ℕ) : ℝ≥0 :=
  if d ∈ Icc 1 N ∧ level J ε N ≤ J d then β * level J ε N else 0

theorem layer_le (β : ℝ≥0) : layer J β ε N ≤ β • J := fun d ↦ by
  unfold layer
  split_ifs with h
  · exact mul_le_mul_right h.2 β
  · exact zero_le

theorem layer_le_level (β : ℝ≥0) (d : ℕ) : layer J β ε N d ≤ β * level J ε N := by
  unfold layer
  split_ifs
  exacts [le_rfl, zero_le]

/-- The total rate of the layer. -/
theorem tsum_layer (β : ℝ≥0) : ∑' d, (layer J β ε N (d + 1) : ℝ) =
    #{d ∈ Icc 1 N | level J ε N ≤ J d} * (β * level J ε N : ℝ) := by
  rw [tsum_eq_sum (s := range N) fun d hd ↦ ?_]
  · rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    have h : ∑ d ∈ range N, (layer J β ε N (d + 1) : ℝ) =
        ∑ d ∈ Icc 1 N, (layer J β ε N d : ℝ) := by
      rw [range_eq_Ico, sum_Ico_add' (fun d ↦ (layer J β ε N d : ℝ)) 0 N 1]
      exact sum_congr (by ext d; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega) fun _ _ ↦ rfl
    rw [h]
    refine sum_congr rfl fun d hd ↦ ?_
    unfold layer
    by_cases hJ : level J ε N ≤ J d
    · rw [ite_eq_left ⟨hd, hJ⟩, ite_eq_left hJ, NNReal.coe_mul]
    · rw [ite_eq_right fun h ↦ hJ h.2, ite_eq_right hJ, NNReal.coe_zero]
  · have hd : ¬ d < N := fun h ↦ hd (mem_range.mpr h)
    rw [layer, ite_eq_right fun h ↦ by have := mem_Icc.mp h.1; omega, NNReal.coe_zero]

theorem tsum_layer_mem_Icc (β : ℝ≥0) (hε : 0 < ε) (hε' : ε ≤ 1) (hN : 0 < N) :
    ∑' d, (layer J β ε N (d + 1) : ℝ) ∈
      Set.Icc (ε * N * (β * level J ε N)) (β * (N * level J ε N)) := by
  have hb : (0 : ℝ) ≤ β * level J ε N := by positivity
  rw [tsum_layer]
  refine ⟨mul_le_mul_of_nonneg_right ((le_level_iff hε hε' hN).mp le_rfl) hb, ?_⟩
  have h : #{d ∈ Icc 1 N | level J ε N ≤ J d} ≤ N :=
    (card_filter_le _ _).trans_eq (by simp)
  calc _ ≤ (N : ℝ) * (β * level J ε N) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hb
    _ = _ := by ring

/-! ### Deletion and connected pairs -/

/-- The excess lost by a deletion in an interval of length `N`, compared with the loss of density
over the second part of the interval. -/
theorem sub_le_sum_linkProb (hK : Summable K) (hD : D ≤ K) {M : ℕ} (hMN : M ≤ N) :
    (N - M : ℝ) * (density K - density (K - D)) - (deficit K N - deficit K M) ≤
      ∑ e : IntervalEdge N, (D (separation e) : ℝ) *
        linkProb (interval N) (rate K N) e.1.1 e.1.2 := by
  have hH : Summable (K - D) := NNReal.summable_of_le (fun d ↦ tsub_le_self) hK
  have h₁ := (intervalExcess_sub_mem_Icc hD N).2
  have h₂ := (intervalExcess_sub_mem_Icc hD M).1
  have h₃ := deficit_monotone hH hMN
  change _ ≤ ∑ e : IntervalEdge N, (D (separation e) : ℝ) *
    linkProb (interval N) (rate K N) e.1.1 e.1.2 at h₁
  unfold deficit at h₃ ⊢
  linarith

/-- The cluster of `x` for the bits `ξ` of an interval. -/
def cluster (ξ : IntervalEdge N → Bool) (x : Fin N) : Finset (Fin N) :=
  univ.filter fun y ↦ (interval N).Linked (openBonds ξ) x y

/-- The number of connected pairs `i < l` is at most the sum of the cluster sizes. If all clusters
have fewer than `t N` points it is at most `t N²`. -/
theorem sum_linked_le {t : ℝ} (ht : 0 ≤ t) (ξ : IntervalEdge N → Bool) :
    ∑ e : IntervalEdge N, (if (interval N).Linked (openBonds ξ) e.1.1 e.1.2
      then (1 : ℝ) else 0) ≤ t * N ^ 2 + N ^ 2 *
        if ∃ x : Fin N, t * N ≤ #(cluster ξ x) then 1 else 0 := by
  have h₁ : ∑ e : IntervalEdge N, (if (interval N).Linked (openBonds ξ) e.1.1 e.1.2
      then (1 : ℝ) else 0) ≤ ∑ x : Fin N, (#(cluster ξ x) : ℝ) := by
    let F : Fin N × Fin N → ℝ := fun p ↦
      if (interval N).Linked (openBonds ξ) p.1 p.2 then 1 else 0
    have hF (p) : 0 ≤ F p := by
      simp only [F]
      split_ifs <;> norm_num
    calc _ = ∑ p ∈ univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2, F p :=
          (sum_subtype _ (fun p ↦ by simp) F).symm
      _ ≤ ∑ p, F p := sum_le_univ_sum_of_nonneg hF
      _ = _ := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun x _ ↦ ?_
          simp only [F, cluster, sum_boole]
  refine h₁.trans ?_
  split_ifs with h
  · have h₂ : ∑ x : Fin N, (#(cluster ξ x) : ℝ) ≤ ∑ _x : Fin N, (N : ℝ) :=
      sum_le_sum fun x _ ↦ Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin N))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
    have : 0 ≤ t * (N : ℝ) ^ 2 := by positivity
    linarith
  · have h₂ : ∑ x : Fin N, (#(cluster ξ x) : ℝ) ≤ ∑ _x : Fin N, t * N :=
      sum_le_sum fun x _ ↦ (not_le.mp fun hx ↦ h ⟨x, hx⟩).le
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
    linarith

/-- The mean number of connected pairs is at most `t N²`, plus `N²` times the probability that some
internal cluster has at least `t N` points. -/
theorem sum_linkProb_le (K : ℕ → ℝ≥0) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ e : IntervalEdge N, linkProb (interval N) (rate K N) e.1.1 e.1.2 ≤ t * N ^ 2 + N ^ 2 *
      (lineLaw K).real {ω | ∃ x : Fin N, t * N ≤ #(internalCluster N ω x)} := by
  let P : (IntervalEdge N → Bool) → Prop := fun ξ ↦
    ∃ x : Fin N, t * N ≤ #(cluster ξ x)
  have hP : (lineLaw K).real {ω | ∃ x : Fin N, t * N ≤ #(internalCluster N ω x)} =
      bitMean (fun e ↦ rate K N e) fun ξ ↦ if P ξ then 1 else 0 :=
    (bitMean_ite K 0 N P).symm
  rw [hP, ← bitMean_const_mul, ← bitMean_const (fun e ↦ (rate K N e : ℝ)) (t * N ^ 2),
    ← bitMean_add]
  simp only [linkProb_eq]
  rw [← bitMean_sum]
  exact bitMean_le (fun _ ↦ NNReal.coe_nonneg _) fun ξ ↦ sum_linked_le ht ξ

end LayerDeletion

end StatMech.Excess
