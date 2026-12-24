module

public import StatMech.Percolation.PowersOfTwo.Merge
public import StatMech.Percolation.PowersOfTwo.OneDistance
public import StatMech.Percolation.PowersOfTwo.Window

/-!
# Split pairs far from the ends of an interval

The points `x` and `x + d` form a split pair if both lie in clusters of the line with at least `M`
points, and these are not joined inside `{1, …, N}`. If the window of radius `W` around both points
lies in `{1, …, N}`, then there are two cases. Either both have clusters with at least `M` points in
`{1, …, N}`, which are different. The mean number of such pairs is at most `11 N / √(p M)`, where
`p` is the probability of an open pair at distance `d`. Or one of the two clusters is large on the
line, but not in the window. This has probability at most `2 M Φ(W) / W`.

* `real_largeAt_sdiff_rich_le`: a cluster that leaves the window.
* `SplitPairs.sum_split_le`: the mean number of split pairs.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange
open StatMech.Network (openBonds)
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess
open TwoClusters (seenFrom Apart size_see_le sum_apart_le)
open Renorm (Joined seenFrom_mem_rich real_seenFrom_le)

variable {K : ℕ → ℝ≥0} {N R W n M d x : ℕ} {ω : Config 1}

/-- The cluster of `0` has at least `n` points on the line, but fewer in its window. -/
theorem real_largeAt_sdiff_rich_le (hK : Summable K) (hR : 0 < R) (n : ℕ) :
    (lineLaw K).real (LargeAt n \ Rich R n 0) ≤ 2 * n * crossing K R / R := by
  have hmono : Monotone (Window.Exit R n) := fun M M' h ω ⟨hn, x, y, hx, hy, hyM, ho⟩ ↦
    ⟨hn, x, y, hx, hy, hyM.trans h, ho⟩
  refine (measureReal_mono (Set.sdiff_subset_iff.mpr (Window.largeAt_subset R n))).trans ?_
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := lineLaw K) hmono)) (Window.real_exit_le hK hR n)

namespace SplitPairs

/-- The cluster of `x` has at least `M` points on the line, but fewer in the window. -/
def Leaves (W M : ℕ) (x : ℕ) : Set (Config 1) :=
  {ω | (M : ℕ∞) ≤ (cluster ω (point x)).encard ∧ ω ∉ Rich W M x}

theorem real_leaves_le (hK : Summable K) (hW : 0 < W) (M x : ℕ) :
    (lineLaw K).real (Leaves W M x) ≤ 2 * M * crossing K W / W := by
  refine le_trans (measureReal_mono fun ω hω ↦ ?_) ((real_seenFrom_le K x _).trans
    (real_largeAt_sdiff_rich_le hK hW M))
  obtain ⟨h₁, h₂⟩ := hω
  have h₀ : (0 : Vertex 1) + point x = point (x : ℤ) := zero_add _
  rw [← h₀, ← OneDistance.encard_seenFrom] at h₁
  refine ⟨TwoClusters.exists_finset h₁, fun h ↦ h₂ ?_⟩
  rwa [seenFrom_mem_rich, zero_add] at h

/-- A cluster in the window is contained in a cluster of the interval. -/
theorem le_size_of_rich (hx : W < x) (hxN : x + W ≤ N) (h : ω ∈ Rich W M x) :
    M ≤ size (interval N) (openBonds (see 1 N ω)) ⟨x - 1, by omega⟩ := by
  refine le_trans (show M ≤ _ from h) ((size_see_le ω (a := (x : ℤ) - W) (b := 1) (k := x - W - 1)
    (N := N) (by omega) (by omega) (center W)).trans_eq ?_)
  congr 1
  exact Fin.ext (by simp only [Excess.shift, center]; omega)

/-- The pair `{x, x + d}` in the interval. -/
def edge (N x d : ℕ) (hx : 0 < x) (hd : 0 < d) (h : x + d ≤ N) : IntervalEdge N :=
  ⟨(⟨x - 1, by omega⟩, ⟨x + d - 1, by omega⟩), by
    change x - 1 < x + d - 1
    omega⟩

theorem split_subset (hx : W < x) (hd : 0 < d) (h : x + d + W ≤ N) : Split N R n M d x ⊆
    {ω | Apart M (see 1 N ω) (edge N x d (by omega) hd (by omega))} ∪
      (Leaves W M x ∪ Leaves W M (x + d)) := by
  intro ω hω
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hω
  have hc : ((x + d : ℕ) : ℤ) = (x : ℤ) + d := by push_cast; rfl
  have h₂ : (M : ℕ∞) ≤ (cluster ω (point x)).encard := not_lt.mp fun h ↦ h₂ ⟨h₁, h⟩
  have h₄ : (M : ℕ∞) ≤ (cluster ω (point ((x + d : ℕ) : ℤ))).encard := by
    rw [hc]
    exact not_lt.mp fun h ↦ h₄ ⟨h₃, h⟩
  by_cases h₆ : ω ∈ Rich W M x
  swap
  · exact .inr (.inl ⟨h₂, h₆⟩)
  by_cases h₇ : ω ∈ Rich W M (x + d : ℕ)
  swap
  · exact .inr (.inr ⟨h₄, h₇⟩)
  exact .inl ⟨fun hl ↦ h₅ ⟨_, _, hl⟩, le_size_of_rich hx (by omega) h₆,
    le_size_of_rich (by omega) (by omega) h₇⟩

/-- **The mean number of split pairs.** -/
theorem sum_split_le (hK : Summable K) (hW : 0 < W) (hd : 0 < d) (hM : 0 < M)
    (hp : 1 ≤ (openProb (K d) : ℝ) * M) {Q : Finset ℕ} (hQ : ∀ x ∈ Q, W < x ∧ x + d + W ≤ N)
    (R n : ℕ) : ∑ x ∈ Q, (lineLaw K).real (Split N R n M d x) ≤
      11 * N / √((openProb (K d) : ℝ) * M) + #Q * (4 * M * crossing K W / W) := by
  let e (x : Q) : IntervalEdge N := edge N x d (by have := (hQ x x.2).1; omega) hd
    (by have := (hQ x x.2).2; omega)
  let h (e : IntervalEdge N) : ℝ :=
    bitMean (fun e ↦ rate K N e) fun ξ ↦ if Apart M ξ e then 1 else 0
  have hh (e : IntervalEdge N) : 0 ≤ h e := by
    have := lineLaw_see K 1 N fun ξ ↦ Apart M ξ e
    exact measureReal_nonneg.trans_eq this
  have he : Function.Injective e := fun x x' hxx ↦ by
    have h₁ := congrArg (fun e : IntervalEdge N ↦ (e.1.1 : ℕ)) hxx
    have h₂ := (hQ x x.2).1
    have h₃ := (hQ x' x'.2).1
    simp only [e, edge] at h₁
    exact Subtype.ext (by omega)
  have h₁ (x : Q) : (lineLaw K).real (Split N R n M d x) ≤
      h (e x) + 4 * M * crossing K W / W := by
    obtain ⟨h₂, h₃⟩ := hQ x x.2
    refine (measureReal_mono (split_subset h₂ hd h₃)).trans ((measureReal_union_le _ _).trans
      (add_le_add (lineLaw_see K 1 N fun ξ ↦ Apart M ξ (e x)).le
        ((measureReal_union_le _ _).trans ?_)))
    refine (add_le_add (real_leaves_le hK hW M x) (real_leaves_le hK hW M (x + d))).trans_eq ?_
    ring
  have h₂ : ∑ x : Q, h (e x) ≤ 11 * N / √((openProb (K d) : ℝ) * M) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (one_pos.trans_le hp))]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (sum_apart_le K N hM hp)
    rw [← sum_image (f := h) (g := e) fun x _ x' _ hxx ↦ he hxx]
    refine sum_le_sum_of_subset_of_nonneg (fun f hf ↦ ?_) fun f _ _ ↦ hh f
    obtain ⟨x, -, rfl⟩ := mem_image.mp hf
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have := (hQ x x.2).1
    simp only [separation, e, edge]
    omega
  rw [← sum_coe_sort Q fun x ↦ (lineLaw K).real (Split N R n M d x)]
  refine (sum_le_sum fun x _ ↦ h₁ x).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact add_le_add h₂ le_rfl

end SplitPairs
end StatMech.Excess
