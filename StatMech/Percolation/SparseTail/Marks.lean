module

public import StatMech.Percolation.PowersOfTwo.Merge
import StatMech.Probability.Trials

/-!
# Two blocks with few marked points

A block of length `V` contains disjoint copies of a first block, at the positions `o` in a finite
set `O`. The first block has marked points, listed by a finite set `I`, perhaps with repetitions.
For each of them there is an event that depends on the pairs inside the block; if it occurs, then
the marked point is called rich. The number of marked points may be very small compared with the
length of the block.

The block is *good* if some cluster of the block contains all rich marked points, up to a proportion
`δ` of all marked points. Consider two blocks at distance `d ≥ V`. Suppose that in two copies of the
first block a proportion `a` of the marked points is rich in both, except with probability `q`. Then
two good blocks are not joined by a pair at distance `d` with probability at most
`16 q / |O| + exp (-K d a |O| |I| / (4 f))`, where `f` is the largest number of repetitions.

* `real_half_le`: Chebyshev's inequality for pairwise independent events of small probability.
* `Marks.real_apart_le`: the bound for two good blocks that are not joined.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
namespace StatMech.Excess
open TwoClusters (seenFrom)
open Renorm

/-- At least half of `n` pairwise independent events of probability at most `q ≤ 1 / 4` occur with
probability at most `16 q / n`. -/
theorem real_half_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {O : Finset ι} (hO : O.Nonempty) {Y : ι → Set Ω} (hY : ∀ o, MeasurableSet (Y o)) {q : ℝ}
    (hq : q ≤ 1 / 4) (hYq : ∀ o ∈ O, μ.real (Y o) ≤ q)
    (hpair : ∀ o ∈ O, ∀ o' ∈ O, o ≠ o' → μ.real (Y o ∩ Y o') ≤ μ.real (Y o) * μ.real (Y o')) :
    μ.real {ω | (#O : ℝ) / 2 ≤ #{o ∈ O | ω ∈ Y o}} ≤ 16 * q / #O := by
  have hn : (0 : ℝ) < #O := Nat.cast_pos.mpr hO.card_pos
  let A (o : O) : Set Ω := Y o
  have hA (o : O) : MeasurableSet (A o) := hY o
  set X := OAI.TrialCounts.count A
  have hX (ω : Ω) : X ω = #{o ∈ O | ω ∈ Y o} := by
    simp only [X, OAI.TrialCounts.count, A, Set.indicator_apply]
    rw [sum_coe_sort O fun o ↦ if ω ∈ Y o then (1 : ℝ) else 0, sum_boole]
  have hsum : ∑ o : O, μ.real (A o) ≤ #O * q := by
    refine (sum_le_sum (g := fun _ ↦ q) fun (o : O) _ ↦ hYq o o.2).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hmean : ∫ ω, X ω ∂μ ≤ #O * q := by
    rw [OAI.TrialCounts.count_mean μ A hA]
    exact hsum
  have hvar : variance X μ ≤ #O * q :=
    (Trials.count_variance_le μ A hA _ (fun _ ↦ rfl) fun o o' h ↦
      hpair o o.2 o' o'.2 fun h' ↦ h (Subtype.ext h')).trans hsum
  have h := meas_ge_le_variance_div_sq (OAI.TrialCounts.count_memLp μ A hA)
    (by positivity : 0 < (#O : ℝ) / 4)
  have h' : μ.real {ω | (#O : ℝ) / 4 ≤ |X ω - ∫ ω, X ω ∂μ|} ≤ variance X μ / ((#O : ℝ) / 4) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) h
  refine (measureReal_mono fun ω hω ↦ ?_).trans (h'.trans ?_)
  · have hω : (#O : ℝ) / 2 ≤ #{o ∈ O | ω ∈ Y o} := hω
    rw [← hX] at hω
    have h₁ := mul_le_mul_of_nonneg_left hq hn.le
    have h₂ : (#O : ℝ) / 4 ≤ X ω - ∫ ω, X ω ∂μ := by linarith
    exact h₂.trans (le_abs_self _)
  · rw [div_le_div_iff₀ (by positivity) hn]
    have := mul_le_mul_of_nonneg_right hvar hn.le
    linarith

/-- The first block `{1, …, size}` with its marked points `pos i + 1`, and the events that they are
rich. -/
structure Marks (I : Type*) where
  /-- The length of the block. -/
  size : ℕ
  /-- The marked points, counted from `0`. -/
  pos : I → ℕ
  /-- The event that a marked point is rich. -/
  rich : I → Set (Config 1)
  pos_lt : ∀ i, pos i < size
  local_rich : ∀ i, Local size fun ω ↦ ω ∈ rich i

namespace Marks

variable {I : Type*} [Fintype I] (B : Marks I) {O : Finset ℕ} {V c c' d o : ℕ} {a q δ δ' : ℝ}
  {ω ω' : Config 1} {K : ℕ → ℝ≥0}

/-- The copies of the first block at the positions `O` are disjoint and lie in `{1, …, V}`. -/
structure Placed (O : Finset ℕ) (V : ℕ) : Prop where
  le : ∀ o ∈ O, o + B.size ≤ V
  sep : ∀ o ∈ O, ∀ o' ∈ O, o ≠ o' → o + B.size ≤ o' ∨ o' + B.size ≤ o

omit [Fintype I] in
theorem placed_zero : B.Placed {0} B.size :=
  ⟨fun o ho ↦ by rw [mem_singleton.mp ho, zero_add], fun o ho o' ho' hne ↦
    (hne ((mem_singleton.mp ho).trans (mem_singleton.mp ho').symm)).elim⟩

/-! ### Independence -/

/-- Events of two disjoint blocks are independent. -/
theorem real_inter_seenFrom (K : ℕ → ℝ≥0) {P Q : Config 1 → Prop} (hP : Local V P) (hQ : Local V Q)
    (h : c + V ≤ c' ∨ c' + V ≤ c) :
    (lineLaw K).real {ω | P (seenFrom c ω) ∧ Q (seenFrom c' ω)} =
      (lineLaw K).real {ω | P ω} * (lineLaw K).real {ω | Q ω} := by
  have h₁ := Interface.lineLaw_inter K (ι₁ := linePair (1 + (c : ℤ)) V)
    (ι₂ := linePair (1 + (c' : ℤ)) V) (Interface.linePair_ne (by omega))
    (fun ξ ↦ P (fill V ξ)) fun ξ ↦ Q (fill V ξ)
  have e₁ (P : Config 1 → Prop) (hP : Local V P) (c : ℕ) (ω : Config 1) :
      P (seenFrom c ω) ↔ P (fill V (see (1 + (c : ℤ)) V ω)) := by
    rw [← see_seenFrom]
    exact iff_of_eq (hP.eq_fill _)
  have e₂ (P : Config 1 → Prop) (hP : Local V P) (c : ℕ) :
      (lineLaw K).real {ω | P (fill V (see (1 + (c : ℤ)) V ω))} = (lineLaw K).real {ω | P ω} := by
    rw [← real_seenFrom K c hP.measurableSet]
    exact congrArg _ (Set.ext fun ω ↦ (e₁ P hP c ω).symm)
  rw [← e₂ P hP c, ← e₂ Q hQ c']
  refine Eq.trans ?_ h₁
  exact congrArg _ (Set.ext fun ω ↦ and_congr (e₁ P hP c ω) (e₁ Q hQ c' ω))

/-! ### Points that are rich in both blocks -/

/-- In the first block and its copy at distance `d` fewer than `a |I|` marked points are rich in
both. -/
def Thin (d : ℕ) (a : ℝ) : Set (Config 1) :=
  {ω | (#{i | ω ∈ B.rich i ∧ seenFrom d ω ∈ B.rich i} : ℝ) < a * Fintype.card I}

/-- `Thin` in terms of the bits in the two blocks. -/
def Poor (a : ℝ) (ξ : IntervalEdge B.size ⊕ IntervalEdge B.size → Bool) : Prop :=
  (#{i | fill B.size (fun e ↦ ξ (.inl e)) ∈ B.rich i ∧
    fill B.size (fun e ↦ ξ (.inr e)) ∈ B.rich i} : ℝ) < a * Fintype.card I

/-- The pairs in the copies of the first block at `o` and `o + d`. -/
def twoBlocks (o d : ℕ) : IntervalEdge B.size ⊕ IntervalEdge B.size → Pair 1 :=
  Sum.elim (linePair (1 + (o : ℤ)) B.size) (linePair (1 + ((d + o : ℕ) : ℤ)) B.size)

theorem seenFrom_mem_thin : seenFrom o ω ∈ B.Thin d a ↔ B.Poor a fun e ↦ ω (B.twoBlocks o d e) := by
  have h (i : I) (c : ℕ) : seenFrom c ω ∈ B.rich i ↔
      fill B.size (see (1 + (c : ℤ)) B.size ω) ∈ B.rich i := by
    rw [← see_seenFrom]
    exact iff_of_eq ((B.local_rich i).eq_fill _)
  rw [Thin, Set.mem_ofPred_eq]
  simp only [seenFrom_seenFrom, h]
  rfl

theorem local_thin (d : ℕ) (a : ℝ) : Local (d + B.size) fun ω ↦ ω ∈ B.Thin d a := by
  intro ω ω' h
  have h₁ (i : I) : (ω ∈ B.rich i) = (ω' ∈ B.rich i) :=
    (B.local_rich i).mono (Nat.le_add_left _ _) ω ω' h
  have h₂ (i : I) : (seenFrom d ω ∈ B.rich i) = (seenFrom d ω' ∈ B.rich i) :=
    (B.local_rich i).shift le_rfl ω ω' h
  simp only [Thin, Set.mem_ofPred_eq, h₁, h₂]

/-- The marked points that are rich in both of two blocks at distance `d`. -/
def common (O : Finset ℕ) (d : ℕ) (ω : Config 1) : Finset (ℕ × I) :=
  {e ∈ O ×ˢ univ | seenFrom e.1 ω ∈ B.rich e.2 ∧ seenFrom e.1 (seenFrom d ω) ∈ B.rich e.2}

theorem le_card_common (ha : 0 ≤ a)
    (h : (#{o ∈ O | seenFrom o ω ∈ B.Thin d a} : ℝ) ≤ (#O : ℝ) / 2) :
    a / 2 * (#O * Fintype.card I) ≤ #(B.common O d ω) := by
  have h₁ : (#(B.common O d ω) : ℝ) = ∑ o ∈ O,
      (#{i | seenFrom o ω ∈ B.rich i ∧ seenFrom d (seenFrom o ω) ∈ B.rich i} : ℝ) := by
    simp only [common, card_filter, sum_product, seenFrom_seenFrom, Nat.add_comm d]
    push_cast
    rfl
  have h₂ : (#O : ℝ) = #{o ∈ O | seenFrom o ω ∈ B.Thin d a} +
      #{o ∈ O | seenFrom o ω ∉ B.Thin d a} := by
    exact_mod_cast (card_filter_add_card_filter_not (s := O) fun o ↦ seenFrom o ω ∈ B.Thin d a).symm
  have h₃ : #{o ∈ O | seenFrom o ω ∉ B.Thin d a} * (a * Fintype.card I) ≤
      (#(B.common O d ω) : ℝ) := by
    rw [h₁, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun o ho ↦ not_lt.mp (mem_filter.mp ho).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)
  have h₄ := mul_le_mul_of_nonneg_right (by linarith :
    (#O : ℝ) / 2 ≤ #{o ∈ O | seenFrom o ω ∉ B.Thin d a})
    (by positivity : 0 ≤ a * Fintype.card I)
  linarith

/-- Few marked points are rich in both blocks. -/
theorem real_few_common_le (hP : B.Placed O V) (hO : O.Nonempty) (hd : V ≤ d) (ha : 0 ≤ a)
    (hq : (lineLaw K).real (B.Thin d a) ≤ q) (hq' : q ≤ 1 / 4) :
    (lineLaw K).real {ω | (#(B.common O d ω) : ℝ) < a / 2 * (#O * Fintype.card I)} ≤
      16 * q / #O := by
  have hm : MeasurableSet (B.Thin d a) := (B.local_thin d a).measurableSet
  have hr (o : ℕ) : (lineLaw K).real {ω | seenFrom o ω ∈ B.Thin d a} =
      (lineLaw K).real (B.Thin d a) := real_seenFrom K o hm
  refine (measureReal_mono fun ω hω ↦ ?_).trans (real_half_le (lineLaw K) hO
    (Y := fun o ↦ {ω | seenFrom o ω ∈ B.Thin d a}) (fun o ↦ measurable_seenFrom o hm) hq'
    (fun o _ ↦ (hr o).trans_le hq) fun o ho o' ho' hne ↦ ?_)
  · by_contra h
    exact (not_le.mpr hω) (B.le_card_common ha (not_le.mp h).le)
  · have h₁ := hP.le o ho
    have h₂ := hP.le o' ho'
    have h₃ := hP.sep o ho o' ho' hne
    have h := Interface.lineLaw_inter K (ι₁ := B.twoBlocks o d) (ι₂ := B.twoBlocks o' d)
      (fun e e' ↦ by
        rcases e with e | e <;> rcases e' with e' | e' <;>
          exact Interface.linePair_ne (by push_cast; omega) e e') (B.Poor a) (B.Poor a)
    simp only [← seenFrom_mem_thin] at h
    exact h.le

/-! ### Good blocks -/

/-- The rich marked points outside the cluster of `t + 1`. -/
def lost (V : ℕ) (O : Finset ℕ) (ω : Config 1) (t : ℕ) : Finset (ℕ × I) :=
  {e ∈ O ×ˢ univ | seenFrom e.1 ω ∈ B.rich e.2 ∧ ¬Joined V ω t (e.1 + B.pos e.2)}

/-- The cluster of `t + 1` contains all rich marked points up to a proportion `δ`. -/
def Small (V : ℕ) (O : Finset ℕ) (δ : ℝ) (ω : Config 1) (t : ℕ) : Prop :=
  (#(B.lost V O ω t) : ℝ) ≤ δ * (#O * Fintype.card I)

/-- The block is good. -/
def Good (V : ℕ) (O : Finset ℕ) (δ : ℝ) : Set (Config 1) := {ω | ∃ t, B.Small V O δ ω t}

/-- A point of the best cluster of a good block. -/
def top (V : ℕ) (O : Finset ℕ) (δ : ℝ) (ω : Config 1) : ℕ := Classical.epsilon (B.Small V O δ ω)

theorem small_top (h : ω ∈ B.Good V O δ) : B.Small V O δ ω (B.top V O δ ω) :=
  Classical.epsilon_spec h

theorem good_mono (h : δ ≤ δ') : B.Good V O δ ⊆ B.Good V O δ' := fun _ ⟨t, ht⟩ ↦
  ⟨t, le_trans ht (mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem thin_mono (h : δ ≤ δ') {d : ℕ} : B.Thin d δ ⊆ B.Thin d δ' := fun ω hω ↦ by
  have hω : (#{i | ω ∈ B.rich i ∧ seenFrom d ω ∈ B.rich i} : ℝ) < δ * Fintype.card I := hω
  exact lt_of_lt_of_le hω (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

theorem local_lost (hP : B.Placed O V) (t : ℕ) : Local V fun ω ↦ B.lost V O ω t := by
  intro ω ω' h
  refine filter_congr fun e he ↦ ?_
  have h₁ : (seenFrom e.1 ω ∈ B.rich e.2) = (seenFrom e.1 ω' ∈ B.rich e.2) :=
    (B.local_rich e.2).shift (hP.le _ (mem_product.mp he).1) ω ω' h
  have h₂ : Joined V ω t (e.1 + B.pos e.2) = Joined V ω' t (e.1 + B.pos e.2) :=
    local_joined _ _ _ ω ω' h
  rw [h₁, h₂]

theorem local_small (hP : B.Placed O V) (δ : ℝ) : Local V (B.Small V O δ) := fun ω ω' h ↦ by
  funext t
  have : B.lost V O ω t = B.lost V O ω' t := B.local_lost hP t ω ω' h
  rw [Small, Small, this]

theorem local_top (hP : B.Placed O V) (δ : ℝ) : Local V (B.top V O δ) := fun ω ω' h ↦ by
  rw [top, top, B.local_small hP δ ω ω' h]

theorem local_good (hP : B.Placed O V) (δ : ℝ) : Local V fun ω ↦ ω ∈ B.Good V O δ :=
  fun ω ω' h ↦ by
    simp only [Good, Set.mem_ofPred_eq, B.local_small hP δ ω ω' h]

theorem measurableSet_good (hP : B.Placed O V) (δ : ℝ) : MeasurableSet (B.Good V O δ) :=
  (B.local_good hP δ).measurableSet

/-! ### Two good blocks -/

/-- Both blocks are good, and no pair at distance `d` joins their best clusters. -/
def Apart (V : ℕ) (O : Finset ℕ) (δ : ℝ) (d : ℕ) : Set (Config 1) :=
  {ω | ω ∈ B.Good V O δ ∧ seenFrom d ω ∈ B.Good V O δ ∧ ∀ y, Joined V ω (B.top V O δ ω) y →
    Joined V (seenFrom d ω) (B.top V O δ (seenFrom d ω)) y → ω (bond d y) = false}

/-- The marked points that are rich in both blocks and lie in both best clusters. -/
def coreMarks (V : ℕ) (O : Finset ℕ) (δ : ℝ) (d : ℕ) (ω : Config 1) : Finset (ℕ × I) :=
  {e ∈ B.common O d ω | Joined V ω (B.top V O δ ω) (e.1 + B.pos e.2) ∧
    Joined V (seenFrom d ω) (B.top V O δ (seenFrom d ω)) (e.1 + B.pos e.2)}

/-- The points at which these marks lie. -/
def core (V : ℕ) (O : Finset ℕ) (δ : ℝ) (d : ℕ) (ω : Config 1) : Finset ℕ :=
  (B.coreMarks V O δ d ω).image fun e ↦ e.1 + B.pos e.2

theorem core_congr (hP : B.Placed O V) (h₁ : see 1 V ω = see 1 V ω')
    (h₂ : see 1 V (seenFrom d ω) = see 1 V (seenFrom d ω')) :
    B.core V O δ d ω = B.core V O δ d ω' := by
  refine congrArg (image _) ?_
  simp only [coreMarks, common, filter_filter]
  refine filter_congr fun e he ↦ ?_
  have ho := hP.le _ (mem_product.mp he).1
  have r₁ : (seenFrom e.1 ω ∈ B.rich e.2) = (seenFrom e.1 ω' ∈ B.rich e.2) :=
    (B.local_rich e.2).shift ho ω ω' h₁
  have r₂ : (seenFrom e.1 (seenFrom d ω) ∈ B.rich e.2) =
      (seenFrom e.1 (seenFrom d ω') ∈ B.rich e.2) := (B.local_rich e.2).shift ho _ _ h₂
  have j₁ (t y : ℕ) : Joined V ω t y = Joined V ω' t y := local_joined V t y ω ω' h₁
  have j₂ (t y : ℕ) : Joined V (seenFrom d ω) t y = Joined V (seenFrom d ω') t y :=
    local_joined V t y _ _ h₂
  rw [r₁, r₂, B.local_top hP δ ω ω' h₁, B.local_top hP δ _ _ h₂, j₁, j₂]

theorem local_core (hP : B.Placed O V) (δ : ℝ) (d : ℕ) : Local (d + V) (B.core V O δ d) :=
  fun ω ω' h ↦ B.core_congr hP
    (Local.mono (f := see 1 V) (fun _ _ h ↦ h) (Nat.le_add_left _ _) ω ω' h)
    (Local.shift (f := see 1 V) (fun _ _ h ↦ h) le_rfl ω ω' h)

/-- A point carries at most `f` marks. -/
theorem card_marks_le (hP : B.Placed O V) {f : ℕ} (hf : ∀ y, #{i | B.pos i = y} ≤ f)
    {T : Finset (ℕ × I)} (hT : T ⊆ O ×ˢ univ) :
    #T ≤ f * #(T.image fun e ↦ e.1 + B.pos e.2) := by
  refine card_le_mul_card_image _ _ fun y hy ↦ ?_
  obtain ⟨e₀, he₀, rfl⟩ := mem_image.mp hy
  refine le_trans (card_le_card_of_injOn (t := {i | B.pos i = B.pos e₀.2}) Prod.snd
    (fun e he ↦ ?_) fun e he e' he' h ↦ ?_) (hf (B.pos e₀.2))
  · obtain ⟨he, h⟩ := mem_filter.mp he
    have h₁ := B.pos_lt e.2
    have h₂ := B.pos_lt e₀.2
    have : e.1 = e₀.1 := by
      by_contra hne
      have := hP.sep _ (mem_product.mp (hT he)).1 _ (mem_product.mp (hT he₀)).1 hne
      omega
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  · have h₁ := (mem_filter.mp he).2
    have h₂ := (mem_filter.mp he').2
    refine Prod.ext ?_ h
    rw [h] at h₁
    omega

theorem card_common_le (hω : ω ∈ B.Good V O δ) (hω' : seenFrom d ω ∈ B.Good V O δ) :
    (#(B.common O d ω) : ℝ) ≤
      #(B.coreMarks V O δ d ω) + 2 * δ * (#O * Fintype.card I) := by
  have hsub : B.common O d ω ⊆ B.coreMarks V O δ d ω ∪ B.lost V O ω (B.top V O δ ω) ∪
      B.lost V O (seenFrom d ω) (B.top V O δ (seenFrom d ω)) := by
    intro e he
    obtain ⟨hp, h₁, h₂⟩ := mem_filter.mp he
    by_cases h₃ : Joined V ω (B.top V O δ ω) (e.1 + B.pos e.2)
    · by_cases h₄ : Joined V (seenFrom d ω) (B.top V O δ (seenFrom d ω)) (e.1 + B.pos e.2)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he, h₃, h₄⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, h₂, h₄⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h₁, h₃⟩))
  have h : (#(B.common O d ω) : ℝ) ≤ #(B.coreMarks V O δ d ω) +
      #(B.lost V O ω (B.top V O δ ω)) +
        #(B.lost V O (seenFrom d ω) (B.top V O δ (seenFrom d ω))) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h₁ := B.small_top hω
  have h₂ := B.small_top hω'
  rw [Small] at h₁ h₂
  linarith

/-- **Joining two good blocks.** If in two copies of the first block at distance `d ≥ V` a
proportion `a` of the marked points is rich in both, except with probability `q ≤ 1 / 4`, then two
good blocks at distance `d` are not joined with probability at most
`16 q / |O| + exp (-K d a |O| |I| / (4 f))`. -/
theorem real_apart_le [Nonempty I] (hP : B.Placed O V) (hO : O.Nonempty) (hd : V ≤ d) (ha : 0 ≤ a)
    (hq : (lineLaw K).real (B.Thin d a) ≤ q) (hq' : q ≤ 1 / 4) (hδ : 8 * δ ≤ a) {f : ℕ}
    (hf₀ : 0 < f) (hf : ∀ y, #{i | B.pos i = y} ≤ f) :
    (lineLaw K).real (B.Apart V O δ d) ≤
      16 * q / #O + Real.exp (-(K d * (a / 4 * (#O * Fintype.card I) / f))) := by
  have hd₀ : 0 < d := by
    obtain ⟨o, ho⟩ := hO
    have := hP.le o ho
    have := B.pos_lt (Classical.arbitrary I)
    omega
  have h₁ := B.real_few_common_le hP hO hd ha hq hq'
  have hm : MeasurableSet {ω | a / 4 * (#O * Fintype.card I) / f ≤ #(B.core V O δ d ω) ∧
      ∀ y ∈ B.core V O δ d ω, ω (bond d y) = false} := by
    refine Local.measurableSet (M := d + V) fun ω ω' h ↦ ?_
    rw [B.local_core hP δ d ω ω' h]
    refine propext (and_congr_right fun _ ↦ forall₂_congr fun y hy ↦ ?_)
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    have h₂ := hP.le _ (mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1).1
    have h₃ := B.pos_lt e.2
    exact iff_of_eq (local_bond hd₀ (by omega) false ω ω' h)
  have h₂ := real_closed_le K hd (A := B.core V O δ d) (b := a / 4 * (#O * Fintype.card I) / f)
    (fun w η ↦ B.core_congr hP (see_splice le_rfl 1 w η)
      (by rw [see_seenFrom, see_seenFrom, see_splice le_rfl])) hm
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  obtain ⟨hg, hg', hj⟩ := hω
  by_cases hc : (#(B.common O d ω) : ℝ) < a / 2 * (#O * Fintype.card I)
  · exact .inl hc
  refine .inr ⟨?_, fun y hy ↦ ?_⟩
  · have h₃ := B.card_common_le hg hg'
    have h₄ : (#(B.coreMarks V O δ d ω) : ℝ) ≤ f * #(B.core V O δ d ω) := by
      exact_mod_cast B.card_marks_le hP hf
        ((filter_subset _ _).trans (filter_subset _ _) : B.coreMarks V O δ d ω ⊆ O ×ˢ univ)
    have h₅ := mul_le_mul_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ #O * Fintype.card I)
    rw [div_le_iff₀' (Nat.cast_pos.mpr hf₀)]
    linarith [not_lt.mp hc]
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    obtain ⟨h₃, h₄⟩ := (mem_filter.mp he).2
    exact hj _ h₃ h₄

end Marks
end StatMech.Excess
