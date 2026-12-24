module

public import StatMech.Percolation.PowersOfTwo.Blocks

/-!
# Edges between two blocks

Two blocks of `2^S` points are at distance `d ≥ 2^S`. Many marked points `x` are such that `x` is
rich in the first block and `x + d` in the second one, by Chebyshev's inequality. If both blocks
have a small loss, then most of these `x` lie in the best cluster of the first block, and `x + d` in
that of the second one. So some pair `{x, x + d}` joins the two clusters, unless many independent
pairs are closed.

* `real_apart_le`: the bound for the probability that two good blocks are not joined.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
open StatMech.Network (openBonds)
namespace StatMech.Excess.Renorm
open TwoClusters (seenFrom)
open ThresholdBlocks (splice measurable_splice map_splice law_exists)

variable {β : Type*} {M M' N c d : ℕ} {ω ω' : Config 1}

/-! ### More on local functions -/

theorem Local.shift {f : Config 1 → β} (h : Local M f) (hc : c + M ≤ M') :
    Local M' fun ω ↦ f (seenFrom c ω) := fun ω ω' he ↦
  h _ _ (by rw [← pull_see hc, ← pull_see hc, he])

theorem seenFrom_zero (ω : Config 1) : seenFrom 0 ω = ω := by
  funext e
  have : (fun x : Vertex 1 ↦ x + point (0 : ℕ)) = id := by
    funext x i
    simp [point]
  simp only [seenFrom, this, Sym2.map_id', id_eq]

theorem Local.mono {f : Config 1 → β} (h : Local M f) (hM : M ≤ M') : Local M' f := by
  simpa only [seenFrom_zero] using h.shift (c := 0) (by omega)

theorem Local.measurableSet {P : Config 1 → Prop} (h : Local M P) : MeasurableSet {ω | P ω} := by
  have : {ω | P ω} = {ω | P (fill M (see 1 M ω))} := by
    ext ω
    exact iff_of_eq (h.eq_fill ω)
  rw [this]
  exact Interface.measurableSet_see 1 M fun ξ ↦ P (fill M ξ)

/-- The pair `{x + 1, x + d + 1}`. -/
def bond (d x : ℕ) : Pair 1 := s(point (1 + (x : ℕ)), point (1 + (x + d : ℕ)))

theorem local_bond {x : ℕ} (hd : 0 < d) (hx : x + d < M) (b : Bool) :
    Local M fun ω ↦ ω (bond d x) = b := fun ω ω' h ↦ by
  have h' := congrFun h ⟨(⟨x, by omega⟩, ⟨x + d, hx⟩), Nat.lt_add_of_pos_right hd⟩
  exact congrArg (· = b) h'

/-! ### Short pairs -/

/-- The distance of the two points of a pair. -/
def length : Pair 1 → ℕ :=
  Sym2.lift ⟨fun x y ↦ (x 0 - y 0).natAbs, fun x y ↦ by
    dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩

theorem length_bond (d x : ℕ) : length (bond d x) = d := by
  change ((1 + (x : ℕ) : ℤ) - (1 + (x + d : ℕ))).natAbs = d
  omega

theorem pairRate_bond (K : ℕ → ℝ≥0) (d x : ℕ) : pairRate K (bond d x) = K d :=
  congrArg K (length_bond d x)

theorem bond_injective (d : ℕ) : (bond d).Injective := fun x y h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
  · have := point_injective h₁
    omega
  · have := point_injective h₁
    have := point_injective h₂
    omega

/-- The pairs of points at distance less than `M`. -/
def short (M : ℕ) : Set (Pair 1) := {e | length e < M}

/-- Intervals of at most `M` points see only short pairs. -/
theorem see_splice (h : N ≤ M) (a : ℤ) (w η : Config 1) :
    see a N (splice (short M) (w, η)) = see a N w := by
  funext e
  have h₁ : (e.1.1 : ℕ) < e.1.2 := e.2
  have h₂ := e.1.2.2
  have : linePair a N e ∈ short M := by
    change ((a + (e.1.1 : ℕ) : ℤ) - (a + (e.1.2 : ℕ))).natAbs < M
    omega
  simp [see, splice, this]

theorem real_all_closed (K : ℕ → ℝ≥0) (d : ℕ) (A : Finset ℕ) :
    (lineLaw K).real {η | ∀ x ∈ A, η (bond d x) = false} = Real.exp (-(K d * #A)) := by
  have h := law_exists (fun e ↦ openProb (pairRate K e)) (A.image (bond d))
  have hc : {η : Config 1 | ∀ x ∈ A, η (bond d x) = false} =
      {η : Config 1 | ∃ e ∈ A.image (bond d), η e = true}ᶜ := by
    ext η
    simp
  have hm : MeasurableSet {η : Config 1 | ∃ e ∈ A.image (bond d), η e = true} := by
    have : {η : Config 1 | ∃ e ∈ A.image (bond d), η e = true} =
        ⋃ e ∈ A.image (bond d), {η | η e = true} := by
      ext η
      simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun e _ ↦
      measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  rw [hc, probReal_compl_eq_one_sub hm]
  unfold lineLaw
  rw [h, sub_sub_cancel, prod_image (bond_injective d).injOn]
  simp only [pairRate_bond]
  rw [prod_const, mul_comm, ← mul_neg, Real.exp_nat_mul]
  simp [openProb, Bond.activation]

/-- If a set `A` of at least `b` pairs at distance `d` depends only on shorter pairs, then all pairs
of `A` are closed with probability at most `exp (-K d b)`. -/
theorem real_closed_le (K : ℕ → ℝ≥0) (hd : M ≤ d) {A : Config 1 → Finset ℕ} {b : ℝ}
    (hA : ∀ w η, A (splice (short M) (w, η)) = A w)
    (hm : MeasurableSet {ω | b ≤ #(A ω) ∧ ∀ x ∈ A ω, ω (bond d x) = false}) :
    (lineLaw K).real {ω | b ≤ #(A ω) ∧ ∀ x ∈ A ω, ω (bond d x) = false} ≤
      Real.exp (-(K d * b)) := by
  set E := {ω : Config 1 | b ≤ #(A ω) ∧ ∀ x ∈ A ω, ω (bond d x) = false} with hE
  have hs := measurable_splice (short M)
  have hprod : lineLaw K E = ∫⁻ w, lineLaw K {η | splice (short M) (w, η) ∈ E} ∂lineLaw K := by
    conv_lhs => rw [lineLaw, ← map_splice (short M), Measure.map_apply hs hm]
    exact Measure.prod_apply (hs hm)
  have hle (w : Config 1) : lineLaw K {η | splice (short M) (w, η) ∈ E} ≤
      ENNReal.ofReal (Real.exp (-(K d * b))) := by
    have hb (x : ℕ) (η : Config 1) : splice (short M) (w, η) (bond d x) = η (bond d x) := by
      have : bond d x ∉ short M := by
        change ¬length (bond d x) < M
        rw [length_bond]
        omega
      simp [splice, this]
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h : b ≤ #(A w)
    · have hsub : {η : Config 1 | splice (short M) (w, η) ∈ E} ⊆
          {η | ∀ x ∈ A w, η (bond d x) = false} := fun η hη x hx ↦ by
        exact (hb x η).symm.trans (hη.2 x (by rwa [hA]))
      exact (measureReal_mono hsub).trans ((real_all_closed K d (A w)).trans_le
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h (K d).2))))
    · have : {η : Config 1 | splice (short M) (w, η) ∈ E} = ∅ :=
        Set.eq_empty_of_forall_notMem fun η hη ↦ h (by simpa only [hA] using hη.1)
      rw [this, measureReal_empty]
      exact (Real.exp_pos _).le
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  rw [hprod]
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-! ### Points that are rich in both blocks -/

/-- The window of `x` and its copy at distance `d`. -/
def windows (R d x : ℕ) : IntervalEdge (2 * R + 1) ⊕ IntervalEdge (2 * R + 1) → Pair 1 :=
  Sum.elim (linePair ((x : ℤ) + 1 - R) (2 * R + 1)) (linePair ((x : ℤ) + 1 + d - R) (2 * R + 1))

/-- The points `x + 1` and `x + d + 1` are both rich. -/
def RichPair (R n d x : ℕ) : Set (Config 1) :=
  {ω | ω ∈ Rich R n ((x : ℤ) + 1) ∧ ω ∈ Rich R n ((x : ℤ) + 1 + d)}

/-- `RichPair` in terms of the bits in the two windows. -/
def BothLarge (R n : ℕ) (ξ : IntervalEdge (2 * R + 1) ⊕ IntervalEdge (2 * R + 1) → Bool) : Prop :=
  n ≤ size (interval (2 * R + 1)) (openBonds fun e ↦ ξ (.inl e)) (center R) ∧
    n ≤ size (interval (2 * R + 1)) (openBonds fun e ↦ ξ (.inr e)) (center R)

theorem richPair_eq (R n d x : ℕ) :
    RichPair R n d x = {ω | BothLarge R n fun e ↦ ω (windows R d x e)} := rfl

theorem measurableSet_richPair (R n d x : ℕ) : MeasurableSet (RichPair R n d x) :=
  (measurableSet_rich R n _).inter (measurableSet_rich R n _)

theorem real_richPair (K : ℕ → ℝ≥0) {R d : ℕ} (hd : 2 * R + 1 ≤ d) (n x : ℕ) :
    (lineLaw K).real (RichPair R n d x) = (lineLaw K).real (Rich R n 0) ^ 2 := by
  have h := Interface.lineLaw_inter K (ι₁ := linePair ((x : ℤ) + 1 - R) (2 * R + 1))
    (ι₂ := linePair ((x : ℤ) + 1 + d - R) (2 * R + 1))
    (Interface.linePair_ne (.inl (by push_cast; omega)))
    (fun ξ ↦ n ≤ size (interval (2 * R + 1)) (openBonds ξ) (center R))
    fun ξ ↦ n ≤ size (interval (2 * R + 1)) (openBonds ξ) (center R)
  refine Eq.trans h ?_
  rw [sq]
  exact congrArg₂ (· * ·) (real_rich K R n _) (real_rich K R n _)

theorem real_richPair_inter (K : ℕ → ℝ≥0) {R d x y : ℕ} (hd : M ≤ d) (hx : R ≤ x)
    (hx' : x + R < M) (hy : R ≤ y) (hy' : y + R < M) (hxy : x + 2 * R < y ∨ y + 2 * R < x)
    (n : ℕ) : (lineLaw K).real (RichPair R n d x ∩ RichPair R n d y) =
      ((lineLaw K).real (Rich R n 0) ^ 2) ^ 2 := by
  have h := Interface.lineLaw_inter K (ι₁ := windows R d x) (ι₂ := windows R d y)
    (fun e e' ↦ by
      rcases e with e | e <;> rcases e' with e' | e' <;>
        exact Interface.linePair_ne (by push_cast; omega) e e')
    (BothLarge R n) (BothLarge R n)
  refine Eq.trans h ?_
  rw [sq ((lineLaw K).real (Rich R n 0) ^ 2)]
  exact congrArg₂ (· * ·) (real_richPair K (by omega) n x) (real_richPair K (by omega) n y)

namespace Base

variable (B : Base) {S : ℕ}

/-- The marked points that are rich in both blocks. -/
def both (S d : ℕ) (ω : Config 1) : Finset ℕ :=
  (B.pts S).filter fun x : ℕ ↦ ω ∈ RichPair B.R B.n d x

/-- Few marked points are rich in both blocks. -/
theorem real_few_le (K : ℕ → ℝ≥0) (hS : B.s ≤ S) (hd : 2 ^ S ≤ d) {p : ℝ}
    (hp : p = (lineLaw K).real (Rich B.R B.n 0) ^ 2) (hp₀ : 0 < p) :
    (lineLaw K).real {ω | (#(B.both S d ω) : ℝ) ≤ p / 2 * #(B.pts S)} ≤
      4 * (4 * B.R + 1) / (p ^ 2 * #(B.pts S)) := by
  have hm : (0 : ℝ) < #(B.pts S) := Nat.cast_pos.mpr (B.card_pts_pos hS)
  have hW : 2 * B.R + 1 ≤ d := B.window_lt.trans ((Nat.pow_le_pow_right two_pos hS).trans hd)
  have hY (x : ℕ) := measurableSet_richPair B.R B.n d x
  have h₁ (x : ℕ) : (lineLaw K).real (RichPair B.R B.n d x) = p := by
    rw [real_richPair K hW, hp]
  obtain ⟨Y, hYc⟩ : ∃ Y : ℕ → Set (Config 1), ∀ x, Y x = (RichPair B.R B.n d x)ᶜ :=
    ⟨_, fun _ ↦ rfl⟩
  have key := Interface.card_events_le (μ := lineLaw K) (B.pts S) (Y := Y)
    (fun x ↦ by rw [hYc]; exact (hY x).compl) (p := 1 - p)
    (fun x _ ↦ by rw [hYc, probReal_compl_eq_one_sub (hY x), h₁]) (C := 4 * B.R + 1)
    (fun x hx ↦ ?_) (t := p / 2 * #(B.pts S)) (by positivity)
  · have hc (ω : Config 1) : #(B.both S d ω) + #((B.pts S).filter fun x ↦ ω ∈ Y x) =
        #(B.pts S) := by
      rw [← card_filter_add_card_filter_not (s := B.pts S) fun x ↦ ω ∈ RichPair B.R B.n d x]
      exact congrArg _ (congrArg card (filter_congr fun x _ ↦ by rw [hYc, Set.mem_compl_iff]))
    refine (measureReal_mono fun ω hω ↦ ?_).trans (key.trans_eq ?_)
    · have h := congrArg (Nat.cast (R := ℝ)) (hc ω)
      push_cast at h
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    · push_cast
      field_simp
      norm_num
  · refine (card_le_card (t := Icc (x - 2 * B.R) (x + 2 * B.R)) fun y hy ↦ ?_).trans
      (by rw [Nat.card_Icc]; omega)
    obtain ⟨hy, hne⟩ := mem_filter.mp hy
    rw [mem_Icc]
    by_contra hfar
    refine hne ?_
    have hwx := B.window_mem hS hx
    have hwy := B.window_mem hS hy
    have h₂ := real_richPair_inter K hd hwx.1 hwx.2 hwy.1 hwy.2 (by omega) B.n
    rw [← hp] at h₂
    have h₃ := measureReal_union_add_inter (μ := lineLaw K) (s := RichPair B.R B.n d x) (hY y)
    rw [h₂, h₁, h₁] at h₃
    rw [hYc, hYc, ← Set.compl_union, probReal_compl_eq_one_sub ((hY x).union (hY y))]
    linarith

/-! ### Two good blocks -/

/-- Both blocks have loss at most `δ m`, and no pair at distance `d` joins their best clusters. -/
def Apart (S d : ℕ) (δ : ℝ) : Set (Config 1) :=
  {ω | (B.loss S ω : ℝ) ≤ δ * #(B.pts S) ∧ (B.loss S (seenFrom d ω) : ℝ) ≤ δ * #(B.pts S) ∧
    ∀ x, Joined (2 ^ S) ω (B.top S ω) x →
      Joined (2 ^ S) (seenFrom d ω) (B.top S (seenFrom d ω)) x → ω (bond d x) = false}

/-- The marked points that are rich in both blocks and lie in both best clusters. -/
def core (S d : ℕ) (ω : Config 1) : Finset ℕ :=
  (B.pts S).filter fun x : ℕ ↦ (ω ∈ Rich B.R B.n (x + 1) ∧ seenFrom d ω ∈ Rich B.R B.n (x + 1)) ∧
    Joined (2 ^ S) ω (B.top S ω) x ∧ Joined (2 ^ S) (seenFrom d ω) (B.top S (seenFrom d ω)) x

theorem local_joined_top (hS : B.s ≤ S) (x : ℕ) :
    Local (2 ^ S) fun ω ↦ Joined (2 ^ S) ω (B.top S ω) x := fun ω ω' h ↦ by
  simp only [Joined, h, B.local_top hS ω ω' h]

theorem core_congr (hS : B.s ≤ S) (h₁ : see 1 (2 ^ S) ω = see 1 (2 ^ S) ω')
    (h₂ : see 1 (2 ^ S) (seenFrom d ω) = see 1 (2 ^ S) (seenFrom d ω')) :
    B.core S d ω = B.core S d ω' := by
  refine filter_congr fun x hx ↦ ?_
  have hw := B.window_mem hS hx
  exact and_congr (and_congr (iff_of_eq (local_rich hw.1 hw.2 _ _ h₁))
    (iff_of_eq (local_rich hw.1 hw.2 _ _ h₂)))
    (and_congr (iff_of_eq (B.local_joined_top hS x _ _ h₁))
      (iff_of_eq (B.local_joined_top hS x _ _ h₂)))

theorem local_core (hS : B.s ≤ S) : Local (d + 2 ^ S) (B.core S d) := fun ω ω' h ↦
  B.core_congr hS (Local.mono (f := see 1 (2 ^ S)) (fun _ _ h ↦ h) (by omega) ω ω' h)
    (Local.shift (f := see 1 (2 ^ S)) (fun _ _ h ↦ h) le_rfl ω ω' h)

theorem card_both_le (S d : ℕ) (ω : Config 1) :
    #(B.both S d ω) ≤ #(B.core S d ω) + B.loss S ω + B.loss S (seenFrom d ω) := by
  let L (ω : Config 1) : Finset ℕ := (B.pts S).filter fun x : ℕ ↦
    ω ∈ Rich B.R B.n (x + 1) ∧ ¬Joined (2 ^ S) ω (B.top S ω) x
  have hL (ω : Config 1) : #(L ω) = B.loss S ω := (B.top_spec S ω).2
  have hsub : B.both S d ω ⊆ B.core S d ω ∪ L ω ∪ L (seenFrom d ω) := fun x hx ↦ by
    obtain ⟨hp, h₁, h₂⟩ := mem_filter.mp hx
    rw [← seenFrom_mem_rich] at h₂
    by_cases h₃ : Joined (2 ^ S) ω (B.top S ω) x
    · by_cases h₄ : Joined (2 ^ S) (seenFrom d ω) (B.top S (seenFrom d ω)) x
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, ⟨h₁, h₂⟩, h₃, h₄⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, h₂, h₄⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h₁, h₃⟩))
  rw [← hL, ← hL]
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

theorem measurableSet_core (hS : B.s ≤ S) (hd : 0 < d) (b : ℝ) : MeasurableSet
    {ω | b ≤ #(B.core S d ω) ∧ ∀ x ∈ B.core S d ω, ω (bond d x) = false} := by
  refine Local.measurableSet (M := d + 2 ^ S) fun ω ω' h ↦ ?_
  have hc := B.local_core hS ω ω' h
  rw [hc]
  refine propext (and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_)
  have hx' := (B.mem_pts.mp (mem_filter.mp hx).1).1
  exact iff_of_eq (local_bond hd (by omega) false ω ω' h)

/-- **Joining two good blocks.** If the marked points are rich with probability `ϑ` and `p = ϑ²`,
then two blocks at distance `d` have losses at most `p m / 16` and are not joined with probability
at most `4 (4 R + 1) / (p² m) + exp (-K d p m / 4)`, where `m` is the number of marked points. -/
theorem real_apart_le (K : ℕ → ℝ≥0) (hS : B.s ≤ S) (hd : 2 ^ S ≤ d) {p : ℝ}
    (hp : p = (lineLaw K).real (Rich B.R B.n 0) ^ 2) (hp₀ : 0 < p) :
    (lineLaw K).real (B.Apart S d (p / 16)) ≤ 4 * (4 * B.R + 1) / (p ^ 2 * #(B.pts S)) +
      Real.exp (-(K d * (p / 4 * #(B.pts S)))) := by
  have hd₀ : 0 < d := (by positivity : 0 < 2 ^ S).trans_le hd
  have hm : (0 : ℝ) < #(B.pts S) := Nat.cast_pos.mpr (B.card_pts_pos hS)
  have h₁ := B.real_few_le K hS hd hp hp₀
  have h₂ := real_closed_le K hd (A := B.core S d) (b := p / 4 * #(B.pts S))
    (fun w η ↦ B.core_congr hS (see_splice le_rfl 1 w η)
      (by rw [see_seenFrom, see_seenFrom, see_splice le_rfl])) (B.measurableSet_core hS hd₀ _)
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  obtain ⟨hl, hl', hj⟩ := hω
  by_cases hf : (#(B.both S d ω) : ℝ) ≤ p / 2 * #(B.pts S)
  · exact .inl hf
  · refine .inr ⟨?_, fun x hx ↦ ?_⟩
    · have h := (Nat.cast_le (α := ℝ)).mpr (B.card_both_le S d ω)
      push_cast at h
      have : 0 < p * #(B.pts S) := by positivity
      linarith [not_le.mp hf]
    · obtain ⟨-, -, h₃, h₄⟩ := mem_filter.mp hx
      exact hj x h₃ h₄

end Base
end StatMech.Excess.Renorm
