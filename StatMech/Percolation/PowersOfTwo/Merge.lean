module

public import StatMech.Percolation.PowersOfTwo.Overlap
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# From one level to the next

A block of `2^(S + r)` points consists of `2^r` blocks of `2^S` points. The part with number `v` is
compared with the parts `v + 2^i`. If at most one part is bad and the best clusters of all good
parts `v` and `v + 2^i` are joined, then all good parts are joined. So the loss of the large block
is at most the sum of the losses of its parts, and one more part if there is a bad one.

* `loss_add_le`: this statement for one configuration.
* `mean_add_le`, `tail_add_le`: the resulting recursion for the mean loss and for the probability of
  a large loss.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
namespace StatMech.Excess.Renorm
open TwoClusters (seenFrom)

variable {ω : Config 1}

/-- If at most one number in `{c, …, c + 2^r - 1}` is bad, then steps from `v` to `v + 2^i` between
good numbers connect all good ones. -/
theorem related_of_steps {G : ℕ → Prop} {E : ℕ → ℕ → Prop} (hsymm : ∀ u v, E u v → E v u)
    (htrans : ∀ u v w, E u v → E v w → E u w) (hrefl : ∀ v, G v → E v v) : ∀ (r c : ℕ),
    (∀ v, c ≤ v → ∀ i < r, v + 2 ^ i < c + 2 ^ r → G v → G (v + 2 ^ i) → E v (v + 2 ^ i)) →
    (∀ u v, c ≤ u → u < c + 2 ^ r → c ≤ v → v < c + 2 ^ r → ¬G u → ¬G v → u = v) →
    ∀ u v, c ≤ u → u < c + 2 ^ r → c ≤ v → v < c + 2 ^ r → G u → G v → E u v
  | 0, c, _, _, u, v, h₁, h₂, h₃, h₄, hu, _ => by
    obtain rfl : u = v := by
      rw [pow_zero] at h₂ h₄
      omega
    exact hrefl u hu
  | r + 1, c, hs, hb, u, v, h₁, h₂, h₃, h₄, hu, hv => by
    have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    rw [hp] at hs hb h₂ h₄
    have left := related_of_steps hsymm htrans hrefl r c
      (fun v h i hi hv ↦ hs v h i (by omega) (by omega))
      fun u v h₁ h₂ h₃ h₄ ↦ hb u v h₁ (by omega) h₃ (by omega)
    have right := related_of_steps hsymm htrans hrefl r (c + 2 ^ r)
      (fun v h i hi hv ↦ hs v (by omega) i (by omega) (by omega))
      fun u v h₁ h₂ h₃ h₄ ↦ hb u v (by omega) (by omega) (by omega) (by omega)
    have cross (u v : ℕ) (h₁ : c ≤ u) (h₂ : u < c + 2 ^ r) (h₃ : c + 2 ^ r ≤ v)
        (h₄ : v < c + (2 ^ r + 2 ^ r)) (hu : G u) (hv : G v) : E u v := by
      obtain ⟨w, hw₁, hw₂, hw, hw'⟩ : ∃ w, c ≤ w ∧ w < c + 2 ^ r ∧ G w ∧ G (w + 2 ^ r) := by
        by_contra! hno
        have hu' := hno u h₁ h₂ hu
        have hv' : ¬G (v - 2 ^ r) := fun h ↦ hno _ (by omega) (by omega) h
          (by rwa [Nat.sub_add_cancel (by omega)])
        have := hb (u + 2 ^ r) (v - 2 ^ r) (by omega) (by omega) (by omega) (by omega) hu' hv'
        omega
      exact htrans _ _ _ (left u w h₁ h₂ hw₁ hw₂ hu hw) (htrans _ _ _
        (hs w hw₁ r (Nat.lt_succ_self r) (by omega) hw hw')
        (right _ v (by omega) (by omega) h₃ (by omega) hw' hv))
    rcases lt_or_ge u (c + 2 ^ r) with hu' | hu' <;> rcases lt_or_ge v (c + 2 ^ r) with hv' | hv'
    · exact left u v h₁ hu' h₃ hv' hu hv
    · exact cross u v h₁ hu' hv' h₄ hu hv
    · exact hsymm _ _ (cross v u h₃ hv' hu' h₂ hv hu)
    · exact right u v hu' (by omega) hv' (by omega) hu hv

theorem seenFrom_bond (c d x : ℕ) (ω : Config 1) :
    seenFrom c ω (bond d x) = ω (bond d (x + c)) := by
  simp only [seenFrom, bond, Sym2.map_mk]
  refine congrArg ω (congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_) <;>
  · funext i
    simp only [point, Pi.add_apply]
    push_cast
    ring

/-- Probabilities seen from `c`, also for sets that are not known to be measurable. -/
theorem real_seenFrom_le (K : ℕ → ℝ≥0) (c : ℕ) (A : Set (Config 1)) :
    (lineLaw K).real {ω | seenFrom c ω ∈ A} ≤ (lineLaw K).real A := by
  have h := real_seenFrom K c (measurableSet_toMeasurable (lineLaw K) A)
  rw [measureReal_def, measureReal_def, measure_toMeasurable] at h
  rw [measureReal_def (s := A), ← h]
  exact measureReal_mono fun ω hω ↦ subset_toMeasurable _ _ hω

namespace Base

variable (B : Base) {S r : ℕ} {δ : ℝ}

theorem part_le {v : ℕ} (hv : v < 2 ^ r) : v * 2 ^ S + 2 ^ S ≤ 2 ^ (S + r) := by
  have := Nat.mul_le_mul_right (2 ^ S) hv
  rwa [Nat.succ_mul, ← pow_add, add_comm r] at this

/-- **Merging the parts of a block.** Let at most one part be bad, and let the best clusters of the
good parts `v` and `v + 2^i` be joined for all `v` and `i`. Then the loss of the block is at most
the sum of the losses of its parts and of the number of marked points in the bad part. -/
theorem loss_add_le (hS : B.s ≤ S) {G : ℕ → Prop} (hG : ∀ v, G v → v < 2 ^ r)
    (h₁ : ∀ u v, u < 2 ^ r → v < 2 ^ r → ¬G u → ¬G v → u = v)
    (h₂ : ∀ v, ∀ i < r, G v → G (v + 2 ^ i) →
      ∃ x, Joined (2 ^ S) (seenFrom (v * 2 ^ S) ω) (B.top S (seenFrom (v * 2 ^ S) ω)) x ∧
        Joined (2 ^ S) (seenFrom ((v + 2 ^ i) * 2 ^ S) ω)
          (B.top S (seenFrom ((v + 2 ^ i) * 2 ^ S) ω)) x ∧
        seenFrom (v * 2 ^ S) ω (bond (2 ^ i * 2 ^ S) x) = true) :
    B.loss (S + r) ω ≤ ∑ v ∈ range (2 ^ r), B.loss S (seenFrom (v * 2 ^ S) ω) +
      #((range (2 ^ r)).filter fun v ↦ ¬G v) * #(B.pts S) := by
  by_cases hex : ∃ v, G v
  swap
  · have hall : (range (2 ^ r)).filter (fun v ↦ ¬G v) = range (2 ^ r) :=
      filter_true_of_mem fun v _ hv ↦ hex ⟨v, hv⟩
    rw [hall, card_range, ← B.card_pts_add hS]
    exact (B.loss_le_card _ _).trans (Nat.le_add_left _ _)
  obtain ⟨v₀, hv₀⟩ := hex
  let T (v : ℕ) : ℕ := B.top S (seenFrom (v * 2 ^ S) ω)
  have hT (v : ℕ) : T v < 2 ^ S := (B.top_spec S _).1
  let E (u v : ℕ) : Prop := Joined (2 ^ (S + r)) ω (T u + u * 2 ^ S) (T v + v * 2 ^ S)
  have hE (v : ℕ) (hv : G v) : E v₀ v := by
    refine related_of_steps (G := G) (E := E) (fun _ _ h ↦ h.symm) (fun _ _ _ h h' ↦ h.trans h')
      (fun v hv ↦ Joined.refl ?_) r 0 (fun v _ i hi hlt hv hv' ↦ ?_)
      (fun u v _ hu _ hv ↦ h₁ u v (by omega) (by omega)) v₀ v (Nat.zero_le _)
      (by have := hG _ hv₀; omega) (Nat.zero_le _) (by have := hG _ hv; omega) hv₀ hv
    · have := part_le (S := S) (hG v hv)
      have := hT v
      omega
    · obtain ⟨x, hx, hx', hb⟩ := h₂ v i hi hv hv'
      have hd : 0 < 2 ^ i * 2 ^ S := by positivity
      have hle := part_le (S := S) (hG _ hv')
      have hxlt := hx'.2.1
      have he : (v + 2 ^ i) * 2 ^ S = v * 2 ^ S + 2 ^ i * 2 ^ S := by ring
      rw [seenFrom_bond] at hb
      have hj : Joined (2 ^ (S + r)) ω (x + v * 2 ^ S) (x + v * 2 ^ S + 2 ^ i * 2 ^ S) :=
        joined_of_open (Nat.lt_add_of_pos_right hd) (by omega) hb
      rw [add_assoc x, ← he] at hj
      exact ((hx.shift (part_le (hG v hv))).trans hj).trans (hx'.shift hle).symm
  have ht : T v₀ + v₀ * 2 ^ S < 2 ^ (S + r) := by
    have := part_le (S := S) (hG v₀ hv₀)
    have := hT v₀
    omega
  let P (y : ℕ) : Prop := ω ∈ Rich B.R B.n ((y : ℤ) + 1) ∧
    ¬Joined (2 ^ (S + r)) ω (T v₀ + v₀ * 2 ^ S) y
  have hsub : (B.pts (S + r)).filter P ⊆ (range (2 ^ r)).biUnion fun v ↦
      ((B.pts S).filter fun x ↦ P (x + v * 2 ^ S)).image (· + v * 2 ^ S) := fun y hy ↦ by
    obtain ⟨hy, hP⟩ := mem_filter.mp hy
    rw [B.pts_add hS] at hy
    obtain ⟨⟨v, x⟩, hvx, rfl⟩ := mem_image.mp hy
    obtain ⟨hv, hx⟩ := mem_product.mp hvx
    exact mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hP⟩, rfl⟩⟩
  have hpart (v : ℕ) : #((B.pts S).filter fun x ↦ P (x + v * 2 ^ S)) ≤
      B.loss S (seenFrom (v * 2 ^ S) ω) + if ¬G v then #(B.pts S) else 0 := by
    by_cases hv : G v
    · rw [ite_eq_right (not_not.mpr hv), add_zero,
        ← (B.top_spec S (seenFrom (v * 2 ^ S) ω)).2]
      refine card_le_card fun x hx ↦ ?_
      obtain ⟨hx, hR, hj⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hx, ?_, fun h ↦ hj ((hE v hv).trans (h.shift (part_le (hG v hv))))⟩
      rw [seenFrom_mem_rich]
      convert hR using 2
      push_cast
      ring
    · rw [ite_eq_left hv]
      exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
  calc B.loss (S + r) ω ≤ #((B.pts (S + r)).filter P) := B.loss_le ht ω
    _ ≤ ∑ v ∈ range (2 ^ r), #((B.pts S).filter fun x ↦ P (x + v * 2 ^ S)) :=
        (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun v _ ↦ card_image_le))
    _ ≤ ∑ v ∈ range (2 ^ r), (B.loss S (seenFrom (v * 2 ^ S) ω) +
          if ¬G v then #(B.pts S) else 0) := sum_le_sum fun v _ ↦ hpart v
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]

/-! ### The events that spoil a level -/

/-- The part `v` has a loss larger than `δ m`. -/
def Bad (S : ℕ) (δ : ℝ) (v : ℕ) : Set (Config 1) :=
  {ω | δ * #(B.pts S) < B.loss S (seenFrom (v * 2 ^ S) ω)}

/-- Two parts are bad, or two good parts at distance `2^i` are not joined. -/
def Spoiled (S r : ℕ) (δ : ℝ) : Set (Config 1) :=
  (⋃ p ∈ (range (2 ^ r)).offDiag, B.Bad S δ p.1 ∩ B.Bad S δ p.2) ∪
    ⋃ v ∈ range (2 ^ r), ⋃ i ∈ range r, {ω | seenFrom (v * 2 ^ S) ω ∈ B.Apart S (2 ^ i * 2 ^ S) δ}

theorem loss_add_le_of_not_spoiled (hS : B.s ≤ S) (hω : ω ∉ B.Spoiled S r δ) :
    B.loss (S + r) ω ≤ ∑ v ∈ range (2 ^ r), B.loss S (seenFrom (v * 2 ^ S) ω) +
        #((range (2 ^ r)).filter fun v ↦ ω ∈ B.Bad S δ v) * #(B.pts S) ∧
      #((range (2 ^ r)).filter fun v ↦ ω ∈ B.Bad S δ v) ≤ 1 := by
  simp only [Spoiled, Set.mem_union, Set.mem_iUnion, not_or, not_exists, mem_offDiag, mem_range,
    Prod.forall, Set.mem_ofPred_eq] at hω
  obtain ⟨h₁, h₂⟩ := hω
  have h₃ (u v : ℕ) (hu : u < 2 ^ r) (hv : v < 2 ^ r) (hu' : ω ∈ B.Bad S δ u)
      (hv' : ω ∈ B.Bad S δ v) : u = v := by
    by_contra hne
    exact h₁ u v ⟨hu, hv, hne⟩ ⟨hu', hv'⟩
  constructor
  · refine (B.loss_add_le hS (G := fun v ↦ v < 2 ^ r ∧ ω ∉ B.Bad S δ v) (fun v h ↦ h.1)
      (fun u v hu hv hu' hv' ↦ h₃ u v hu hv (not_not.mp fun h ↦ hu' ⟨hu, h⟩)
        (not_not.mp fun h ↦ hv' ⟨hv, h⟩)) fun v i hi hv hv' ↦ ?_).trans_eq ?_
    · by_contra hno
      refine h₂ v hv.1 i hi ⟨not_lt.mp hv.2, ?_, fun x hx hx' ↦ ?_⟩
      · have : (B.loss S (seenFrom ((v + 2 ^ i) * 2 ^ S) ω) : ℝ) ≤ δ * #(B.pts S) :=
          not_lt.mp hv'.2
        rwa [seenFrom_seenFrom, ← add_mul, add_comm (2 ^ i)]
      · rw [seenFrom_seenFrom, ← add_mul, add_comm (2 ^ i)] at hx'
        exact Bool.eq_false_of_not_eq_true fun h ↦ hno ⟨x, hx, hx', h⟩
    · congr 3
      ext v
      simp only [mem_filter, mem_range]
      exact and_congr_right fun hv ↦ ⟨fun h ↦ not_not.mp fun h' ↦ h ⟨hv, h'⟩, fun h h' ↦ h'.2 h⟩
  · refine card_le_one.mpr fun u hu v hv ↦ ?_
    obtain ⟨hu, hu'⟩ := mem_filter.mp hu
    obtain ⟨hv, hv'⟩ := mem_filter.mp hv
    exact h₃ u v (mem_range.mp hu) (mem_range.mp hv) hu' hv'

/-! ### Mean and tail of the loss -/

/-- The probability that the loss exceeds `δ m`. -/
def tail (K : ℕ → ℝ≥0) (S : ℕ) (δ : ℝ) : ℝ :=
  (lineLaw K).real {ω | δ * #(B.pts S) < B.loss S ω}

/-- The loss as a proportion of the marked points. -/
def share (S : ℕ) (ω : Config 1) : ℝ := B.loss S ω / #(B.pts S)

/-- The mean loss as a proportion of the marked points. -/
def mean (K : ℕ → ℝ≥0) (S : ℕ) : ℝ := ∫ ω, B.share S ω ∂lineLaw K

theorem share_mem_Icc (S : ℕ) (ω : Config 1) : B.share S ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold share; positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (B.loss_le_card S ω))
    (Nat.cast_nonneg _)⟩

theorem local_share (hS : B.s ≤ S) : Local (2 ^ S) (B.share S) := fun ω ω' h ↦ by
  rw [share, B.local_loss hS ω ω' h, share]

theorem integrable_share (K : ℕ → ℝ≥0) (hS : B.s ≤ S) (c : ℕ) :
    Integrable (fun ω ↦ B.share S (seenFrom c ω)) (lineLaw K) :=
  .of_bound ((B.local_share hS).measurable.comp (measurable_seenFrom c)).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (B.share_mem_Icc S _).1]
      exact (B.share_mem_Icc S _).2)

theorem local_exceeds (hS : B.s ≤ S) (δ : ℝ) :
    Local (2 ^ S) fun ω ↦ δ * #(B.pts S) < B.loss S ω := fun ω ω' h ↦ by
  simp only [B.local_loss hS ω ω' h]

theorem measurableSet_bad (hS : B.s ≤ S) (δ : ℝ) (v : ℕ) : MeasurableSet (B.Bad S δ v) :=
  measurable_seenFrom _ (B.local_exceeds hS δ).measurableSet

theorem real_bad (K : ℕ → ℝ≥0) (hS : B.s ≤ S) (δ : ℝ) (v : ℕ) :
    (lineLaw K).real (B.Bad S δ v) = B.tail K S δ :=
  real_seenFrom K _ (B.local_exceeds hS δ).measurableSet

theorem real_bad_inter (K : ℕ → ℝ≥0) (hS : B.s ≤ S) (δ : ℝ) {u v : ℕ} (huv : u ≠ v) :
    (lineLaw K).real (B.Bad S δ u ∩ B.Bad S δ v) = B.tail K S δ ^ 2 := by
  have h := ((B.local_loss hS).iIndepFun K).indepFun huv
  have h' := h.measure_inter_preimage_eq_mul {l | δ * #(B.pts S) < l} {l | δ * #(B.pts S) < l}
    (.of_discrete) (.of_discrete)
  rw [sq]
  nth_rw 1 [← B.real_bad K hS δ u]
  rw [← B.real_bad K hS δ v, measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h'

theorem tail_nonneg (K : ℕ → ℝ≥0) (S : ℕ) (δ : ℝ) : 0 ≤ B.tail K S δ := measureReal_nonneg

/-- The probability that a level is spoiled. -/
theorem real_spoiled_le (K : ℕ → ℝ≥0) (hS : B.s ≤ S) (r : ℕ) (δ : ℝ) {ε : ℝ}
    (hε : ∀ i < r, (lineLaw K).real (B.Apart S (2 ^ i * 2 ^ S) δ) ≤ ε) :
    (lineLaw K).real (B.Spoiled S r δ) ≤ (2 ^ r) ^ 2 * B.tail K S δ ^ 2 + 2 ^ r * (r * ε) := by
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun p hp ↦
      (B.real_bad_inter K hS δ (mem_offDiag.mp hp).2.2).le).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : #(range (2 ^ r)).offDiag ≤ (2 ^ r) ^ 2 := by
      rw [offDiag_card, card_range, sq]
      exact Nat.sub_le _ _
    exact_mod_cast this
  · refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun v _ ↦
      (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i hi ↦
        (real_seenFrom_le K _ _).trans (hε i (mem_range.mp hi)))).trans_eq ?_)
    simp

theorem mean_add_le (K : ℕ → ℝ≥0) (hS : B.s ≤ S) (r : ℕ) (δ : ℝ) :
    B.mean K (S + r) ≤ B.mean K S + B.tail K S δ + (lineLaw K).real (B.Spoiled S r δ) := by
  have hm : (0 : ℝ) < #(B.pts S) := Nat.cast_pos.mpr (B.card_pts_pos hS)
  have hc : (#(B.pts (S + r)) : ℝ) = 2 ^ r * #(B.pts S) := by
    rw [B.card_pts_add hS]
    push_cast
    rfl
  set A := toMeasurable (lineLaw K) (B.Spoiled S r δ)
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hpt (ω : Config 1) : B.share (S + r) ω ≤ (2 ^ r : ℝ)⁻¹ * ∑ v ∈ range (2 ^ r),
      (B.share S (seenFrom (v * 2 ^ S) ω) + (B.Bad S δ v).indicator 1 ω) + A.indicator 1 ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      refine (B.share_mem_Icc _ ω).2.trans (le_add_of_nonneg_left ?_)
      exact mul_nonneg (by positivity) (sum_nonneg fun v _ ↦ add_nonneg (B.share_mem_Icc S _).1
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    · rw [Set.indicator_of_notMem hω, add_zero]
      have h := (B.loss_add_le_of_not_spoiled hS fun h ↦ hω (subset_toMeasurable _ _ h)).1
      have h' := (Nat.cast_le (α := ℝ)).mpr h
      push_cast at h'
      have hsum : ∑ v ∈ range (2 ^ r), (B.Bad S δ v).indicator (1 : Config 1 → ℝ) ω =
          #((range (2 ^ r)).filter fun v ↦ ω ∈ B.Bad S δ v) := by
        simp only [Set.indicator_apply, Pi.one_apply, sum_boole]
      rw [sum_add_distrib, hsum]
      simp only [share]
      rw [← sum_div, hc, div_le_iff₀ (by positivity)]
      refine h'.trans_eq ?_
      field_simp
  have hi₁ (v : ℕ) : Integrable (fun ω ↦ (B.Bad S δ v).indicator (1 : Config 1 → ℝ) ω)
      (lineLaw K) := (integrable_const (1 : ℝ)).indicator (B.measurableSet_bad hS δ v)
  have hi₂ : Integrable (fun ω ↦ A.indicator (1 : Config 1 → ℝ) ω) (lineLaw K) :=
    (integrable_const (1 : ℝ)).indicator hA
  have hi₄ (v : ℕ) : Integrable (fun ω ↦ B.share S (seenFrom (v * 2 ^ S) ω) +
      (B.Bad S δ v).indicator (1 : Config 1 → ℝ) ω) (lineLaw K) :=
    (B.integrable_share K hS _).add (hi₁ v)
  have hi₃ : Integrable (fun ω ↦ (2 ^ r : ℝ)⁻¹ * ∑ v ∈ range (2 ^ r),
      (B.share S (seenFrom (v * 2 ^ S) ω) + (B.Bad S δ v).indicator 1 ω)) (lineLaw K) :=
    (integrable_finsetSum _ fun v _ ↦ hi₄ v).const_mul _
  have hi₀ : Integrable (B.share (S + r)) (lineLaw K) := by
    simpa only [seenFrom_zero] using B.integrable_share K (hS.trans (Nat.le_add_right S r)) 0
  refine (integral_mono hi₀ (hi₃.add hi₂) hpt).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi₃ hi₂, integral_indicator_one hA, integral_const_mul,
    integral_finsetSum _ fun v _ ↦ hi₄ v]
  have hterm (v : ℕ) : ∫ ω, B.share S (seenFrom (v * 2 ^ S) ω) +
      (B.Bad S δ v).indicator (1 : Config 1 → ℝ) ω ∂lineLaw K = B.mean K S + B.tail K S δ := by
    rw [integral_add (B.integrable_share K hS _) (hi₁ v),
      integral_indicator_one (B.measurableSet_bad hS δ v), B.real_bad K hS,
      integral_seenFrom K _ (B.local_share hS).measurable, mean]
  simp only [hterm, sum_const, card_range, nsmul_eq_mul]
  have : (lineLaw K).real A = (lineLaw K).real (B.Spoiled S r δ) := by
    rw [measureReal_def, measureReal_def, measure_toMeasurable]
  rw [this]
  push_cast
  field_simp

/-- Chernoff's bound for the sum of the losses of the parts. -/
theorem real_sum_share_le (K : ℕ → ℝ≥0) (hS : B.s ≤ S) (r : ℕ) (hm : B.mean K S ≤ δ / 4) :
    (lineLaw K).real {ω | δ / 2 * 2 ^ r ≤ ∑ v ∈ range (2 ^ r), B.share S (seenFrom (v * 2 ^ S) ω)} ≤
      Real.exp (-(δ / 16 * 2 ^ r)) := by
  let X (v : ℕ) (ω : Config 1) : ℝ := B.share S (seenFrom (v * 2 ^ S) ω)
  have hX (v : ℕ) : Measurable (X v) :=
    (B.local_share hS).measurable.comp (measurable_seenFrom _)
  have hind : iIndepFun X (lineLaw K) := (B.local_share hS).iIndepFun K
  have hsum : Measurable fun ω ↦ (∑ v ∈ range (2 ^ r), X v) ω := by
    simp only [Finset.sum_apply]
    exact Finset.measurable_sum _ fun v _ ↦ hX v
  have hbound (ω : Config 1) : (∑ v ∈ range (2 ^ r), X v) ω ≤ 2 ^ r := by
    rw [Finset.sum_apply]
    refine (sum_le_sum fun v _ ↦ (B.share_mem_Icc S _).2).trans_eq ?_
    simp
  have h₁ := measure_ge_le_exp_mul_mgf (μ := lineLaw K) (X := ∑ v ∈ range (2 ^ r), X v) (t := 1)
    (δ / 2 * 2 ^ r) zero_le_one (.of_bound (by fun_prop) (Real.exp (2 ^ r))
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
        exact Real.exp_le_exp.mpr (hbound ω)))
  have hmgf (v : ℕ) : mgf (X v) (lineLaw K) 1 ≤ Real.exp (7 / 4 * B.mean K S) := by
    have hpt (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : Real.exp x ≤ 1 + 7 / 4 * x := by
      have h := convexOn_exp.2 (Set.mem_univ 1) (Set.mem_univ 0) hx.1 (sub_nonneg.mpr hx.2)
        (by ring)
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at h
      nlinarith [Real.exp_one_lt_d9, hx.1]
    have hi := B.integrable_share K hS (v * 2 ^ S)
    have he : Integrable (fun ω ↦ Real.exp (1 * X v ω)) (lineLaw K) :=
      .of_bound (by fun_prop) (Real.exp 1) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
        exact Real.exp_le_exp.mpr (B.share_mem_Icc S _).2)
    refine (integral_mono he ((integrable_const 1).add (hi.const_mul (7 / 4))) fun ω ↦ ?_).trans ?_
    · simp only [one_mul, Pi.add_apply]
      exact hpt _ (B.share_mem_Icc S _)
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const 1) (hi.const_mul _), integral_const_mul,
        integral_seenFrom K _ (B.local_share hS).measurable]
      simp only [integral_const, probReal_univ, one_smul]
      have := Real.add_one_le_exp (7 / 4 * B.mean K S)
      unfold mean at this ⊢
      linarith
  have h₂ : mgf (∑ v ∈ range (2 ^ r), X v) (lineLaw K) 1 ≤
      Real.exp (7 / 4 * B.mean K S) ^ 2 ^ r := by
    rw [hind.mgf_sum hX]
    refine (prod_le_prod₀ (fun v _ ↦ mgf_nonneg) fun v _ ↦ hmgf v).trans_eq ?_
    rw [prod_const, card_range]
  have hset : {ω | δ / 2 * 2 ^ r ≤ ∑ v ∈ range (2 ^ r), B.share S (seenFrom (v * 2 ^ S) ω)} =
      {ω | δ / 2 * 2 ^ r ≤ (∑ v ∈ range (2 ^ r), X v) ω} := by
    simp only [Finset.sum_apply, X]
  rw [hset]
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  have : (0 : ℝ) < 2 ^ r := by positivity
  nlinarith

theorem tail_add_le (K : ℕ → ℝ≥0) (hS : B.s ≤ S) (hr : 2 ≤ δ * 2 ^ r)
    (hm : B.mean K S ≤ δ / 4) : B.tail K (S + r) δ ≤
      (lineLaw K).real (B.Spoiled S r δ) + Real.exp (-(δ / 16 * 2 ^ r)) := by
  have hm₀ : (0 : ℝ) < #(B.pts S) := Nat.cast_pos.mpr (B.card_pts_pos hS)
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (B.real_sum_share_le K hS r hm)))
  by_cases hs : ω ∈ B.Spoiled S r δ
  · exact .inl hs
  refine .inr ?_
  obtain ⟨h₁, h₂⟩ := B.loss_add_le_of_not_spoiled hS hs
  have h₃ := (Nat.cast_le (α := ℝ)).mpr (h₁.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right #(B.pts S) h₂) _))
  have h₄ : δ * #(B.pts (S + r)) < B.loss (S + r) ω := hω
  rw [B.card_pts_add hS] at h₄
  push_cast at h₃ h₄
  simp only [Set.mem_ofPred_eq, share]
  rw [← sum_div, le_div_iff₀ hm₀]
  nlinarith

end Base
end StatMech.Excess.Renorm
