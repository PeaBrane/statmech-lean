module

public import StatMech.RandomCurrent.ExplorationBase
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Adaptive exploration bounds for the fixed-environment argument in §3.

The set of inspected coordinates is fixed by their values and the environment. Completing
the product of likelihood ratios over all remaining coordinates preserves its expectation.
This gives the stopped exponential bound without a prescribed order of exploration. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.RandomCurrent.GGR

variable {E V Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]

private theorem complete_prod (I : Finset E) (μ : E → Weight Ω) (f : E → Ω → ℝ)
    (hf : ∀ i ∈ I, (μ i).expect (f i) = 1) (Q : (E → Ω) → Finset E)
    (hs : ∀ b b', (∀ i, i ∉ I ∨ i ∈ Q b → b' i = b i) → Q b' = Q b)
    (s : Finset E) (hsi : s ⊆ I) :
    (Weight.product μ).expect (fun b ↦ ∏ j ∈ s ∪ Q b, f j (b j)) =
      (Weight.product μ).expect (fun b ↦ ∏ j ∈ Q b, f j (b j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hiI, hsI⟩ := insert_subset_iff.mp hsi
    rw [← ih hsI, ← Weight.resample μ μ i (fun _ _ ↦ rfl)
      (fun b ↦ ∏ j ∈ insert i s ∪ Q b, f j (b j)),
      ← Weight.resample μ μ i (fun _ _ ↦ rfl) (fun b ↦ ∏ j ∈ s ∪ Q b, f j (b j))]
    congr 1
    funext b
    by_cases hu : ∀ y, i ∈ Q (Function.update b i y)
    · congr 1
      funext y
      rw [insert_union, insert_eq_of_mem (mem_union_right s (hu y))]
    push Not at hu
    obtain ⟨y, hy⟩ := hu
    let A := Q (Function.update b i y)
    have hA (z : Ω) : Q (Function.update b i z) = A := by
      apply hs
      intro j hj
      have hji : j ≠ i := by
        rintro rfl
        exact hj.elim (fun hn ↦ hn hiI) (fun hm ↦ hy hm)
      simp [hji]
    have hnot : i ∉ s ∪ A := fun hm ↦ (mem_union.mp hm).elim hi hy
    have hprod (z : Ω) :
        (∏ j ∈ s ∪ A, f j (Function.update b i z j)) = ∏ j ∈ s ∪ A, f j (b j) := by
      refine prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (show j ≠ i from fun h ↦ hnot (h ▸ hj))]
    simp only [hA, insert_union, prod_insert hnot, Function.update_self, hprod,
      Weight.expect_const]
    rw [Weight.expect_prob]
    simp_rw [← mul_assoc]
    rw [← sum_mul, ← Weight.expect_prob, hf i hiI, one_mul]

/-- Optional stopping for products of mean-one factors on a finite family of independent
variables. The exploration may use every coordinate outside the active set `I` for free. -/
theorem stopped_prod (I : Finset E) (μ : E → Weight Ω) (f : E → Ω → ℝ)
    (hf : ∀ i ∈ I, (μ i).expect (f i) = 1) (Q : (E → Ω) → Finset E)
    (hQ : ∀ b, Q b ⊆ I) (hs : ∀ b b', (∀ i, i ∉ I ∨ i ∈ Q b → b' i = b i) → Q b' = Q b) :
    (Weight.product μ).expect (fun b ↦ ∏ j ∈ Q b, f j (b j)) = 1 := by
  rw [← complete_prod I μ f hf Q hs I (Subset.rfl)]
  simp only [union_eq_left.mpr (hQ _)]
  simpa using complete_prod I μ f hf (fun _ ↦ ∅) (fun _ _ _ ↦ rfl) I (Subset.rfl)

open MeasureTheory ProbabilityTheory in
private theorem coin_exp (p : Set.Icc (0 : ℝ) 1) (s : ℝ) :
    (Weight.bernoulli p).expect
      (fun b ↦ exp (s * (p.val - if b then 1 else 0) - s ^ 2 / 8)) ≤ 1 := by
  let X := fun b : Bool ↦ p.val - if b then (1 : ℝ) else 0
  let ν := bernoulliMeasure true false p
  have hb : ∀ᵐ b ∂ν, X b ∈ Set.Icc (p.val - 1) p.val := by
    exact Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [X]
  have hz : ∫ b, X b ∂ν = 0 := by
    rw [integral_bernoulliMeasure]
    simp [X]
    ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite X).aemeasurable hb hz).mgf_le s
  rw [mgf, integral_bernoulliMeasure] at h
  simp only [smul_eq_mul, X, Bool.false_eq_true, ite_false, ite_true, sub_zero,
    sub_sub_cancel, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
    NNReal.coe_one] at h
  rw [Weight.bernoulli_expect]
  simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero, exp_sub, ← mul_div_assoc,
    ← add_div, div_le_iff₀ (exp_pos _), one_mul]
  convert h using 2
  ring

variable (I : Finset E) (p : Set.Icc (0 : ℝ) 1) (μ : E → Weight Bool)
    (hμ : ∀ e ∈ I, μ e = Weight.bernoulli p)

include hμ in
/-- Sharp Hoeffding exponential bound, compensated by the random number of queries. -/
theorem exploration_mgf (Q : (E → Bool) → Finset E) (hQ : ∀ b, Q b ⊆ I)
    (hs : ∀ b b', (∀ e, e ∉ I ∨ e ∈ Q b → b' e = b e) → Q b' = Q b) (s : ℝ) :
    (Weight.product μ).expect
      (fun b ↦ exp (s * delta p.val (Q b) b - (Q b).card * s ^ 2 / 8)) ≤ 1 := by
  let F := fun b : Bool ↦ exp (s * (p.val - if b then 1 else 0) - s ^ 2 / 8)
  let c := 1 - (Weight.bernoulli p).expect F
  have hc : 0 ≤ c := sub_nonneg.mpr (coin_exp p s)
  have hf (e : E) (he : e ∈ I) : (μ e).expect (fun b ↦ F b + c) = 1 := by
    rw [hμ e he, Weight.expect_add _ F (fun _ ↦ c), Weight.expect_const]
    exact add_sub_cancel _ _
  refine le_of_le_of_eq ?_ (stopped_prod I μ (fun _ b ↦ F b + c) hf Q hQ hs)
  apply Weight.expect_mono
  intro b
  refine le_trans ?_ (prod_le_prod₀ (f := fun i ↦ F (b i))
    (fun i _ ↦ (exp_pos _).le) (fun _ _ ↦ le_add_of_nonneg_right hc))
  simp only [F, ← exp_sum, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    sum_boole, delta, bonds]
  apply le_of_eq
  congr 1
  ring

private theorem optimal_tilt {k : ℕ} (hk : 0 < k) {t x : ℝ} (ht : 0 < t)
    (hx : t * √(k : ℝ) ≤ x) :
    1 ≤ exp (-2 * t ^ 2) * exp (4 * t / √(k : ℝ) * x - k * (4 * t / √(k : ℝ)) ^ 2 / 8) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 < √(k : ℝ) := sqrt_pos_of_pos hp
  rw [← exp_add, one_le_exp_iff]
  have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4 * t / √(k : ℝ) by positivity)
  grw [← h]
  rw [div_pow, sq_sqrt hp.le]
  field_simp
  ring_nf; exact le_rfl

include hμ in
/-- The two-sided tail at a specified stopping size. There is no conditioning on that size. -/
theorem exploration_tail (Q : (E → Bool) → Finset E) (hQ : ∀ b, Q b ⊆ I)
    (hs : ∀ b b', (∀ e, e ∉ I ∨ e ∈ Q b → b' e = b e) → Q b' = Q b)
    {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    (Weight.product μ).expect (fun b ↦ if (Q b).card = k ∧
      t * √(k : ℝ) ≤ |delta p.val (Q b) b| then (1 : ℝ) else 0) ≤ 2 * exp (-2 * t ^ 2) := by
  let s := 4 * t / √(k : ℝ)
  let Z := fun a : ℝ ↦ fun b ↦ exp (a * delta p.val (Q b) b - (Q b).card * a ^ 2 / 8)
  calc
    _ ≤ (Weight.product μ).expect (fun b ↦ exp (-2 * t ^ 2) • (Z s b + Z (-s) b)) := by
      apply Weight.expect_mono
      intro b
      simp only [smul_eq_mul, Z, mul_add]
      split
      · rename_i h
        rw [h.1]
        rcases le_abs.mp h.2 with h | h
        · exact (optimal_tilt hk ht h).trans (le_add_of_nonneg_right (by positivity))
        · rw [neg_sq, neg_mul s, ← mul_neg s]
          exact (optimal_tilt hk ht h).trans (le_add_of_nonneg_left (by positivity))
      · positivity
    _ ≤ _ := by
      rw [Weight.expect_smul, Weight.expect_add, smul_eq_mul, mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have h := add_le_add (exploration_mgf I p μ hμ Q hQ hs s)
        (exploration_mgf I p μ hμ Q hQ hs (-s))
      simpa [Z, one_add_one_eq_two] using h

private theorem union_bound {ι α : Type*} [Fintype α] (ν : Weight α) (S : Finset ι)
    (P : ι → α → Prop) [∀ i, DecidablePred (P i)] (B : α → Prop) [DecidablePred B]
    (cover : ∀ x, B x → ∃ i ∈ S, P i x)
    {u : ℝ} (hu : ∀ i ∈ S, ν.expect (fun x ↦ if P i x then (1 : ℝ) else 0) ≤ u) :
    ν.expect (fun x ↦ if B x then (1 : ℝ) else 0) ≤ S.card * u := by
  let f := fun i x ↦ if P i x then (1 : ℝ) else 0
  calc
    _ ≤ ν.expect (fun x ↦ ∑ i ∈ S, f i x) := by
      apply Weight.expect_mono
      intro x
      have hn (i : ι) (_ : i ∈ S) : 0 ≤ f i x := by unfold f; split <;> simp
      split
      · rename_i hx
        obtain ⟨i, hi, hix⟩ := cover x hx
        simpa [f, hix] using single_le_sum hn hi
      · exact sum_nonneg hn
    _ = ∑ i ∈ S, ν.expect (f i) := by
      simp only [Weight.expect_prob, mul_sum]
      exact sum_comm
    _ ≤ _ := by simpa using sum_le_card_nsmul S (fun i ↦ ν.expect (f i)) u hu

include hμ in
/-- Uniform large-deviation estimate in GGR (ii). The variables outside `I` can have
arbitrary, even deterministic, marginals. The index set `S` need only contain one
representative per relevant exploration. -/
theorem exploration_bound (Q : V → (E → Bool) → Finset E) (hQ : ∀ x b, Q x b ⊆ I)
    (hs : ∀ x b b', (∀ e, e ∉ I ∨ e ∈ Q x b → b' e = b e) → Q x b' = Q x b)
    (S : Finset V) {t : ℝ} (ht : 0 < t) :
    (Weight.product μ).expect (fun b ↦ if ∃ x ∈ S, 0 < (Q x b).card ∧
      t * √((Q x b).card : ℝ) ≤ |delta p.val (Q x b) b| then (1 : ℝ) else 0) ≤
        2 * S.card * I.card * exp (-2 * t ^ 2) := by
  let P := fun xk : V × ℕ ↦ fun b ↦ (Q xk.1 b).card = xk.2 ∧
    t * √(xk.2 : ℝ) ≤ |delta p.val (Q xk.1 b) b|
  have hu (i : V × ℕ) (hi : i ∈ S ×ˢ Finset.Icc 1 I.card) :
      (Weight.product μ).expect (fun b ↦ if P i b then (1 : ℝ) else 0) ≤
        2 * exp (-2 * t ^ 2) := by
    exact exploration_tail I p μ hμ (Q i.1) (hQ i.1) (hs i.1) ht
      (mem_Icc.mp (mem_product.mp hi).2).1
  refine le_trans (union_bound (Weight.product μ) _ P _ ?_ hu) ?_
  · rintro b ⟨x, hx, hpos, hbad⟩
    refine ⟨(x, (Q x b).card), mem_product.mpr ⟨hx, mem_Icc.mpr ⟨hpos, ?_⟩⟩, rfl, hbad⟩
    exact card_le_card (hQ x b)
  · simp [Nat.card_Icc]
    exact le_of_eq (by ring)

end StatMech.RandomCurrent.GGR
