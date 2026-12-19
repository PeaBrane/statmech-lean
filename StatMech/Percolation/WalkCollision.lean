module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A summable collision bound for oriented walks

Use 16m distinct positive coordinate directions. Label each direction by four bits and
one further index in `Fin m`. When two walks meet after k steps, their bit totals agree.
For each bit, the first walk's ones and the second walk's zeros then specify a k-subset
of 2k places. Recording these four subsets leaves one index redundant, since the meeting
condition determines the second walk's first step from all the other steps. This gives
a summable bound with a factor 1/m, uniformly in the walk length.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace StatMech.WalkCollision

/-- Two independent uniform words of length `n` ending at the same point. -/
def meet {D V : Type*} [Fintype D] [AddCommMonoid V] [DecidableEq V]
    (step : D → V) (n : ℕ) : ℝ :=
  𝔼 w : Fin n → D, 𝔼 z : Fin n → D,
    if (∑ i, step (w i)) = (∑ i, step (z i)) then (1 : ℝ) else 0

abbrev Dir (m : ℕ) := (Fin 4 → Bool) × Fin m

variable {m k : ℕ} {I : Type*} [DecidableEq I] (emb : Dir m ↪ I)

theorem card_dir (m : ℕ) : Fintype.card (Dir m) = 16 * m := by
  simp [Dir]

theorem exists_embedding {d : ℕ} (hd : 16 * m ≤ d) : Nonempty (Dir m ↪ Fin d) :=
  Function.Embedding.nonempty_of_card_le (by simpa only [card_dir, Fintype.card_fin] using hd)

/-- One positive unit vector for each direction. -/
def step (a : Dir m) (i : I) : ℤ := if emb a = i then 1 else 0

theorem step_injective : Function.Injective (step emb) := by
  intro a b hab
  by_contra hn
  have h := congrFun hab (emb b)
  simp [step, emb.injective.eq_iff, hn] at h

private theorem bit_total (w : Fin k → Dir m) (j : Fin 4) :
    (∑ a : Dir m, if a.1 j then (∑ i, step emb (w i)) (emb a) else 0) =
      ((univ.filter fun i ↦ (w i).1 j).card : ℤ) := by
  simp_rw [Finset.sum_apply, ite_sum_zero]
  rw [sum_comm, ← sum_boole]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (w i)]
  · simp [step]
  · intro a _ h
    simp [step, emb.injective.eq_iff, Ne.symm h]
  · simp

private abbrev Pairs (k : ℕ) :=
  {w : (Fin k → Dir m) × (Fin k → Dir m) //
    (∑ i, step emb (w.1 i)) = (∑ i, step emb (w.2 i))}

private def bitSet (w : Pairs emb k) (j : Fin 4) :
    {s : Finset (Fin k ⊕ Fin k) // s.card = k} :=
  ⟨(univ.filter fun i ↦ (w.val.1 i).1 j).disjSum
    (univ.filter fun i ↦ ¬ (w.val.2 i).1 j), by
    have h : (univ.filter fun i ↦ (w.val.1 i).1 j).card =
        (univ.filter fun i ↦ (w.val.2 i).1 j).card := by
      apply Int.ofNat_inj.mp
      rw [← bit_total emb, ← bit_total emb, w.property]
    rw [card_disjSum, h, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]⟩

private def encode (w : Pairs emb (k + 1)) :
    (Fin 4 → {s : Finset (Fin (k + 1) ⊕ Fin (k + 1)) // s.card = k + 1}) ×
      (Fin (k + 1) → Fin m) × (Fin k → Fin m) :=
  (bitSet emb w, fun i ↦ (w.val.1 i).2, fun i ↦ (w.val.2 i.succ).2)

private theorem encode_injective : Function.Injective (encode emb (k := k)) := by
  intro w z h
  obtain ⟨hb, hm, hn⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  have hw : w.val.1 = z.val.1 := by
    funext i
    refine Prod.ext ?_ (congrFun hm i)
    funext j
    have hi := congrArg (fun s ↦ Sum.inl i ∈ s.val) (congrFun hb j)
    simpa [bitSet] using hi
  have hz (i : Fin k) : w.val.2 i.succ = z.val.2 i.succ := by
    refine Prod.ext ?_ (congrFun hn i)
    funext j
    have hi := congrArg (fun s ↦ Sum.inr i.succ ∈ s.val) (congrFun hb j)
    simpa [bitSet] using hi
  refine Subtype.ext (Prod.ext hw ?_)
  funext i
  cases i using Fin.cases with
  | zero =>
    have hs : (∑ i, step emb (w.val.2 i)) = ∑ i, step emb (z.val.2 i) := by
      rw [← w.property, ← z.property, hw]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
    simp_rw [hz] at hs
    exact step_injective emb (add_right_cancel hs)
  | succ i => exact hz i

variable [Fintype I]

private theorem card_pairs_le :
    Fintype.card (Pairs emb (k + 1)) ≤
      (k + 1).centralBinom ^ 4 * (m ^ (k + 1) * m ^ k) := by
  have h := Fintype.card_le_of_injective _ (encode_injective emb (k := k))
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset_len, Fintype.card_sum,
    Fintype.card_fin, Nat.centralBinom_eq_two_mul_choose, two_mul] using h

private theorem meet_eq_card :
    meet (step emb) k = (Fintype.card (Pairs emb k) : ℝ) / ((16 * (m : ℝ)) ^ k) ^ 2 := by
  rw [meet, ← expect_product', univ_product_univ, Fintype.expect_eq_sum_div_card, sum_boole]
  simp only [Pairs, Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sq]
  norm_num

/-- A square-root bound, squared to avoid square roots in the collision estimate. -/
private theorem central_bound (k : ℕ) :
    (3 * (k : ℝ) + 1) * (k.centralBinom : ℝ) ^ 2 ≤ (16 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : ((k : ℝ) + 1) * (k + 1).centralBinom =
        2 * (2 * (k : ℝ) + 1) * k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hpoly : (3 * ((k : ℝ) + 1) + 1) * (2 * (2 * (k : ℝ) + 1)) ^ 2 ≤
        16 * ((k : ℝ) + 1) ^ 2 * (3 * (k : ℝ) + 1) := by
      linarith [(Nat.cast_nonneg (α := ℝ) k)]
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show 0 < ((k : ℝ) + 1) ^ 2 by positivity)
    calc
      _ = (3 * ((k : ℝ) + 1) + 1) * (((k : ℝ) + 1) * (k + 1).centralBinom) ^ 2 := by ring
      _ = (3 * ((k : ℝ) + 1) + 1) * (2 * (2 * (k : ℝ) + 1)) ^ 2 * (k.centralBinom : ℝ) ^ 2 :=
        by rw [hrec, mul_pow (2 * _), mul_assoc]
      _ ≤ 16 * ((k : ℝ) + 1) ^ 2 * (3 * (k : ℝ) + 1) * (k.centralBinom : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
      _ = (16 * ((k : ℝ) + 1) ^ 2) * ((3 * (k : ℝ) + 1) * (k.centralBinom : ℝ) ^ 2) :=
        by ring
      _ ≤ (16 * ((k : ℝ) + 1) ^ 2) * 16 ^ k := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

theorem meet_le (hm : 0 < m) (k : ℕ) :
    meet (step emb) (k + 1) ≤ 1 / ((m : ℝ) * (3 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
  rw [meet_eq_card]
  have hcard : (Fintype.card (Pairs emb (k + 1)) : ℝ) ≤
      ((k + 1).centralBinom : ℝ) ^ 4 * ((m : ℝ) ^ (k + 1) * (m : ℝ) ^ k) := by
    exact_mod_cast card_pairs_le emb (k := k)
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  calc
    _ ≤ ((k + 1).centralBinom : ℝ) ^ 4 * ((m : ℝ) ^ (k + 1) * (m : ℝ) ^ k) *
        ((m : ℝ) * (3 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((3 * ((k + 1 : ℕ) : ℝ) + 1) * ((k + 1).centralBinom : ℝ) ^ 2) ^ 2 *
        ((m : ℝ) ^ (k + 1)) ^ 2 := by ring
    _ ≤ ((16 : ℝ) ^ (k + 1)) ^ 2 * ((m : ℝ) ^ (k + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (central_bound _) 2)
        (sq_nonneg _)
    _ = _ := by rw [mul_pow (16 : ℝ) m, mul_pow, one_mul]

/-- Cumulative collision probability away from time zero, uniformly in the time horizon. -/
theorem sum_meet_le_eighth (hm : 0 < m) (n : ℕ) :
    (∑ k ∈ range n, meet (step emb) (k + 1)) ≤ 1 / (8 * (m : ℝ)) := by
  let f (k : ℕ) := 1 / (8 * (m : ℝ) * (k + 1))
  calc
    _ ≤ ∑ k ∈ range n, (f k - f (k + 1)) := by
      refine sum_le_sum fun k _ ↦ (meet_le emb hm k).trans ?_
      dsimp [f]
      rw [Nat.cast_succ]
      field_simp
      linarith [sq_nonneg (k : ℝ)]
    _ = f 0 - f n := sum_range_sub' f n
    _ ≤ f 0 := sub_le_self _ (by unfold f; positivity)
    _ = _ := by simp [f]

theorem sum_meet_le (hm : 0 < m) (n : ℕ) :
    (∑ k ∈ range n, meet (step emb) (k + 1)) ≤ 1 / (m : ℝ) :=
  (sum_meet_le_eighth emb hm n).trans (one_div_le_one_div_of_le (by positivity) (by linarith))

end StatMech.WalkCollision
