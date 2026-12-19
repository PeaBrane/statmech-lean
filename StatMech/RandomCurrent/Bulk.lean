module

public import StatMech.RandomCurrent.Correlation
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Ring

/-! The bulk average estimate of §7 of the Ising one-arm paper.
The second moment argument works on any finite network, without positive association.
For segments we sum an inverse-distance bound and count the overlaps of the edge windows. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

namespace Bulk

/-- Second moment inequality for counting hits of a finite family of events. -/
theorem sum_hits_sq_le {Ω ι : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1) (B : Finset ι) (A : ι → Ω → Prop) :
    (∑ i ∈ B, ∑ ω, if A i ω then p ω else 0) ^ 2 ≤
      ∑ i ∈ B, ∑ j ∈ B, ∑ ω, if A i ω ∧ A j ω then p ω else 0 := by
  let X (ω : Ω) (i : ι) : ℝ := if A i ω then 1 else 0
  let N (ω : Ω) := ∑ i ∈ B, X ω i
  calc
    _ = (∑ ω, p ω * N ω) ^ 2 := by
      rw [sum_comm]
      simp only [N, X, mul_sum, mul_ite, mul_one, mul_zero]
    _ ≤ (∑ ω, p ω) * ∑ ω, p ω * N ω ^ 2 := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun ω _ ↦ hp ω
      · exact fun ω _ ↦ mul_nonneg (hp ω) (sq_nonneg _)
      · intro ω _
        exact le_of_eq (by ring)
    _ = ∑ ω, ∑ i ∈ B, ∑ j ∈ B, if A i ω ∧ A j ω then p ω else 0 := by
      rw [ht, one_mul]
      refine sum_congr rfl fun ω _ ↦ ?_
      dsimp only [N]
      rw [sq, sum_mul_sum, mul_sum]
      simp only [mul_sum]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      by_cases hi : A i ω <;> by_cases hj : A j ω <;> simp [X, hi, hj]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm

private theorem inv_sum_le (r i : ℕ) :
    (∑ j ∈ range r, ((↑(j - i) : ℝ)⁻¹)) ≤ 1 + Real.log r := by
  let s := (range r).filter (i < ·)
  have hs : s.image (· - i) ⊆ Icc 1 r := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    simp only [s, mem_filter, mem_range] at hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hi : Set.InjOn (· - i) (↑s : Set ℕ) := by
    intro j hj k hk h
    simp only [mem_coe, s, mem_filter] at hj hk
    dsimp at h
    omega
  calc
    _ = ∑ j ∈ s, (↑(j - i) : ℝ)⁻¹ := by
      apply (sum_filter_of_ne _).symm
      intro j _ hn
      by_contra h
      simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)] at hn
    _ = ∑ k ∈ s.image (· - i), (k : ℝ)⁻¹ := by rw [sum_image hi]
    _ ≤ ∑ k ∈ Icc 1 r, (k : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
    _ = (harmonic r : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log r

/-- Sum a symmetric kernel on a segment from an off-diagonal infrared bound plus
a uniform error. The estimate counts each positive separation in both directions. -/
theorem segment_sum_le (r : ℕ) (A : ℕ → ℕ → ℝ) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i < r, A i i ≤ 1)
    (hu : ∀ i j, i < j → j < r → A i j ≤ K / ↑(j - i) + ε) :
    (∑ i ∈ range r, ∑ j ∈ range r, A i j) ≤
      r * (1 + 2 * K * (1 + Real.log r)) + (r : ℝ) ^ 2 * ε := by
  let D (i j : ℕ) := K / (↑(j - i) : ℝ)
  have hD : (∑ i ∈ range r, ∑ j ∈ range r, D i j) ≤ r * (K * (1 + Real.log r)) := by
    calc
      _ ≤ ∑ _i ∈ range r, K * (1 + Real.log r) := by
        refine sum_le_sum fun i _ ↦ ?_
        simp only [D, div_eq_mul_inv, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (inv_sum_le r i) hK
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hDt : (∑ i ∈ range r, ∑ j ∈ range r, D j i) ≤ r * (K * (1 + Real.log r)) := by
    rw [sum_comm]
    exact hD
  calc
    _ ≤ ∑ i ∈ range r, ∑ j ∈ range r,
        ((if i = j then (1 : ℝ) else 0) + D i j + D j i + ε) := by
      refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
      rcases lt_trichotomy i j with h | rfl | h
      · simpa [h.ne, D, Nat.sub_eq_zero_of_le h.le] using hu i j h (mem_range.mp hj)
      · simpa [D] using (hd i (mem_range.mp hi)).trans (le_add_of_nonneg_right hε)
      · rw [hs]
        simpa [h.ne', D, Nat.sub_eq_zero_of_le h.le] using hu j i h (mem_range.mp hi)
    _ = (r : ℝ) + (∑ i ∈ range r, ∑ j ∈ range r, D i j) +
        (∑ i ∈ range r, ∑ j ∈ range r, D j i) + r * (r * ε) := by
      simp only [sum_add_distrib, sum_ite_eq, sum_const, card_range, nsmul_eq_mul]
      have hdiag : (∑ i ∈ range r, if i ∈ range r then (1 : ℝ) else 0) = r := by
        rw [sum_ite_mem, inter_self, sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [hdiag]
    _ ≤ (r : ℝ) + r * (K * (1 + Real.log r)) + r * (K * (1 + Real.log r)) + r * (r * ε) :=
      add_le_add_left (add_le_add (add_le_add_right hD _) hDt) _
    _ = _ := by ring

/-- Count a contribution once for every window containing its edge. -/
theorem sum_windows_le {ι E : Type*} [DecidableEq E] (T : Finset ι) (F : Finset E)
    (W : ι → Finset E) (p : E → ℝ) (hp : ∀ e ∈ F, 0 ≤ p e) (hW : ∀ z ∈ T, W z ⊆ F)
    {M : ℕ} (hM : ∀ e ∈ F, (T.filter fun z ↦ e ∈ W z).card ≤ M) :
    (∑ z ∈ T, ∑ e ∈ W z, p e) ≤ M * ∑ e ∈ F, p e := by
  calc
    _ = ∑ z ∈ T, ∑ e ∈ F, if e ∈ W z then p e else 0 := by
      refine sum_congr rfl fun z hz ↦ ?_
      rw [sum_ite_mem, inter_eq_right.mpr (hW z hz)]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun e he ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM e he)) (hp e he)

end Bulk

variable {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E)

/-- The occupied cluster of the vertex touches the ghost. -/
def ghostProb (J : E → ℝ) (I : Finset E) (δ x : V) : ℝ :=
  ∑ b, if G.Linked (bonds univ b) x δ then law G J I b else 0

/-- The two clusters are distinct in the inner graph and both touch the ghost. -/
def splitProb (J : E → ℝ) (I : Finset E) (δ x y : V) : ℝ :=
  ∑ b, if G.Linked (bonds univ b) x δ ∧ G.Linked (bonds univ b) y δ ∧
    ¬ G.Linked (bonds I b) x y then law G J I b else 0

variable {J : E → ℝ}

theorem ghostProb_nonneg (hJ : ∀ e, 0 ≤ J e) (I : Finset E) (δ x : V) :
    0 ≤ ghostProb G J I δ x :=
  sum_nonneg fun b _ ↦ ite_nonneg (law_nonneg G hJ I b) le_rfl

theorem splitProb_nonneg (hJ : ∀ e, 0 ≤ J e) (I : Finset E) (δ x y : V) :
    0 ≤ splitProb G J I δ x y :=
  sum_nonneg fun b _ ↦ ite_nonneg (law_nonneg G hJ I b) le_rfl

theorem splitProb_symm (J : E → ℝ) (I : Finset E) (δ x y : V) :
    splitProb G J I δ x y = splitProb G J I δ y x := by
  refine sum_congr rfl fun b _ ↦ ?_
  have h : G.Linked (bonds I b) x y ↔ G.Linked (bonds I b) y x := eq_comm
  simp only [h, and_left_comm]

@[simp] theorem splitProb_self (J : E → ℝ) (I : Finset E) (δ x : V) :
    splitProb G J I δ x x = 0 := by simp [splitProb, Network.Linked]

/-- The second moment separates into the free correlation and the probability of
two distinct clusters reaching the ghost. The vertices may be indexed with repetitions. -/
theorem sum_ghostProb_sq_le_map (hJ : ∀ e, 0 ≤ J e) (I : Finset E) (δ : V)
    {ι : Type*} (B : Finset ι) (u : ι → V) :
    (∑ i ∈ B, ghostProb G J I δ (u i)) ^ 2 ≤
      ∑ i ∈ B, ∑ j ∈ B,
        (corr G (mask I J) (pair (u i) (u j)) + splitProb G J I δ (u i) (u j)) := by
  refine (Bulk.sum_hits_sq_le (law_nonneg G hJ I) (sum_law G hJ I) B
    (fun i b ↦ G.Linked (bonds univ b) (u i) δ)).trans ?_
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  refine le_trans ?_ (add_le_add_left (sum_law_linked_le G hJ I (u i) (u j)) _)
  unfold splitProb
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ ↦ ?_
  by_cases h : G.Linked (bonds I b) (u i) (u j)
  · simp only [h, ite_true, not_true_eq_false, and_false, ite_false, add_zero]
    split <;> first | exact le_rfl | exact law_nonneg G hJ I b
  · simp [h]

theorem sum_ghostProb_sq_le (hJ : ∀ e, 0 ≤ J e) (I : Finset E) (δ : V) (B : Finset V) :
    (∑ x ∈ B, ghostProb G J I δ x) ^ 2 ≤
      ∑ x ∈ B, ∑ y ∈ B, (corr G (mask I J) (pair x y) + splitProb G J I δ x y) :=
  sum_ghostProb_sq_le_map G hJ I δ B id

/-- The estimate for one segment, before averaging over its translates. -/
theorem segment_ghostProb_le (hJ : ∀ e, 0 ≤ J e) (I : Finset E) (δ : V)
    (u : ℕ → V) {r : ℕ} (hr : 0 < r) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hir : ∀ i j, i < j → j < r → corr G (mask I J) (pair (u i) (u j)) ≤ K / ↑(j - i))
    (hs : ∀ i j, i < j → j < r → splitProb G J I δ (u i) (u j) ≤ ε) :
    ((∑ i ∈ range r, ghostProb G J I δ (u i)) / r) ^ 2 ≤
      (1 + 2 * K * (1 + Real.log r)) / r + ε := by
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hr : (0 : ℝ) < r) 2)).mpr
  refine (sum_ghostProb_sq_le_map G hJ I δ (range r) u).trans ?_
  refine (Bulk.segment_sum_le r _ hK hε ?_ ?_ ?_).trans ?_
  · intro i j
    rw [pair_comm, splitProb_symm]
  · intro i _
    rw [pair_self, splitProb_self, add_zero, corr]
    exact div_self_le_one _
  · intro i j hij hj
    exact add_le_add (hir i j hij hj) (hs i j hij hj)
  · have hr' : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    rw [add_mul, sq, ← mul_assoc, div_mul_cancel₀ _ hr']
    exact le_of_eq (by ring)

/-- Bulk average over segments. The input `hfar` compares distant pairs with edges
inside a window. Each edge contributes at most `M` times. -/
theorem bulk_average_le (hJ : ∀ e, 0 ≤ J e) (I : Finset E) (δ : V) {ι : Type*}
    (T : Finset ι) (hT : T.Nonempty) (u : ι → ℕ → V) {r : ℕ} (hr : 0 < r)
    (F : Finset E) (W : ι → Finset E) (hW : ∀ z ∈ T, W z ⊆ F)
    {M : ℕ} (hM : ∀ e ∈ F, (T.filter fun z ↦ e ∈ W z).card ≤ M)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hir : ∀ z ∈ T, ∀ i j, i < j → j < r →
      corr G (mask I J) (pair (u z i) (u z j)) ≤ K / ↑(j - i))
    (hfar : ∀ z ∈ T, ∀ i j, i < j → j < r → splitProb G J I δ (u z i) (u z j) ≤
      C * ∑ e ∈ W z, splitProb G J I δ (G.src e) (G.dst e)) :
    (∑ z ∈ T, ((∑ i ∈ range r, ghostProb G J I δ (u z i)) / r) ^ 2) / T.card ≤
      (1 + 2 * K * (1 + Real.log r)) / r +
      C * (M * ∑ e ∈ F, splitProb G J I δ (G.src e) (G.dst e)) / T.card := by
  let A := (1 + 2 * K * (1 + Real.log r)) / r
  let p (e : E) := splitProb G J I δ (G.src e) (G.dst e)
  have hp (e : E) : 0 ≤ p e := splitProb_nonneg G hJ I δ _ _
  have hT' : (0 : ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr hT)
  apply (div_le_iff₀ hT').mpr
  calc
    _ ≤ ∑ z ∈ T, (A + C * ∑ e ∈ W z, p e) := by
      refine sum_le_sum fun z hz ↦ segment_ghostProb_le G hJ I δ (u z) hr hK ?_
        (hir z hz) (hfar z hz)
      exact mul_nonneg hC (sum_nonneg fun e _ ↦ hp e)
    _ ≤ T.card * A + C * (M * ∑ e ∈ F, p e) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Bulk.sum_windows_le T F W p (fun e _ ↦ hp e) hW hM) hC) _
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hT'.ne', mul_comm _ A]

end StatMech.RandomCurrent
