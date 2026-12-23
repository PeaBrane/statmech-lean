module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Averaging a recursion between scales

A statement about two real sequences. A nondecreasing sequence `φ` grows at most like `C m log 2`
along infinitely many `m`, and `p j > 0` can only drop by a factor given by the increments of `φ`.
If the main cost has a constant `a` with `a C < 1`, then at infinitely many `j` both `p j` is
bounded below and the last increment of `φ` is bounded above.

Along a residue class modulo `L` the number `-log p` behaves like the content of a queue: it gains
the increments of `φ` and loses almost `L log 2` at each step. The increments add up to too little
to keep the queue busy, so it is empty at a positive proportion of the scales.
-/
@[expose] public section
open Finset Filter
namespace StatMech.Excess

namespace Jump

/-- A queue that gains `v k` and loses `g` at each step is empty at least `K - (X 0 + ∑ v) / g`
times. -/
theorem queue_empty {X v : ℕ → ℝ} {g : ℝ} (hX : ∀ k, 0 ≤ X k) (hv : ∀ k, 0 ≤ v k)
    (K : ℕ) (h : ∀ k < K, X (k + 1) ≤ max 0 (X k + v k - g)) :
    g * K ≤ X 0 + ∑ k ∈ range K, v k + g * #{k ∈ range K | X (k + 1) = 0} := by
  suffices h : X K + g * K ≤ X 0 + ∑ k ∈ range K, v k + g * #{k ∈ range K | X (k + 1) = 0} by
    linarith [hX K]
  induction K with
  | zero => simp
  | succ K ih =>
    have ih := ih fun k hk ↦ h k (hk.trans K.lt_succ_self)
    have h₁ := h K K.lt_succ_self
    rw [sum_range_succ, range_add_one, filter_insert]
    split_ifs with h₀
    · rw [card_insert_of_notMem (by simp)]
      push_cast
      linarith [hX K, hv K]
    · have h₂ : X (K + 1) ≤ X K + v K - g :=
        (le_max_iff.mp h₁).resolve_left fun h ↦ h₀ (h.antisymm (hX _))
      push_cast
      linarith

/-- One step of the recursion, written for the content `max 0 (-log p - L log 2)` of the queue. -/
theorem queue_step {L : ℕ} {p q w : ℝ} (hp : 0 < p)
    (h : (2 : ℝ) ^ L / 36 * min p (1 / 2 ^ L) * Real.exp (-w) ≤ q) :
    max 0 (-Real.log q - L * Real.log 2) ≤
      max 0 (max 0 (-Real.log p - L * Real.log 2) + w - (L * Real.log 2 - Real.log 36)) := by
  have hm : Real.log (min p (1 / 2 ^ L)) =
      -max 0 (-Real.log p - L * Real.log 2) - L * Real.log 2 := by
    have h₂ : Real.log (1 / 2 ^ L) = -(L * Real.log 2) := by
      rw [one_div, Real.log_inv, Real.log_pow]
    rcases le_total p (1 / 2 ^ L) with h | h
    · have := Real.log_le_log hp h
      rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · have := Real.log_le_log (by positivity) h
      rw [min_eq_right h, max_eq_left (by linarith), h₂]
      ring
  have hpos : 0 < min p (1 / 2 ^ L) := lt_min hp (by positivity)
  have h₁ := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hpos.ne',
    Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_exp, hm] at h₁
  exact max_le_max le_rfl (by linarith)

/-- The increments of `φ` over `K` rounds of `L` consecutive steps add up to the total increment. -/
theorem sum_increments (φ : ℕ → ℝ) (I L K : ℕ) :
    ∑ s ∈ range L, ∑ k ∈ range K, (φ (I + 1 + s + L * k) - φ (I + s + L * k)) =
      φ (I + L * K) - φ I := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [sum_range_succ _ K, sum_add_distrib, ih]
    have h := sum_range_sub (fun s ↦ φ (I + L * K + s)) L
    have h₁ : ∑ s ∈ range L, (φ (I + 1 + s + L * K) - φ (I + s + L * K)) =
        φ (I + L * K + L) - φ (I + L * K + 0) := by
      rw [← h]
      exact sum_congr rfl fun s _ ↦ by congr 2 <;> ring
    rw [h₁, add_zero, mul_add_one, ← add_assoc]
    ring

/-- The comparison at the end of `exists_good_scales`: `K` rounds of length `L` cover about `m`
scales, and the gain `a T + 40 T / L` and the `Z` empty rounds do not make up for the loss `g K`. -/
theorem queue_bound {L δ a C A l h g m I K T B Z : ℝ} (hL : 7 ≤ L) (hLδ : 6 + 40 * C ≤ L * (δ / 4))
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hA : 0 < A) (hAC : C / A ≤ δ / 4) (hδ : δ = 1 - a * C)
    (hl : 0 ≤ l) (hl₁ : l ≤ 1) (h36 : h ≤ 6 * l) (h36' : 0 ≤ h) (hg : g = L * l - h) (hm₀ : 0 ≤ m)
    (hT : 0 ≤ T) (hm : T ≤ C * ((m + 1) * l)) (hK : m ≤ I + L * (K + 2))
    (hq : g * K ≤ B + (a * T + 40 * (T / L)) + g * Z) (hZ : A * Z ≤ T / L) :
    m * (l * (L * (δ / 2))) ≤ L * B + g * (I + 2 * L) + L := by
  have hL₀ : 0 < L := by linarith
  have hLl : L * l ≤ L := mul_le_of_le_one_right hL₀.le hl₁
  have hg₀ : 0 ≤ g := by
    have := mul_le_mul_of_nonneg_right hL hl
    linarith
  have hLT : L * (T / L) = T := mul_div_cancel₀ _ hL₀.ne'
  have hZ₁ : L * Z ≤ T / A := by
    rw [le_div_iff₀ hA]
    rw [le_div_iff₀ hL₀] at hZ
    linarith
  have e₁ : g * (L * Z) ≤ L * (T / A) :=
    (mul_le_mul_of_nonneg_left hZ₁ hg₀).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have e₂ : g * (L * K) ≤ L * B + (L * (a * T) + 40 * T) + g * (L * Z) := by
    have := mul_le_mul_of_nonneg_left hq hL₀.le
    calc g * (L * K) = L * (g * K) := by ring
      _ ≤ _ := this
      _ = L * B + (L * (a * T) + 40 * (L * (T / L))) + g * (L * Z) := by ring
      _ = _ := by rw [hLT]
  have e₃ : g * m ≤ g * (I + 2 * L) + g * (L * K) := by
    have := mul_le_mul_of_nonneg_left hK hg₀
    linarith
  have h₂ : C * (L * a + 40 + L / A) ≤ L - 6 - L * (δ / 2) := by
    have h₃ : C * (L * a + 40 + L / A) = L * (a * C) + 40 * C + L * (C / A) := by ring
    have h₄ := mul_le_mul_of_nonneg_left hAC hL₀.le
    have h₅ : a * C = 1 - δ := by linarith
    rw [h₃, h₅]
    linarith
  have e₄ : L * (a * T) + 40 * T + L * (T / A) ≤ (L - 6 - L * (δ / 2)) * ((m + 1) * l) :=
    calc _ = T * (L * a + 40 + L / A) := by ring
      _ ≤ C * ((m + 1) * l) * (L * a + 40 + L / A) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = C * (L * a + 40 + L / A) * ((m + 1) * l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
  have e₅ : (L - 6) * l * m ≤ g * m :=
    mul_le_mul_of_nonneg_right (by rw [hg]; linarith) hm₀
  have hδ₀ : 0 ≤ L * (δ / 2) := by linarith
  have e₆ : (L - 6 - L * (δ / 2)) * l ≤ L := by
    have h₁ := mul_nonneg hδ₀ hl
    linarith
  linarith

end Jump

open Jump

/-- Let `φ ≥ 0` be nondecreasing with `φ m ≤ C (m + 1) log 2` for infinitely many `m`, and let
`p > 0` satisfy the recursion with a constant `a` such that `a C < 1`. Then for some `L` and `A`
there are infinitely many `j` with `p j ≥ 2^{-L}` and `φ j - φ (j - 1) ≤ A`. It is applied to
`φ j = Φ(2^j)` and to `p(2^j)`. -/
theorem exists_good_scales {φ p : ℕ → ℝ} {a C : ℝ} (hφ : Monotone φ) (hφ₀ : 0 ≤ φ 0) (ha : 0 ≤ a)
    (haC : a * C < 1) (hp : ∀ j, 0 < p j)
    (hfreq : ∃ᶠ m : ℕ in atTop, φ m ≤ C * ((m + 1) * Real.log 2))
    (hrec : ∀ L ≥ 4, ∀ᶠ j in atTop, (2 : ℝ) ^ L / 36 * min (p j) (1 / 2 ^ L) *
      Real.exp (-(a * (φ (j + L) - φ j) + 40 * (φ j - φ (j - 1)))) ≤ p (j + L)) :
    ∃ (L : ℕ) (A : ℝ), ∃ᶠ j in atTop, 1 / 2 ^ L ≤ p j ∧ φ j - φ (j - 1) ≤ A := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog₁ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h36 : Real.log 36 ≤ 6 * Real.log 2 := by
    have : Real.log 36 ≤ Real.log (2 ^ 6) := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h36' : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
  have hφ₁ (m : ℕ) : 0 ≤ φ m := hφ₀.trans (hφ m.zero_le)
  have hC : 0 ≤ C := by
    obtain ⟨m, hm⟩ := hfreq.exists
    exact nonneg_of_mul_nonneg_left ((hφ₁ m).trans hm) (by positivity)
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = 1 - a * C := ⟨_, rfl⟩
  have hδ : 0 < δ := by linarith
  -- the step `L` and the bound `A`
  obtain ⟨L, hL⟩ := exists_nat_ge (max 7 ((6 + 40 * C) / (δ / 4)))
  have hL₇ : (7 : ℝ) ≤ L := (le_max_left _ _).trans hL
  have hLδ : 6 + 40 * C ≤ L * (δ / 4) :=
    (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hL)
  have hL₀ : 7 ≤ L := by exact_mod_cast hL₇
  obtain ⟨A, hAe⟩ : ∃ A, A = C / (δ / 4) + 1 := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAe]; positivity
  have hAC : C / A ≤ δ / 4 := by
    rw [div_le_iff₀ hA, hAe, mul_add, mul_div_cancel₀ _ (by positivity)]
    linarith
  refine ⟨L, A, frequently_atTop.mpr fun J₀ ↦ ?_⟩
  by_contra! hno
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hrec L (by omega))
  obtain ⟨I, hI⟩ : ∃ I, I = max J₀ j₀ := ⟨_, rfl⟩
  -- the content of the queue
  let X : ℕ → ℝ := fun j ↦ max 0 (-Real.log (p j) - L * Real.log 2)
  have hX (j : ℕ) : 0 ≤ X j := le_max_left _ _
  obtain ⟨g, hg⟩ : ∃ g, g = L * Real.log 2 - Real.log 36 := ⟨_, rfl⟩
  have hg₀ : 0 ≤ g := by nlinarith
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ s ∈ range L, X (I + 1 + s) := ⟨_, rfl⟩
  -- a large `m`
  obtain ⟨N, hN⟩ := exists_nat_gt ((L * B + g * (I + 2 * L) + L) / (Real.log 2 * (L * (δ / 2))))
  obtain ⟨m, hm, hmN⟩ := (hfreq.and_eventually (eventually_ge_atTop (N + I + L))).exists
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast (by omega : N ≤ m)
  have hlarge : L * B + g * (I + 2 * L) + L < m * (Real.log 2 * (L * (δ / 2))) :=
    (div_lt_iff₀ (by positivity)).mp (hN.trans_le hNm)
  obtain ⟨K, hK⟩ : ∃ K, (m - I) / L = K + 1 :=
    Nat.exists_eq_add_one.mpr (Nat.div_pos (by omega) (by omega))
  have hK₁ : I + L * (K + 1) ≤ m := by
    have := Nat.mul_div_le (m - I) L
    rw [hK] at this
    omega
  have hK₂ : m < I + L * (K + 2) := by
    have := Nat.lt_mul_div_succ (m - I) (by omega : 0 < L)
    rw [hK, add_assoc, one_add_one_eq_two] at this
    omega
  -- a residue class with small increments
  obtain ⟨s, hs, hsum⟩ : ∃ s ∈ range L,
      ∑ k ∈ range (K + 1), (φ (I + 1 + s + L * k) - φ (I + s + L * k)) ≤ φ m / L := by
    refine exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) ?_
    rw [sum_increments, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    linarith [hφ hK₁, hφ₁ I]
  have hsL : s < L := mem_range.mp hs
  let n : ℕ → ℕ := fun k ↦ I + 1 + s + L * k
  let D : ℕ → ℝ := fun k ↦ φ (I + 1 + s + L * k) - φ (I + s + L * k)
  have hD (k : ℕ) : 0 ≤ D k := sub_nonneg.mpr (hφ (by omega))
  have hn₁ (k : ℕ) : n k - 1 = I + s + L * k := by simp only [n]; omega
  have hn₂ (k : ℕ) : n k + L = n (k + 1) := by simp only [n]; ring
  let v : ℕ → ℝ := fun k ↦ a * (φ (n (k + 1)) - φ (n k)) + 40 * D k
  have hv (k : ℕ) : 0 ≤ v k := by
    have : 0 ≤ φ (n (k + 1)) - φ (n k) := sub_nonneg.mpr (hφ (by rw [← hn₂]; omega))
    have := hD k
    positivity
  have hq := queue_empty (X := fun k ↦ X (n k)) (g := g) (fun k ↦ hX _) hv K fun k _ ↦ by
    have h := hj₀ (n k) (by simp only [n]; omega)
    rw [hn₁, hn₂] at h
    rw [hg]
    exact queue_step (hp _) h
  -- the total gain
  have hnK : n K ≤ m := by
    have : L * (K + 1) = L * K + L := by ring
    simp only [n]
    omega
  have hvsum : ∑ k ∈ range K, v k ≤ a * φ m + 40 * (φ m / L) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub fun k ↦ φ (n k)]
    have h₁ : ∑ k ∈ range K, D k ≤ φ m / L := by
      refine le_trans ?_ hsum
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (hD K)
    have h₂ : φ (n K) - φ (n 0) ≤ φ m := by linarith [hφ hnK, hφ₁ (n 0)]
    have := mul_le_mul_of_nonneg_left h₂ ha
    linarith
  -- the number of empty scales
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = #{k ∈ range K | X (n (k + 1)) = 0} := ⟨_, rfl⟩
  have hcount : A * Z ≤ φ m / L := by
    refine le_trans ?_ hsum
    rw [sum_range_succ', hZ, mul_comm, ← nsmul_eq_mul]
    refine le_trans (card_nsmul_le_sum _ (fun k ↦ D (k + 1)) A fun k hk ↦ ?_)
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦ hD (k + 1)).trans
        (le_add_of_nonneg_right (hD 0)))
    have h₀ : X (n (k + 1)) = 0 := (mem_filter.mp hk).2
    have h₁ : -Real.log (p (n (k + 1))) - L * Real.log 2 ≤ 0 := (le_max_right _ _).trans h₀.le
    have h₂ := hno (n (k + 1)) (by simp only [n]; omega) (by
      rw [← Real.log_le_log_iff (by positivity) (hp _), one_div, Real.log_inv, Real.log_pow]
      linarith)
    rw [hn₁] at h₂
    exact h₂.le
  have hX₀ : X (n 0) ≤ B := by
    rw [hB]
    exact single_le_sum (f := fun s ↦ X (I + 1 + s)) (fun _ _ ↦ hX _) hs
  have hK₃ : (m : ℝ) ≤ I + L * (K + 2) := by exact_mod_cast hK₂.le
  exact absurd hlarge (not_lt.mpr (queue_bound hL₇ hLδ ha hC hA hAC hδe hlog.le hlog₁ h36 h36' hg
    m.cast_nonneg (hφ₁ m) hm hK₃ (hq.trans (by
      rw [← hZ]
      linarith : _ ≤ B + (a * φ m + 40 * (φ m / L)) + g * Z)) hcount))

end StatMech.Excess
