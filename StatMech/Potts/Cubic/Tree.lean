module

public import StatMech.Potts.Cubic.Tree.Extract
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extraction of separated leaf paths from a long crossing

An open connection from the origin to distance `radius n k` contains `2 ^ k` shortest open
paths of `n` sites. Paths that split at height `j + 1` of the binary tree are at distance at
least `n * (3 / 2) ^ j`. The number of possible families is bounded by one ball per fork and
one non-backtracking path per leaf.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic

/-- Number of sites kept on each leaf. -/
def leafLength (d : ℕ) : ℕ := 5 * (2 * d) ^ 2

/-- Distance crossed by a segment with `2 ^ k` leaves. -/
def radius (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => 2 * radius n j + n * ⌈((3 : ℝ) / 2) ^ j⌉₊

theorem radius_le (n k : ℕ) : radius n k ≤ 4 * n * 2 ^ k := by
  have h (j : ℕ) : (radius n j : ℝ) ≤ n * (4 * 2 ^ j - 2 * (3 / 2) ^ j - 1) := by
    induction j with
    | zero => norm_num [radius]
    | succ j ih =>
      have hc := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (3 / 2) ^ j)).le
      have hm := mul_le_mul_of_nonneg_left hc n.cast_nonneg
      simp only [radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      linarith
  have hk := h k
  have hp : 0 ≤ (n : ℝ) * (2 * (3 / 2) ^ k + 1) := by positivity
  have : (radius n k : ℝ) ≤ ((4 * n * 2 ^ k : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

namespace Tree

/-- Logarithm of the number of choices at the forks, per dimension. -/
def forkCost (R : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 * forkCost R k + Real.log (2 * R (k + 1) + 1)

theorem shapeCount_eq (d S : ℕ) (R : ℕ → ℕ) (k : ℕ) :
    (shapeCount d S R k : ℝ) = (S : ℝ) ^ 2 ^ k * Real.exp (d * forkCost R k) := by
  induction k with
  | zero => simp [shapeCount, forkCost]
  | succ k ih =>
    have h : (0 : ℝ) < 2 * R (k + 1) + 1 := by positivity
    simp only [shapeCount, forkCost, Nat.cast_mul, Nat.cast_pow, ih, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    rw [mul_add, Real.exp_add, Real.exp_nat_mul (Real.log _), Real.exp_log h, mul_pow, ← pow_mul,
      ← pow_succ, ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (d * forkCost R k) = d * (2 * forkCost R k) by ring]
    ring

theorem log_const_le {d : ℝ} (hd : 100 ≤ d) :
    4 * Real.log (6.00001 * (20 * d ^ 2)) + 2 * Real.log (16.00001 * (20 * d ^ 2)) +
      Real.log (38.00001 * (20 * d ^ 2)) + Real.log (8.00001 * (20 * d ^ 2)) +
      5 * Real.log 2 ≤ 1.2 * d := by
  have hp : 0 < d := by linarith
  have hsum : 4 * Real.log (6.00001 * (20 * d ^ 2)) + 2 * Real.log (16.00001 * (20 * d ^ 2)) +
      Real.log (38.00001 * (20 * d ^ 2)) + Real.log (8.00001 * (20 * d ^ 2)) +
      5 * Real.log 2 = Real.log (6.00001 ^ 4 * 16.00001 ^ 2 * 38.00001 * 8.00001 * 2 ^ 5 *
        (20 * 100 ^ 2) ^ 8) + 16 * Real.log (d / 100) := by
    rw [show 4 * Real.log (6.00001 * (20 * d ^ 2)) = Real.log ((6.00001 * (20 * d ^ 2)) ^ 4) by
        rw [Real.log_pow]; norm_num,
      show 2 * Real.log (16.00001 * (20 * d ^ 2)) = Real.log ((16.00001 * (20 * d ^ 2)) ^ 2) by
        rw [Real.log_pow]; norm_num,
      show 5 * Real.log 2 = Real.log (2 ^ 5) by rw [Real.log_pow]; norm_num,
      show 16 * Real.log (d / 100) = Real.log ((d / 100) ^ 16) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  have hexp : Real.log (6.00001 ^ 4 * 16.00001 ^ 2 * 38.00001 * 8.00001 * 2 ^ 5 *
      (20 * 100 ^ 2) ^ 8) ≤ 120 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc _ ≤ (2.71 : ℝ) ^ 120 := by norm_num
      _ ≤ Real.exp 1 ^ 120 := by
        gcongr
        linarith [Real.exp_one_gt_d9]
      _ = Real.exp 120 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_le_sub_one_of_pos (show 0 < d / 100 by positivity)
  rw [hsum]
  linarith

theorem forkCost_le {d : ℕ} (hd : 100 ≤ d) (k : ℕ) :
    forkCost (radius (leafLength d)) k ≤ 0.15 * d * 2 ^ k := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : (leafLength d : ℝ) = 20 * d ^ 2 := by
    simp only [leafLength]
    push_cast
    ring
  have hbig : (200000 : ℝ) ≤ 20 * d ^ 2 := by nlinarith
  have hc1 : ⌈((3 : ℝ) / 2) ^ 1⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hc2 : ⌈((3 : ℝ) / 2) ^ 2⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have r1 : radius (leafLength d) 1 = 3 * leafLength d := by
    simp only [radius, pow_zero, Nat.ceil_one]
    ring
  have r2 : radius (leafLength d) 2 = 8 * leafLength d := by
    rw [radius, r1, hc1]
    ring
  have r3 : radius (leafLength d) 3 = 19 * leafLength d := by
    rw [radius, r2, hc2]
    ring
  have l1 : Real.log (2 * radius (leafLength d) 1 + 1) ≤ Real.log (6.00001 * (20 * d ^ 2)) := by
    apply Real.log_le_log (by positivity)
    rw [r1]
    push_cast
    rw [hn]
    linarith
  have l2 : Real.log (2 * radius (leafLength d) 2 + 1) ≤ Real.log (16.00001 * (20 * d ^ 2)) := by
    apply Real.log_le_log (by positivity)
    rw [r2]
    push_cast
    rw [hn]
    linarith
  have l3 : Real.log (2 * radius (leafLength d) 3 + 1) ≤ Real.log (38.00001 * (20 * d ^ 2)) := by
    apply Real.log_le_log (by positivity)
    rw [r3]
    push_cast
    rw [hn]
    linarith
  have lj (j : ℕ) : Real.log (2 * radius (leafLength d) j + 1) ≤
      Real.log (8.00001 * (20 * d ^ 2)) + j * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have h : (radius (leafLength d) j : ℝ) ≤ 4 * (20 * d ^ 2) * 2 ^ j := by
      rw [← hn]
      exact_mod_cast radius_le (leafLength d) j
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have p (j : ℕ) : 0 ≤ Real.log (2 * radius (leafLength d) j + 1) :=
    Real.log_nonneg (by linarith [(radius (leafLength d) j).cast_nonneg (α := ℝ)])
  have hconst := log_const_le hd'
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : 0 ≤ Real.log (8.00001 * (20 * (d : ℝ) ^ 2)) := Real.log_nonneg (by linarith)
  -- From height three on, the remaining cost is at most `log (8 n) + (j + 2) log 2`.
  have tail (j : ℕ) : forkCost (radius (leafLength d)) (j + 3) +
      Real.log (8.00001 * (20 * d ^ 2)) + (j + 5) * Real.log 2 ≤ 0.15 * d * 2 ^ (j + 3) := by
    induction j with
    | zero =>
      simp only [forkCost, zero_add, Nat.cast_zero]
      linarith
    | succ j ih =>
      have hj := lj (j + 3 + 1)
      rw [show j + 1 + 3 = j + 3 + 1 by ring, forkCost, pow_succ 2 (j + 3)]
      push_cast at hj ⊢
      linarith
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  match k with
  | 0 =>
    simp only [forkCost]
    positivity
  | 1 =>
    simp only [forkCost, zero_add]
    linarith
  | 2 =>
    simp only [forkCost, zero_add, Nat.reduceAdd]
    linarith
  | j + 3 =>
    have : 0 ≤ ((j : ℝ) + 5) * Real.log 2 := by positivity
    linarith [tail j]

end Tree

variable {d N : ℕ} [NeZero N]

/-- The separated leaves of a crossing to distance `radius (leafLength d) k`, from a list with
at most `exp (0.0075 * n) * 2d * (2d - 1) ^ (n - 2)` entries per leaf, where `n` is the number
of sites on a leaf. -/
theorem exists_leaves (hd : 100 ≤ d) (k : ℕ) (hN : 10 * radius (leafLength d) k < N) :
    ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → Leaves d N (leafLength d) k),
      (Fintype.card ι : ℝ) ≤ (Real.exp (0.0075 * leafLength d) *
        (2 * d * (2 * d - 1 : ℝ) ^ (leafLength d - 2))) ^ 2 ^ k ∧
      ∀ A, Reaches d N A (radius (leafLength d) k) → ∃ i, (Γ i).Follows A := by
  have hstep (j : ℕ) : (2 * radius (leafLength d) j + leafLength d * (3 / 2) ^ j : ℝ) ≤
      radius (leafLength d) (j + 1) := by
    simp only [radius]
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hn : 2 ≤ leafLength d := by
    simp only [leafLength]
    nlinarith
  have hN4 : 4 ≤ N := by
    have : leafLength d ≤ radius (leafLength d) k := by
      clear hN
      induction k with
      | zero => exact le_rfl
      | succ k ih => simp only [radius]; omega
    omega
  let S := Tree.shapes (leafLength d) (radius (leafLength d)) k (0 : Torus d N)
  let f : {Γ : Leaves d N (leafLength d) k // Γ.site ∈ S} → S := fun Γ ↦ ⟨Γ.1.site, Γ.2⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨s, _, _, _⟩, _⟩ ⟨⟨t, _, _, _⟩, _⟩ h
    obtain rfl : s = t := congrArg Subtype.val h
    rfl
  let _ : Fintype {Γ : Leaves d N (leafLength d) k // Γ.site ∈ S} := Fintype.ofInjective f hf
  refine ⟨{Γ : Leaves d N (leafLength d) k // Γ.site ∈ S}, inferInstance, Subtype.val, ?_,
    fun A hA ↦ ?_⟩
  · have hcard := (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_coe S)
    have hS : #S ≤ Tree.shapeCount d (2 * d * (2 * d - 1) ^ (leafLength d - 2))
        (radius (leafLength d)) k := by
      have hc := Tree.card_shapes (d := d) (N := N) (radius (leafLength d))
        (leafLength d - 2) k 0
      rwa [Nat.sub_add_cancel hn] at hc
    have hcost := mul_le_mul_of_nonneg_left (Tree.forkCost_le hd k) d.cast_nonneg
    refine (Nat.cast_le.mpr (hcard.trans hS)).trans ?_
    rw [Tree.shapeCount_eq, mul_comm, mul_pow, ← Real.exp_nat_mul]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * d by omega)]
    have hS0 : (0 : ℝ) ≤ 2 * d * (2 * d - 1) ^ (leafLength d - 2) := by
      have : (100 : ℝ) ≤ d := by exact_mod_cast hd
      have : (0 : ℝ) ≤ 2 * d - 1 := by linarith
      positivity
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hcost.trans_eq ?_)) (by positivity)
    simp only [leafLength]
    push_cast
    ring
  · obtain ⟨γ, m, h0, h⟩ := Tree.exists_segment hA
    obtain ⟨s, hs, hgeo, -, hfar⟩ := h.leaves (n := leafLength d) le_rfl hstep
    rw [h0] at hs
    refine ⟨⟨⟨s, fun a i i' hi ↦ ?_, fun a i i' hi ↦ ?_, hfar⟩, hs⟩,
      fun a i i' hi ↦ ?_, fun a i i' hi ↦ ?_, fun w _ a i i' hi hw hw' ↦ ?_, fun a i ↦ ?_⟩
    all_goals obtain ⟨δ, hδ, e⟩ := hgeo a
    · rw [e, e, hi]
      exact Tree.adj_univ (hδ.step i i.2)
    · rw [e, e] at hi
      exact Fin.ext (hδ.inj i.2.le i'.2.le hi)
    · simp only [e, hi]
      exact hδ.step i i.2
    · simp only [e]
      exact hδ.no_chord hi i'.2.le
    · simp only [e] at hw hw'
      exact hδ.detour hN4 hi i'.2.le hw hw'
    · simp only [e]
      exact hδ.linked i.2.le

end StatMech.Cubic
