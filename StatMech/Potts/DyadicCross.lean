module

public import StatMech.Potts.RingTransfer
import Mathlib.Tactic.Linarith

/-!
# Dyadic radial crossings from one free ring estimate

Each doubling joins the earlier crossing to a translated short arm using a
successful flood protecting half the current radius. Both new events cost one
factor of the ring probability. Positive association applies in the full box.
-/
public section
noncomputable section
open Classical Finset

namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood Reveal SpinExhaustion

variable {δ v : ℝ} {N n m M : ℕ}

theorem Band.low_le_squareFK (B : Band m v) {P : Finset (Edge m) → Prop} (hp : Monotone P) :
    event B.low P ≤ event (squareFK m) P := by
  have h : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  have ho : OrderedHistories (shutEdges (beyond (4*v) m)) (fun _ ↦ True) := by
    intro A D ha _
    exact ⟨disjoint_iff_inter_eq_empty.mp
      ((disjoint_iff_inter_eq_empty.mpr ha).mono_left inter_subset_left), trivial⟩
  have ht : event (squareFK m) (fun _ ↦ True) = 1 := by simp [event]
  refine ((h.under ho B.free (by rw [ht]; exact one_pos)).event_le hp).trans_eq ?_
  rw [condition_event, ht, div_one]
  simp

private theorem square_imp {P Q : Finset (Edge m) → Prop} (h : ∀ A, P A → Q A) :
    event (squareFK m) P ≤ event (squareFK m) Q := by
  apply (squareFK m).expect_mono
  intro A
  by_cases ha : P A
  · simp [ha, h A ha]
  rw [ite_eq_right ha]
  split <;> norm_num

private theorem square_product {P Q R H : Finset (Edge m) → Prop}
    (hp : Monotone P) (hq : Monotone Q) (hr : Monotone R)
    (join : ∀ A, P A → Q A → R A → H A) :
    event (squareFK m) P * event (squareFK m) Q * event (squareFK m) R ≤
      event (squareFK m) H := by
  have hpq : Monotone (fun A ↦ P A ∧ Q A) := fun _ _ h ha ↦ ⟨hp h ha.1, hq h ha.2⟩
  have law : LatticeLaw (squareFK m) := by
    let _ : DecidableEq (Edge m) := Classical.typeDecidableEq _
    exact (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  apply (mul_le_mul_of_nonneg_right (sub_nonneg.mp (law.cov_nonneg hp hq))
    (event_nonneg _ R)).trans
  apply (sub_nonneg.mp (law.cov_nonneg hpq hr)).trans
  exact square_imp fun A ha ↦ join A ha.1.1 ha.1.2 ha.2

private theorem arm_end {y : Vertex m} (hy : (shellRadius (2*n) : ℤ) ≤ y.val.1) :
    2*(n : ℝ) ≤ ‖squarePoint 0 y.val‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  have h : 2 * (n : ℤ) ≤ y.val.1 := by unfold shellRadius at hy; omega
  have hr : 2 * (n : ℝ) ≤ (y.val.1 : ℝ) := by exact_mod_cast h
  simpa [squarePoint] using hr

private theorem FreeRings.short_box (h : FreeRings δ N m) (hn : 24 ≤ n)
    (hN : N ≤ n) (hm : 4*n ≤ m) : δ ≤ event (squareFK m) (shortArm n m) := by
  let B := Band.of_pos m (show 0 < (n : ℝ) by exact_mod_cast (show 0 < n by omega))
  exact (h.short B hn hN hm).trans (B.low_le_squareFK (shortArm_mono n m))

private theorem FreeRings.double (h : FreeRings δ N m) (hd : 0 < δ)
    (hn : 24 ≤ n) (hN : N ≤ n) (hM : 2*n ≤ M) (hm : 4*M ≤ m)
    {a : ℝ} (ha : a ≤ event (squareFK m) ((cross n M).atBox m)) :
    a * δ * δ ≤ event (squareFK m) ((cross n (2*M)).atBox m) := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hh : (n : ℝ) ≤ ((M/2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ M/2 by omega)
  have hh' : 2 * ((M/2 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.mul_div_le M 2
  let B := Band.of_pos m hp
  have hf := (h.low (n := M/2) B (by omega) (by omega) (by linarith)).trans
    (B.low_le_squareFK (success_mono _ _ _))
  have hs := h.short_box (n := M) (by omega) (by omega) hm
  refine (mul_le_mul (mul_le_mul ha hf hd.le (event_nonneg _ _)) hs hd.le
    (mul_nonneg (event_nonneg _ _) (event_nonneg _ _))).trans ?_
  apply square_product ((cross _ _).mono _) (success_mono _ _ _) (shortArm_mono M m)
  rintro A hc hg ⟨x, y, hx, hy, hxy⟩
  have hr := (shellRadius_sq (M/2)).trans ((sq_le_sq₀ (by positivity) hp.le).mpr hh')
  have hl : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨C, hi, ho, hw⟩ := squareFlood_cut (hl.trans_le hh) hp hr hg
  obtain ⟨z, hz, w, hw', hzw⟩ :=
    (outer_cross_box (show (n : ℝ) ≤ M by linarith) A).mp hc
  have h₁ := hw.crossing_anchor (hi (lt_of_lt_of_le hz hh)) (fun ht ↦ hw' (ho ht)) hzw
  have hy' := arm_end hy
  have h₂ := hw.crossing_anchor (hi hx)
    (fun ht ↦ not_lt.mpr hy' (lt_of_lt_of_le (ho ht) (show (M : ℝ) ≤ 2*M by linarith))) hxy
  refine ⟨z.val, y.val, hz, hy', (global_reachable m A z y).mpr ?_⟩
  exact Eq.trans h₁ (Eq.trans (Eq.symm h₂) hxy)

/-- A free ring bound at all the intervening scales gives a power lower bound on
the probability of crossing the dyadic annulus. -/
theorem FreeRings.radial (h : FreeRings δ N m) (hd : 0 < δ) (hn : 24 ≤ n) (hN : N ≤ n)
    (k : ℕ) (hk : 0 < k) (hm : 4 * (2^k*n) ≤ m) :
    δ^(2*k) ≤ event (squareFK m) ((cross n ((2 : ℝ)^k*n)).atBox m) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : k = 0
    · subst k
      simp only [pow_one, zero_add, mul_one] at hm ⊢
      have hs := h.short_box hn hN (by omega)
      have h1 : δ ≤ 1 := by
        refine hs.trans (le_trans ?_ ((squareFK m).expect_const (1 : ℝ)).le)
        exact (squareFK m).expect_mono fun _ ↦ by split <;> simp
      refine (pow_le_of_le_one hd.le h1 (by decide : (2 : ℕ) ≠ 0)).trans (hs.trans ?_)
      apply square_imp
      rintro A ⟨x, y, hx, hy, hxy⟩
      have hh : ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n/2 ≤ n by omega)
      exact ⟨x.val, y.val, lt_of_lt_of_le hx hh, arm_end hy, (global_reachable m A x y).mpr hxy⟩
    have hM : 2*n ≤ 2^k*n := by
      have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k by omega)
      exact Nat.mul_le_mul_right n (by simpa using hp)
    rw [pow_succ', mul_assoc] at hm
    have hc := ih (by omega) (by omega)
    have ha : δ^(2*k) ≤ event (squareFK m) ((cross n ((2^k*n : ℕ) : ℝ)).atBox m) := by
      push_cast
      exact hc
    rw [Nat.mul_succ, pow_add, sq δ, ← mul_assoc, pow_succ', mul_assoc (2 : ℝ)]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      h.double hd hn hN hM (by omega) ha

end StatMech.ThreeState.SquareBox.Increasing
