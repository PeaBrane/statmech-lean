module

public import StatMech.Percolation.Irregular.Base

/-!
# All levels at one scale

At the scale `s` with the parameter `q` the windows have radius `2 ^ (s - 2)`, a point is rich if
its cluster in its window has at least `2 ^ (s - q)` points, and the blocks have the margin
`2 ^ (s + 6 q)`. The mean loss is small for the lengths from `2 ^ (s + q)` to `2 ^ (s + 2 q)` by the
estimate of the lowest level. The step from one length to the next is used at most `5 q` times, up
to the length `2 ^ (s + 6 q + 1)` (`Scale.away_le`).
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Chain
open Hidden (prob prob_mono prob_nonneg)

/-- The bound for a sequence that grows by a factor `1 + ε` and a term `δ` in each step. -/
theorem recursion_le {x : ℕ → ℝ} {i₀ i₁ : ℕ} {X₀ δ ε : ℝ} (hX₀ : 0 ≤ X₀) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h₀ : ∀ i, i₀ ≤ i → i ≤ i₁ → x i ≤ X₀) (t : ℕ)
    (h : ∀ i, i₁ ≤ i → i < i₁ + t → ∀ X, (∀ j, i₀ ≤ j → j ≤ i → x j ≤ X) →
      x (i + 1) ≤ (1 + ε) * X + δ) :
    ∀ i, i₀ ≤ i → i ≤ i₁ + t → x i ≤ (1 + ε) ^ t * (X₀ + t * δ) := by
  induction t with
  | zero => simpa using h₀
  | succ t ih =>
    have ih := ih fun i h₁ h₂ ↦ h i h₁ (by omega)
    have hp : 1 ≤ (1 + ε) ^ (t + 1) := one_le_pow₀ (by linarith)
    have hstep : (1 + ε) * ((1 + ε) ^ t * (X₀ + t * δ)) + δ ≤
        (1 + ε) ^ (t + 1) * (X₀ + (t + 1 : ℕ) * δ) := by
      rw [pow_succ] at hp ⊢
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hp hδ]
    intro i h₁ h₂
    rcases Nat.lt_or_ge i (i₁ + t + 1) with h₃ | h₃
    · refine (ih i h₁ (by omega)).trans (le_trans ?_ hstep)
      have : 0 ≤ (1 + ε) ^ t * (X₀ + t * δ) := by positivity
      nlinarith
    · obtain rfl : i = i₁ + t + 1 := by omega
      exact (h (i₁ + t) (by omega) (by omega) _ ih).trans hstep

/-- The bound for the probability that a block is not regular. -/
def rough (ϑ : ℝ) (s q : ℕ) : ℝ := (6 * q + 3 : ℕ) * 2 ^ (6 * q + 3) *
  ((2 ^ s : ℕ) * (2 * Real.exp (-(2 * (ϑ / 100) ^ 2 * (2 ^ (q - 1) : ℕ)))))

theorem rough_nonneg (ϑ : ℝ) (s q : ℕ) : 0 ≤ rough ϑ s q := by
  unfold rough
  positivity

/-- The conditions on the scale and on the constants. -/
structure Scale (K : ℕ → ℝ≥0) (β : ℝ≥0) (τ μ ε : ℝ) (s q : ℕ) : Prop where
  one_le : 1 ≤ q
  add_le : q + 2 ≤ s
  τ_pos : 0 < τ
  τ_le : 25 * τ ≤ richness K (2 ^ (s - 2)) (2 ^ (s - q))
  short : 4 ≤ τ ^ 2 / 8 * 2 ^ q
  large : 64 * Joining.cutoff τ ^ 2 ≤ β
  large' : 128 * Joining.cutoff τ * Real.exp (Joining.cutoff τ) ≤ β * τ
  decay : 3 * Real.exp (-(τ ^ 2 / 16 * β)) ≤ 1 / 2
  μ_pos : 0 < μ
  short' : 4 ≤ μ ^ 2 / 2 * 2 ^ q
  one_le_β : 1 ≤ β
  one_le_mul : 1 ≤ β * μ
  β_le : (β : ℝ) ≤ 2 ^ s
  heavy : ∀ d : ℕ, 2 ^ s ≤ d → 4 / 3 * β / (d : ℝ) ^ 2 ≤ K d
  ε_nonneg : 0 ≤ ε
  gain : 4 * μ + 144 / (√(β * μ) * μ ^ 2) + 72 * Real.exp (-(τ ^ 2 / 16 * β)) ≤
    ε * (Joining.defect τ * (24 * τ))

namespace Scale

variable {K : ℕ → ℝ≥0} {β : ℝ≥0} {τ μ ε : ℝ} {s q : ℕ} (H : Scale K β τ μ ε s q)
include H

theorem richness_pos : 0 < richness K (2 ^ (s - 2)) (2 ^ (s - q)) := by
  linarith [H.τ_le, H.τ_pos]

theorem two_mul_radius : 2 * 2 ^ (s - 2) < 2 ^ s := by
  have h := H.add_le
  rw [← pow_succ']
  exact Nat.pow_lt_pow_right one_lt_two (by omega)

omit H in
theorem radius_le (j : ℕ) : 2 ^ (s - 2) ≤ 2 ^ (s + j) :=
  Nat.pow_le_pow_right two_pos (by omega)

/-- Most blocks have enough rich points. -/
theorem prob_few_le {N o i : ℕ} (hi : s + q ≤ i) (h₁ : 2 ^ (s - 2) ≤ o)
    (h₂ : o + 2 ^ i + 2 ^ (s - 2) ≤ N) : prob (rate K N) (fun ω ↦
      cnt (rich (2 ^ (s - 2)) (2 ^ (s - q)) ω) o (2 ^ i) <
        richness K (2 ^ (s - 2)) (2 ^ (s - q)) / 2 * (2 ^ i : ℕ)) ≤
      rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q := by
  have hϑ := H.richness_pos
  set ϑ := richness K (2 ^ (s - 2)) (2 ^ (s - q)) with hϑdef
  have he : 2 ^ i = 2 ^ s * 2 ^ (i - s) := by
    rw [← pow_add]
    congr 1
    omega
  have h₃ := prob_cnt_le (K := K) (n := 2 ^ (s - q)) (T := 2 ^ (i - s)) (N := N) (o := o)
    H.two_mul_radius h₁ (by rwa [← he]) (half_pos hϑ).le
  rw [← he, ← hϑdef] at h₃
  refine (prob_mono fun ω hω ↦ ?_).trans (h₃.trans ?_)
  · refine lt_of_lt_of_le ?_ (neg_le_abs _)
    linarith
  · unfold rough
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (by omega)) (one_le_pow₀ (by norm_num))))
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg ?_)) (by norm_num)) (Nat.cast_nonneg _)
    have h₄ : ((2 ^ (q - 1) : ℕ) : ℝ) ≤ (2 ^ (i - s) : ℕ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right two_pos (by omega))
    have h₅ : (ϑ / 100) ^ 2 ≤ (ϑ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    gcongr

/-- The bound for the lowest levels. -/
def base (K : ℕ → ℝ≥0) (s q : ℕ) : ℝ :=
  4 / richness K (2 ^ (s - 2)) (2 ^ (s - q)) * (416 / 2 ^ q +
    8 * meager K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 5 * q)) (2 ^ (s + 4 * q))) +
  rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q

theorem base_nonneg : 0 ≤ base K s q := by
  have h₁ := H.richness_pos
  have h₂ := meager_nonneg K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 5 * q)) (2 ^ (s + 4 * q))
  have h₃ := rough_nonneg (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q
  unfold base
  positivity

theorem away_le_base {i : ℕ} (h₁ : s + q ≤ i) (h₂ : i ≤ s + 2 * q) :
    away K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 6 * q)) (2 ^ i) ≤ base K s q := by
  have hq := H.one_le
  have hϑ := H.richness_pos
  have hβ : (1 : ℝ) ≤ β := NNReal.coe_le_coe.mpr H.one_le_β
  have hr : 2 ^ (s - 2) ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
  have hbig : 16 * 2 ^ i ≤ 2 ^ (s + 6 * q) := by
    rw [show 16 = 2 ^ 4 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hM : ((2 ^ i : ℕ) : ℝ) * 2 ^ q * 2 ^ q ≤ (2 ^ (s + 4 * q) : ℕ) := by
    have : 2 ^ i * 2 ^ q * 2 ^ q ≤ 2 ^ (s + 4 * q) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    exact_mod_cast this
  have h2q : (2 : ℝ) ≤ 2 ^ q := by
    simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hq
  have hn₀ : (0 : ℝ) < (2 ^ i : ℕ) := by positivity
  have hM₀ : (0 : ℝ) < (2 ^ (s + 4 * q) : ℕ) := by positivity
  have hnM : 2 * ((2 ^ i : ℕ) : ℝ) ≤ β * (2 ^ (s + 4 * q) : ℕ) := by
    have h₃ := mul_le_mul_of_nonneg_left h2q hn₀.le
    have h₄ : ((2 ^ i : ℕ) : ℝ) * 2 ^ q ≤ (2 ^ i : ℕ) * 2 ^ q * 2 ^ q :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have h₅ := le_mul_of_one_le_left hM₀.le hβ
    linarith
  have hq₀ : (0 : ℝ) < 2 ^ q := by positivity
  have key := away_base_le (N := 2 ^ (s + 6 * q)) (n := 2 ^ i) (M := 2 ^ (s + 4 * q)) (L := 2 ^ s)
    (M' := 2 ^ (s - q)) (R' := 2 ^ (s + 5 * q)) (K := K) (β := β) (radius_le _)
    (by positivity) (Nat.pow_le_pow_right two_pos (by omega)) (one_pos.trans_le H.one_le_β)
    (H.β_le.trans (by
      push_cast
      exact pow_le_pow_right₀ one_le_two (by omega))) (by positivity) H.heavy hnM
    (half_pos hϑ) le_rfl (by omega) fun o h₃ h₄ ↦ H.prob_few_le h₁ h₃ h₄
  refine key.trans (add_le_add_left ?_ _)
  rw [show 2 / (richness K (2 ^ (s - 2)) (2 ^ (s - q)) / 2) =
    4 / richness K (2 ^ (s - 2)) (2 ^ (s - q)) by field_simp; norm_num]
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
  have h₃ : √((2 ^ i : ℕ) / (β * (2 ^ (s + 4 * q) : ℕ))) ≤ 1 / 2 ^ q := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h₄ : ((2 ^ (s + 5 * q) : ℕ) : ℝ) / (2 ^ (s + 6 * q) : ℕ) = 1 / 2 ^ q := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    ring
  rw [h₄]
  have h₅ : (416 : ℝ) / 2 ^ q = 400 * (1 / 2 ^ q) + 16 * (1 / 2 ^ q) := by ring
  rw [h₅]
  linarith

/-- The step from the length `2 ^ i` to the next one. -/
theorem away_succ_le {i : ℕ} (h₁ : s + 2 * q ≤ i) (h₂ : i ≤ s + 6 * q) {X : ℝ}
    (hX : ∀ j, s + q ≤ j → j ≤ i →
      away K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 6 * q)) (2 ^ j) ≤ X) :
    away K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 6 * q)) (2 ^ (i + 1)) ≤ (1 + ε) * X +
      (rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q + (1 / 2) ^ q) := by
  have hq := H.one_le
  have hs := H.add_le
  have hτ := H.τ_pos
  have hϑ := H.richness_pos
  have hη := Joining.defect_pos τ
  have hX₀ : 0 ≤ X := (away_nonneg _ _ _ _ _).trans (hX i (by omega) le_rfl)
  set Γ := i + 1 - (s + q) with hΓ
  set m := 2 ^ s * 2 ^ (q - 1) with hm
  have hm' : m = 2 ^ (s + q - 1) := by
    rw [hm, ← pow_add]
    congr 1
    omega
  have hmr : (m : ℝ) * 2 = 2 ^ s * 2 ^ q := by
    rw [hm]
    push_cast
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hq]
  have hs₀ : (0 : ℝ) < 2 ^ s := by positivity
  have hpow {b : ℕ} (hb : b < Γ) : m * 2 ^ (Γ - b) = 2 ^ (i - b) := by
    rw [hm', ← pow_add]
    congr 1
    omega
  have htop : m * 2 ^ Γ + m * 2 ^ Γ = 2 ^ (i + 1) := by
    have := hpow (show 0 < Γ by omega)
    rw [Nat.sub_zero, Nat.sub_zero] at this
    rw [this, pow_succ]
    ring
  have key := away_add_le (K := K) (n := 2 ^ (s - q)) (W := 2 ^ (s + 6 * q)) (Γ := Γ) (m := m)
    (β := β) (τ := τ) (ϑ := richness K (2 ^ (s - 2)) (2 ^ (s - q))) (μ := μ) (X := X)
    H.two_mul_radius (radius_le _) (fun N ↦ ?_) (by omega) H.heavy H.μ_pos ?_ H.one_le_mul ?_
    fun b hb ↦ ?_
  · rw [htop] at key
    refine key.trans ?_
    have h₃ : prob (rate K (2 ^ (i + 1) + 2 * 2 ^ (s + 6 * q))) (fun ω ↦ ¬Regular
        (rich (2 ^ (s - 2)) (2 ^ (s - q)) ω) (richness K (2 ^ (s - 2)) (2 ^ (s - q))) m Γ
          (2 ^ (s + 6 * q))) ≤ rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q := by
      refine (prob_not_regular_le H.two_mul_radius (radius_le _) ?_).trans ?_
      · have h₄ : len (2 ^ s * 2 ^ (q - 1)) Γ 0 = 2 ^ (i + 1) := by
          rw [← hm, len, Nat.sub_zero, pow_succ, ← htop]
          ring
        have := radius_le (s := s) (6 * q)
        rw [h₄]
        omega
      · unfold rough
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity))
          (by positivity)
        · exact_mod_cast (by omega : Γ + 1 ≤ 6 * q + 3)
        · exact pow_le_pow_right₀ one_le_two (by omega)
    have h₄ : (4 * μ + 144 / (√(β * μ) * μ ^ 2) + 72 * Real.exp (-(τ ^ 2 / 16 * β))) *
        (X / (Joining.defect τ * (99 / 100 * richness K (2 ^ (s - 2)) (2 ^ (s - q))))) ≤ ε * X := by
      have h₅ : Joining.defect τ * (24 * τ) ≤
          Joining.defect τ * (99 / 100 * richness K (2 ^ (s - 2)) (2 ^ (s - q))) :=
        mul_le_mul_of_nonneg_left (by linarith [H.τ_le]) hη.le
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      calc _ ≤ ε * (Joining.defect τ * (24 * τ)) * X := mul_le_mul_of_nonneg_right H.gain hX₀
        _ ≤ ε * (Joining.defect τ * (99 / 100 * richness K (2 ^ (s - 2)) (2 ^ (s - q)))) * X :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ H.ε_nonneg) hX₀
        _ = _ := by ring
    have h₅ : (3 * Real.exp (-(τ ^ 2 / 16 * β))) ^ Γ ≤ (1 / 2) ^ q :=
      (pow_le_pow_left₀ (by positivity) H.decay Γ).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    linarith
  · exact {
      local_ := fun ω ω' h ↦ rich_congr H.two_mul_radius h
      pos := by positivity
      τ_pos := hτ
      τ_le := H.τ_le
      short := by
        have := mul_le_mul_of_nonneg_left H.short hs₀.le
        push_cast
        linear_combination this / 2 - τ ^ 2 / 16 * hmr
      large := H.large
      large' := H.large'
      decay := H.decay }
  · have := mul_le_mul_of_nonneg_left H.short' hs₀.le
    push_cast
    linear_combination this / 2 - μ ^ 2 / 4 * hmr
  · refine H.β_le.trans ?_
    have h2q : (2 : ℝ) ≤ 2 ^ q := by
      simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hq
    nlinarith
  · rw [hpow hb]
    exact hX _ (by omega) (by omega)

/-- **All levels.** The mean loss of the largest blocks. -/
theorem away_le : away K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 6 * q)) (2 ^ (s + 6 * q + 1)) ≤
    (1 + ε) ^ (5 * q) * (base K s q + 5 * q *
      (rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q + (1 / 2) ^ q)) := by
  have hq := H.one_le
  have hδ : 0 ≤ rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q + (1 / 2 : ℝ) ^ q :=
    add_nonneg (rough_nonneg _ _ _) (by positivity)
  have key := recursion_le
    (x := fun i ↦ away K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 6 * q)) (2 ^ i))
    (i₀ := s + q) (i₁ := s + 2 * q) H.base_nonneg hδ H.ε_nonneg (fun i ↦ H.away_le_base) (4 * q + 1)
    (fun i h₁ h₂ X hX ↦ H.away_succ_le h₁ (by omega) hX) (s + 6 * q + 1) (by omega) (by omega)
  refine key.trans (mul_le_mul (pow_le_pow_right₀ (by linarith [H.ε_nonneg]) (by omega))
    (add_le_add_right (mul_le_mul_of_nonneg_right ?_ hδ) _)
    (add_nonneg H.base_nonneg (by positivity)) (pow_nonneg (by linarith [H.ε_nonneg]) _))
  exact_mod_cast (by omega : 4 * q + 1 ≤ 5 * q)

end Scale
end Chain
end StatMech.Excess
