module

public import StatMech.Percolation.Irregular.Sparse

/-!
# Sums of couplings that are large at sparse distances

Let `S` be a set of distances with `n ≥ m ^ (1 + a)` for all `m < n` in `S`, and let `J d` be at
most `d ^ (-1 + σ)` at the large distances in `S` (`Spiky`).

* `Spiky.longPart_le`: for `D` in `S` and `N ≤ D ^ ((1 + a) (1 - σ))` the distances in `S` above `D`
  contribute a bounded sum to `Φ(N)`.
* `Spiky.low_le`: the distances in `S` up to `D` contribute at most `D ^ (σ + o(1))` to `Φ(D)`.
* `Spiky.summable`: the couplings at the distances in `S` are summable.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset Filter Topology
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess
namespace Travel
open Chain (lg)
open Jump (crossing_nonneg)

variable {J K H : ℕ → ℝ≥0} {S : Set ℕ} {a σ : ℝ} {D N n₀ : ℕ}

/-! ### The two parts of the couplings -/

/-- The couplings at the distances in `S`. -/
def onSet (S : Set ℕ) (J : ℕ → ℝ≥0) (d : ℕ) : ℝ≥0 := if d ∈ S then J d else 0

theorem onSet_add (S : Set ℕ) (J : ℕ → ℝ≥0) : onSet Sᶜ J + onSet S J = J := by
  funext d
  by_cases h : d ∈ S <;> simp [onSet, h]

theorem onSet_le (S : Set ℕ) (J : ℕ → ℝ≥0) (d : ℕ) : onSet S J d ≤ J d := by
  unfold onSet
  split_ifs
  exacts [le_rfl, zero_le]

theorem summable_onSet (hJ : Summable J) (S : Set ℕ) : Summable (onSet S J) :=
  NNReal.summable_of_le (onSet_le S J) hJ

theorem crossing_add (hK : Summable K) (hH : Summable H) (N : ℕ) :
    crossing (K + H) N = crossing K N + crossing H N := by
  rw [crossing, crossing, crossing, ← (summable_min hK N).tsum_add (summable_min hH N)]
  refine tsum_congr fun d ↦ ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem longPart_add (hK : Summable K) (hH : Summable H) (D N : ℕ) :
    longPart (K + H) D N = longPart K D N + longPart H D N := by
  rw [longPart, longPart, longPart, ← (summable_long hK D N).tsum_add (summable_long hH D N)]
  refine tsum_congr fun d ↦ ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  split_ifs <;> ring

theorem longPart_le_crossing (hK : Summable K) (hD : 1 ≤ D) (N : ℕ) :
    longPart K D N ≤ crossing K N :=
  (longPart_anti hK N hD).trans (Chain.tsum_tail_le hK N)

/-! ### Sums over the sparse distances -/

/-- The constant for sums of the powers `d ^ (-1 + σ)`. -/
def spikeConst (σ : ℝ) : ℝ := 2 ^ (1 - σ) / (1 - (2 : ℝ) ^ (-(1 - σ)))

theorem spikeConst_nonneg (hσ : σ < 1) : 0 ≤ spikeConst σ := by
  have : (2 : ℝ) ^ (-(1 - σ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  exact div_nonneg (by positivity) (by linarith)

/-- The set `S` is sparse, and the couplings at its distances from `n₀` on are at most
`d ^ (-1 + σ)`. -/
structure Spiky (J : ℕ → ℝ≥0) (S : Set ℕ) (a σ : ℝ) (n₀ : ℕ) : Prop where
  pos : 0 < a
  lt_one : σ < 1
  one_le : 1 ≤ n₀
  two_le : 2 ≤ (n₀ : ℝ) ^ a
  sparse : ∀ m ∈ S, ∀ n ∈ S, m < n → (m : ℝ) ^ (1 + a) ≤ n
  spike : ∀ d, n₀ ≤ d → d ∈ S → (J d : ℝ) ≤ (d : ℝ) ^ (-1 + σ)

theorem Spiky.doubling (h : Spiky J S a σ n₀) {F : Finset ℕ} (hF : ∀ n ∈ F, n ∈ S ∧ n₀ ≤ n) :
    Doubling F := fun m hm n hn hmn ↦ by
  obtain ⟨hm₁, hm₂⟩ := hF m hm
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (h.one_le.trans hm₂)
  have h₁ := h.sparse m hm₁ n (hF n hn).1 hmn
  rw [Real.rpow_add hm₀, Real.rpow_one] at h₁
  have h₂ : 2 ≤ (m : ℝ) ^ a :=
    h.two_le.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm₂) h.pos.le)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hm₀.le
  have h₄ : (2 : ℝ) * m ≤ n := by linarith
  exact_mod_cast h₄

theorem Spiky.sum_le (h : Spiky J S a σ n₀) {F : Finset ℕ} {M : ℕ} (hM : n₀ ≤ M)
    (hF : ∀ n ∈ F, n ∈ S ∧ M ≤ n) :
    ∑ n ∈ F, (J n : ℝ) ≤ spikeConst σ * (M : ℝ) ^ (-(1 - σ)) := by
  refine (sum_le_sum fun n hn ↦ ?_).trans (sum_rpow_le (h.doubling fun n hn ↦
    ⟨(hF n hn).1, hM.trans (hF n hn).2⟩) (h.one_le.trans hM) (fun n hn ↦ (hF n hn).2)
      (show 0 < 1 - σ by linarith [h.lt_one]))
  rw [neg_sub, sub_eq_neg_add, neg_add_eq_sub, ← neg_add_eq_sub]
  exact h.spike n (hM.trans (hF n hn).2) (hF n hn).1

/-- The distances in `S` above a distance `D` in `S` contribute a bounded sum. -/
theorem Spiky.longPart_le (h : Spiky J S a σ n₀) (hD : n₀ ≤ D) (hDS : D ∈ S)
    (hN : (N : ℝ) ≤ (D : ℝ) ^ ((1 + a) * (1 - σ))) : longPart (onSet S J) D N ≤ spikeConst σ := by
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast h.one_le.trans hD
  have hD₀ : (0 : ℝ) < D := by linarith
  have ha := h.pos
  have hσ := h.lt_one
  set M := ⌈(D : ℝ) ^ (1 + a)⌉₊ with hM
  have hM₁ : (D : ℝ) ^ (1 + a) ≤ M := Nat.le_ceil _
  have hDM : D ≤ M := by
    have : (D : ℝ) ≤ (D : ℝ) ^ (1 + a) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hD₁ (show 1 ≤ 1 + a by linarith)
    exact_mod_cast this.trans hM₁
  refine Real.tsum_le_of_sum_le (fun d ↦ by simp only [Pi.zero_apply]; split_ifs <;> positivity)
    fun F ↦ ?_
  have h₁ : ∑ d ∈ F, (if D < d then ((min d N : ℕ) : ℝ) * onSet S J d else 0) ≤
      N * ∑ d ∈ F with d ∈ S ∧ D < d, (J d : ℝ) := by
    rw [mul_sum, sum_filter]
    refine sum_le_sum fun d _ ↦ ?_
    unfold onSet
    by_cases h₂ : d ∈ S ∧ D < d
    · rw [ite_eq_left h₂.2, ite_eq_left h₂, ite_eq_left h₂.1]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (J d).2
    · rw [ite_eq_right h₂]
      split_ifs with h₃ h₄
      exacts [absurd ⟨h₄, h₃⟩ h₂, by rw [NNReal.coe_zero, mul_zero], le_rfl]
  have h₂ := h.sum_le (F := {d ∈ F | d ∈ S ∧ D < d}) (hD.trans hDM) fun d hd ↦ by
    obtain ⟨-, h₂, h₃⟩ := mem_filter.mp hd
    exact ⟨h₂, Nat.ceil_le.mpr (h.sparse D hDS d h₂ h₃)⟩
  have h₃ : (N : ℝ) * (M : ℝ) ^ (-(1 - σ)) ≤ 1 := by
    have h₄ : (M : ℝ) ^ (-(1 - σ)) ≤ ((D : ℝ) ^ ((1 + a) * (1 - σ)))⁻¹ := by
      rw [← Real.rpow_neg hD₀.le, ← mul_neg, Real.rpow_mul hD₀.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hM₁ (by linarith)
    calc _ ≤ (D : ℝ) ^ ((1 + a) * (1 - σ)) * ((D : ℝ) ^ ((1 + a) * (1 - σ)))⁻¹ :=
          mul_le_mul hN h₄ (by positivity) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  calc _ ≤ (N : ℝ) * (spikeConst σ * (M : ℝ) ^ (-(1 - σ))) :=
        h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
    _ = spikeConst σ * (N * (M : ℝ) ^ (-(1 - σ))) := by ring
    _ ≤ spikeConst σ * 1 := mul_le_mul_of_nonneg_left h₃ (spikeConst_nonneg hσ)
    _ = spikeConst σ := mul_one _

/-- The distances in `S` up to `D` contribute at most `D ^ (σ + o(1))` to `Φ(D)`. -/
theorem Spiky.low_le (h : Spiky J S a σ n₀) (hσ : 0 ≤ σ) (D : ℕ) :
    ∑ d ∈ range D, ((d + 1 : ℕ) : ℝ) * onSet S J (d + 1) ≤
      ∑ d ∈ range n₀, ((d + 1 : ℕ) : ℝ) * onSet S J (d + 1) + lg D * (D : ℝ) ^ σ := by
  set G : Finset ℕ := {d ∈ range D | n₀ ≤ d + 1 ∧ d + 1 ∈ S} with hG
  have h₁ (d : ℕ) (hd : d ∈ range D) : ((d + 1 : ℕ) : ℝ) * onSet S J (d + 1) ≤
      (if d < n₀ then ((d + 1 : ℕ) : ℝ) * onSet S J (d + 1) else 0) +
        if n₀ ≤ d + 1 ∧ d + 1 ∈ S then (D : ℝ) ^ σ else 0 := by
    by_cases h₂ : d < n₀
    · rw [ite_eq_left h₂]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    rw [ite_eq_right h₂, zero_add]
    by_cases h₃ : d + 1 ∈ S
    swap
    · rw [onSet, ite_eq_right h₃, NNReal.coe_zero, mul_zero]
      split_ifs <;> positivity
    rw [ite_eq_left ⟨by omega, h₃⟩, onSet, ite_eq_left h₃]
    have hd₀ : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    calc ((d + 1 : ℕ) : ℝ) * J (d + 1) ≤ (d + 1 : ℕ) * ((d + 1 : ℕ) : ℝ) ^ (-1 + σ) :=
          mul_le_mul_of_nonneg_left (h.spike _ (by omega) h₃) hd₀.le
      _ = ((d + 1 : ℕ) : ℝ) ^ σ := by
          rw [Real.rpow_add hd₀, Real.rpow_neg_one, mul_inv_cancel_left₀ hd₀.ne']
      _ ≤ (D : ℝ) ^ σ := Real.rpow_le_rpow hd₀.le (Nat.cast_le.mpr (mem_range.mp hd)) hσ
  refine (sum_le_sum h₁).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun d hd ↦ mem_range.mpr (mem_filter.mp hd).2)
      fun d _ _ ↦ by positivity
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    rw [← card_image_of_injective _ (add_left_injective 1)]
    refine (h.doubling (F := G.image (· + 1)) fun n hn ↦ ?_).card_le (fun n hn ↦ ?_) fun n hn ↦ ?_
    all_goals
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hn
      obtain ⟨h₂, h₃, h₄⟩ := mem_filter.mp hd
      have := mem_range.mp h₂
    exacts [⟨h₄, h₃⟩, by omega, by omega]

/-- The couplings at the sparse distances are summable. -/
theorem Spiky.summable (h : Spiky J S a σ n₀) : Summable (onSet S J) := by
  rw [← NNReal.summable_coe]
  refine summable_of_sum_le (c := ∑ d ∈ range n₀, (J d : ℝ) +
    spikeConst σ * (n₀ : ℝ) ^ (-(1 - σ))) (fun d ↦ (onSet S J d).2) fun F ↦ ?_
  have h₁ := h.sum_le (F := {d ∈ F | d ∈ S ∧ n₀ ≤ d}) le_rfl fun d hd ↦ (mem_filter.mp hd).2
  refine le_trans ?_ (add_le_add_right h₁ _)
  rw [sum_filter]
  calc ∑ d ∈ F, (onSet S J d : ℝ) ≤ ∑ d ∈ F, ((if d < n₀ then (J d : ℝ) else 0) +
        if d ∈ S ∧ n₀ ≤ d then (J d : ℝ) else 0) := sum_le_sum fun d _ ↦ by
        by_cases h₂ : d ∈ S
        · rcases Nat.lt_or_ge d n₀ with h₃ | h₃
          · rw [onSet, ite_eq_left h₂, ite_eq_left h₃]
            exact le_add_of_nonneg_right (by split_ifs <;> positivity)
          · rw [onSet, ite_eq_left h₂, ite_eq_right h₃.not_gt, ite_eq_left ⟨h₂, h₃⟩]
            exact (zero_add _).ge
        · rw [onSet, ite_eq_right h₂, NNReal.coe_zero]
          split_ifs <;> positivity
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter]
        refine add_le_add_left ?_ _
        exact sum_le_sum_of_subset_of_nonneg (fun d hd ↦ mem_range.mpr (mem_filter.mp hd).2)
          fun d _ _ ↦ (J d).2

end Travel
end StatMech.Excess
