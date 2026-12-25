module

public import StatMech.Percolation.Irregular.Travel

/-!
# Large clusters stay near their points

Let `K` be summable with `d² K d → ∞` and with an infinite cluster. A cluster with at least `n`
points on the line usually has `n` points in a window of radius `N`, if `n` is much smaller than `N`
and the couplings beyond a length `D` are weak (`exists_real_sdiff_le`). The bound is a multiple of
`(M * Φ(N) + n * ∑_{d > D} min d N * K d + n * Φ(D) * √(D / M)) / N` for all `M ≥ 4 D`.

This is the content of Corollary 3.2 of Y. R. Pei, *Continuity for one-dimensional percolation with
irregular couplings heavier than the inverse square*, <https://doi.org/10.5281/zenodo.25610510>.
Here all the constants of `real_sdiff_le` are chosen.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset MeasureTheory Filter Topology
open Peapods.LongRange (Config)
open StatMech.Network (openBonds)
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess
namespace Travel
open Chain (richness meager)
open Jump (crossing_mono crossing_nonneg)

variable {K : ℕ → ℝ≥0} {D M X Z m n : ℕ}

/-! ### The choice of the constants -/

theorem richness_eq (K : ℕ → ℝ≥0) (R n : ℕ) : richness K R n = boxMean K (large n) R := by
  refine (lineLaw_see K (0 - R) (2 * R + 1) fun ξ ↦
    n ≤ size (interval (2 * R + 1)) (openBonds ξ) (center R)).trans ?_
  unfold boxMean siteMean large
  congr 1
  funext ω
  split_ifs <;> rfl

theorem rich_subset_largeAt (R n : ℕ) : Rich R n 0 ⊆ LargeAt n := fun ω hω ↦ by
  rw [largeAt_eq_iUnion]
  refine Set.mem_iUnion.mpr ⟨R, ?_⟩
  have h : n ≤ size (interval (2 * R + 1)) (openBonds (see (0 - R) (2 * R + 1) ω)) (center R) := hω
  rwa [zero_sub] at h

theorem theta_le_largeAt (K : ℕ → ℝ≥0) (n : ℕ) : theta K ≤ (lineLaw K).real (LargeAt n) := by
  rw [lineLaw_largeAt]
  exact theta_le_large K n

/-- A window and a size for which the rich points have a positive density, and few of them have a
finite cluster. -/
theorem exists_dense (hθ : 0 < theta K) : ∃ L₀ m₀ : ℕ, theta K / 2 ≤ richness K L₀ m₀ ∧
    (lineLaw K).real (LargeAt m₀) ≤ theta K + theta K / 2048 := by
  obtain ⟨m₀, hm₀⟩ := ((tendsto_large K).eventually_le_const
    (show theta K < theta K + theta K / 2048 by linarith)).exists
  obtain ⟨L₀, hL₀⟩ := ((tendsto_boxMean (K := K) (large_mono m₀)
    (large_le_one m₀)).eventually_const_le
      (show theta K / 2 < _ by linarith [theta_le_large K m₀])).exists
  exact ⟨L₀, m₀, by rwa [richness_eq], by rwa [lineLaw_largeAt]⟩

theorem meager_le_of_dense (hK : Summable K) {L₀ m₀ : ℕ} (hm₀ : m₀ ≤ n)
    (h : (lineLaw K).real (LargeAt m₀) ≤ theta K + theta K / 2048) (hZ : 0 < Z) :
    meager K L₀ m₀ Z n ≤ theta K / 2048 + 2 * n * crossing K Z / Z := by
  have h₁ : (lineLaw K).real (LargeAt m₀ \ LargeAt n) ≤ theta K / 2048 := by
    rw [measureReal_sdiff (largeAt_antitone hm₀) (measurableSet_largeAt n)]
    linarith [theta_le_largeAt K n]
  refine le_trans (measureReal_mono fun ω hω ↦ ?_) ((measureReal_union_le _ _).trans
    (add_le_add h₁ (Chain.real_largeAt_sdiff_le hK hZ n)))
  by_cases h : ω ∈ LargeAt n
  · exact .inr ⟨h, hω.2⟩
  · exact .inl ⟨rich_subset_largeAt L₀ m₀ hω.1, h⟩

/-- Intervals of length `D` with few points in very large clusters are unlikely. -/
theorem real_few_le_of_dense (hK : Summable K) (hθ : 0 < theta K) {L₀ m₀ : ℕ} {U : ℝ}
    (h₁ : theta K / 2 ≤ richness K L₀ m₀)
    (h₂ : (lineLaw K).real (LargeAt m₀) ≤ theta K + theta K / 2048) (hU : 1 ≤ U) (hM : 0 < M)
    (hm₀ : m₀ ≤ 2 * M) (hD : 4096 * (2 * L₀ + 1) / theta K ^ 2 ≤ D) (hL : L₀ ≤ Z)
    (hZ : 8192 / theta K * (M * U) ≤ Z) (hΦ : crossing K Z ≤ U)
    (hm : (m : ℝ) ≤ theta K * D / 16) :
    (lineLaw K).real {ω | Few D Z (2 * M) (2 * m) ω} ≤ 1 / 64 := by
  set θ := theta K with hθdef
  set ϑ := richness K L₀ m₀ with hϑdef
  have hϑ : 0 < ϑ := by linarith
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hZ' : (0 : ℝ) < Z := lt_of_lt_of_le (by positivity) hZ
  have hD' : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have h₃ : 8 * (2 * (L₀ : ℝ) + 1) / (ϑ ^ 2 * D) ≤ 1 / 128 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hD
    have h₄ : θ ^ 2 / 4 ≤ ϑ ^ 2 := by nlinarith
    have h₅ := mul_le_mul_of_nonneg_right h₄ hD'.le
    linarith
  have h₄ : 2 * ((2 * M : ℕ) : ℝ) * crossing K Z / Z ≤ θ / 2048 := by
    rw [div_le_iff₀ hZ']
    have h₅ : 4 * (M * U) = θ / 2048 * (8192 / θ * (M * U)) := by
      field_simp
      norm_num
    have h₆ := mul_le_mul_of_nonneg_left hZ (show 0 ≤ θ / 2048 by positivity)
    have h₇ := mul_le_mul_of_nonneg_left hΦ hM'.le
    push_cast
    linarith
  have h₅ : 4 / ϑ * meager K L₀ m₀ Z (2 * M) ≤ 1 / 128 := by
    have h₆ := meager_le_of_dense hK (L₀ := L₀) hm₀ h₂ (Nat.cast_pos.mp hZ')
    have h₇ : 4 / ϑ ≤ 8 / θ := by
      rw [div_le_div_iff₀ hϑ hθ]
      linarith
    calc 4 / ϑ * meager K L₀ m₀ Z (2 * M) ≤ 8 / θ * (θ / 1024) :=
          mul_le_mul h₇ (by linarith) (Chain.meager_nonneg _ _ _ _ _) (by positivity)
      _ = 1 / 128 := by
          field_simp
          norm_num
  refine (real_few_le (Nat.cast_pos.mp hD') hL hϑ ?_).trans (by linarith)
  push_cast
  nlinarith

/-- **Large clusters stay near their points.** The bound holds for all the lengths `D`, `M`, `X` and
all the sizes `n`, with one constant for the kernel. -/
theorem exists_real_sdiff_le (hK : Summable K)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop atTop) (hθ : 0 < theta K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ (D M X n : ℕ) (U : ℝ), D₀ ≤ D → 4 * D ≤ M → 1 ≤ U →
      crossing K (4 * X) ≤ U → 0 < X → C * n ≤ X →
      (lineLaw K).real (LargeAt n \ Rich (4 * X) n 0) ≤
        C * ((M * U + n * longPart K D (4 * X) + n * crossing K D * √(D / M)) / X) := by
  obtain ⟨L₀, m₀, h₁, h₂⟩ := exists_dense hθ
  set θ := theta K with hθdef
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hheavy.eventually_ge_atTop (4 / 3))
  set a := 8192 / θ with ha
  have ha₀ : 0 < a := by positivity
  set C := 4 + 2048 * (2 * a + 4) + 4 * (a + 2) + 32 + 819200 / θ + 128 / θ with hC
  have h819 : 0 < 819200 / θ := by positivity
  have h128 : 0 < 128 / θ := by positivity
  refine ⟨C, by linarith, max (max (max 1 d₀) (max L₀ m₀))
    (max ⌈4096 * (2 * (L₀ : ℝ) + 1) / θ ^ 2⌉₊ ⌈16 / θ⌉₊), by simp, ?_⟩
  intro D M X n U hD₀ hDM hU hΦ hX hCn
  simp only [max_le_iff, Nat.ceil_le] at hD₀
  obtain ⟨⟨⟨hD, hd⟩, hL, hm₀⟩, hD₁, hD₂⟩ := hD₀
  have hX' : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hM : 0 < M := by omega
  have hM' : 4 * (D : ℝ) ≤ M := by exact_mod_cast hDM
  have hMU : (M : ℝ) ≤ M * U := le_mul_of_one_le_right (by linarith) hU
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hl := longPart_nonneg K D (4 * X)
  have hc := crossing_nonneg K D
  set T₁ : ℝ := M * U / X with hT₁
  set T₂ : ℝ := n * longPart K D (4 * X) / X with hT₂
  set T₃ : ℝ := n * crossing K D * √(D / M) / X with hT₃
  have hT₁₀ : 0 ≤ T₁ := by positivity
  have hT₂₀ : 0 ≤ T₂ := by positivity
  have hT₃₀ : 0 ≤ T₃ := by positivity
  have hsum : (M * U + n * longPart K D (4 * X) + n * crossing K D * √(D / M)) / X =
      T₁ + T₂ + T₃ := by
    rw [add_div, add_div]
  rw [hsum]
  -- It is enough to bound each term with its own part of the constant.
  suffices h : (lineLaw K).real (LargeAt n \ Rich (4 * X) n 0) ≤
      (4 + 2048 * (2 * a + 4) + 4 * (a + 2)) * T₁ + 32 * T₂ + 819200 / θ * T₃ by
    refine h.trans ?_
    have e₁ : (4 + 2048 * (2 * a + 4) + 4 * (a + 2)) * T₁ ≤ C * T₁ :=
      mul_le_mul_of_nonneg_right (by linarith) hT₁₀
    have e₂ : 32 * T₂ ≤ C * T₂ := mul_le_mul_of_nonneg_right (by linarith) hT₂₀
    have e₃ : 819200 / θ * T₃ ≤ C * T₃ := mul_le_mul_of_nonneg_right (by linarith) hT₃₀
    linarith
  have hrest : 0 ≤ 32 * T₂ + 819200 / θ * T₃ := by positivity
  rcases Nat.lt_or_ge n (2 * M) with hn | hn
  · -- A small number of points: the bound with the whole sum is enough.
    have h₃ := Chain.real_largeAt_sdiff_le hK (R := 4 * X) (by omega) n
    have hn' : (n : ℝ) ≤ 2 * M := by exact_mod_cast hn.le
    have h₄ : 2 * (n : ℝ) * crossing K (4 * X) / (4 * X : ℕ) ≤ T₁ := by
      rw [hT₁, div_le_div_iff₀ (by positivity) hX']
      have h₅ : (n : ℝ) * crossing K (4 * X) ≤ 2 * M * U :=
        mul_le_mul hn' hΦ (crossing_nonneg K _) (by positivity)
      push_cast
      nlinarith
    have h₅ : 1 * T₁ ≤ (4 + 2048 * (2 * a + 4) + 4 * (a + 2)) * T₁ :=
      mul_le_mul_of_nonneg_right (by linarith) hT₁₀
    linarith
  set Z := ⌈a * (M * U)⌉₊ with hZdef
  have hZ₁ : a * (M * U) ≤ Z := Nat.le_ceil _
  have hZ₂ : (Z : ℝ) ≤ a * (M * U) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  rcases Nat.lt_or_ge X (4 * (Z + 4 * D)) with hG | hG
  · -- A short interval: the bound is at least one.
    have h₃ : (X : ℝ) ≤ 4 * (a + 2) * (M * U) := by
      have h₄ : (X : ℝ) ≤ 4 * (Z + 4 * D) := by exact_mod_cast hG.le
      linarith
    have h₄ : 1 ≤ 4 * (a + 2) * T₁ := by
      rw [hT₁, ← mul_div_assoc, le_div_iff₀ hX', one_mul]
      exact h₃
    have h₅ : 0 ≤ (4 + 2048 * (2 * a + 4)) * T₁ := by positivity
    have h₆ : (lineLaw K).real (LargeAt n \ Rich (4 * X) n 0) ≤ 1 := measureReal_le_one
    linarith
  set m := ⌊θ * D / 16⌋₊ with hmdef
  have hm₁ : (m : ℝ) ≤ θ * D / 16 := Nat.floor_le (by positivity)
  have h16 : 1 ≤ θ * D / 16 := by
    rw [div_le_iff₀ hθ] at hD₂
    linarith
  have hm₂ : θ * D / 32 ≤ m := by
    have h₃ := Nat.lt_floor_add_one (θ * D / 16)
    have h₄ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by simpa using h16)
    linarith
  have hm' : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm₂
  have hθ₁ : θ ≤ 1 := theta_le_one K
  have ha₁ : 1 ≤ a := by
    rw [ha, le_div_iff₀ hθ]
    linarith
  have hMZ : (M : ℝ) ≤ Z := by nlinarith
  have hMZ : M ≤ Z := by exact_mod_cast hMZ
  have hp := real_few_le_of_dense hK hθ (M := M) (m := m) h₁ h₂ hU hM (by omega) hD₁ (by omega) hZ₁
    ((crossing_mono hK (by omega)).trans hΦ) hm₁
  have h₃ := real_sdiff_le hK hX hD (Nat.cast_pos.mp hm') hDM (fun d hd' ↦ ?_) hn le_rfl hG hp ?_
  · have e₁ : 4 * M * crossing K X / X ≤ 4 * T₁ := by
      rw [hT₁, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hX'.le
      have := mul_le_mul_of_nonneg_left ((crossing_mono hK (by omega : X ≤ 4 * X)).trans hΦ)
        (Nat.cast_nonneg (α := ℝ) M)
      linarith
    have e₂ : 2048 * (D + 2 * Z + 1) / X ≤ 2048 * (2 * a + 4) * T₁ := by
      rw [hT₁, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hX'.le
      linarith
    have e₃ : 32 * n * longPart K D (4 * X) / X = 32 * T₂ := by
      rw [hT₂]
      ring
    have e₄ : 12800 * n * crossing K D * D * √(2 * D / M) / (m * X) ≤ 819200 / θ * T₃ := by
      have e₅ : √(2 * D / M) ≤ 2 * √(D / M) := by
        rw [mul_div_assoc, Real.sqrt_mul two_pos.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact Real.sqrt_le_iff.mpr ⟨two_pos.le, by norm_num⟩
      have e₆ : D / (m : ℝ) ≤ 32 / θ := by
        rw [div_le_div_iff₀ hm' hθ]
        linarith
      calc _ = 12800 * n * crossing K D / X * (D / m * √(2 * D / M)) := by
            field_simp
        _ ≤ 12800 * n * crossing K D / X * (32 / θ * (2 * √(D / M))) := by gcongr
        _ = 819200 / θ * T₃ := by
            rw [hT₃]
            ring
    have e₇ : 0 ≤ 4 * (a + 2) * T₁ := by positivity
    linarith
  · have hd₁ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact hd₀ d (by omega)
  · have h₄ : 128 / θ * n ≤ X :=
      (mul_le_mul_of_nonneg_right (by linarith) hn₀).trans hCn
    rw [div_mul_eq_mul_div, div_le_iff₀ hθ] at h₄
    have h₅ := mul_le_mul_of_nonneg_right hm₂ (show (0 : ℝ) ≤ X / 4 by positivity)
    have h₆ := mul_le_mul_of_nonneg_left h₄ (show (0 : ℝ) ≤ D / 128 by positivity)
    linarith

end Travel
end StatMech.Excess
