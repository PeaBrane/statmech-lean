module

public import StatMech.Percolation.Irregular.Constants
public import StatMech.Percolation.Irregular.Crossing

/-!
# One scale in a good stretch

Let `D Φ(D)³` be much smaller than `2 ^ k`, and let the couplings beyond the length `D` have a small
sum. We choose a scale `s` between the two lengths.

* `real_sdiff_le_of_stretch`: at the scales in the stretch, a large cluster usually has as many
  points in a window that is a little longer.
* `exists_scale`: a scale at which few points have a cluster of intermediate size.
* `one_stretch`: the bound for the mean loss of the largest blocks at such a scale.

This is the choice of the scale in Section 4 of Y. R. Pei, *Continuity for one-dimensional
percolation with irregular couplings heavier than the inverse square*,
<https://doi.org/10.5281/zenodo.25610510>. It uses the bound of Section 3 in the form
`exists_real_sdiff_le`.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset MeasureTheory Filter Topology
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess
namespace Travel
open Chain (richness meager rough away Scale rough_le lg)
open ScaleSelection (Big big_anti measurableSet_big le_encard_of_rich)
open Jump (crossing_mono crossing_nonneg)

variable {K : ℕ → ℝ≥0} {D N a g i k p q r s s₀ : ℕ}

/-! ### Sums over the couplings -/

theorem longPart_mono (hK : Summable K) (D : ℕ) {N N' : ℕ} (h : N ≤ N') :
    longPart K D N ≤ longPart K D N' := by
  refine (summable_long hK D N).tsum_le_tsum (fun d ↦ ?_) (summable_long hK D N')
  split_ifs
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_min_left d h)) (K d).2
  · exact le_rfl

theorem longPart_anti (hK : Summable K) (N : ℕ) {D D' : ℕ} (h : D ≤ D') :
    longPart K D' N ≤ longPart K D N := by
  refine (summable_long hK D' N).tsum_le_tsum (fun d ↦ ?_) (summable_long hK D N)
  split_ifs with h₁ h₂
  · exact le_rfl
  · omega
  · positivity
  · exact le_rfl

theorem crossing_le_add (hK : Summable K) (D N : ℕ) :
    crossing K N ≤ crossing K D + longPart K D N := by
  have hs := (summable_nat_add_iff (f := fun d : ℕ ↦
    if D < d then ((min d N : ℕ) : ℝ) * K d else 0) 1).mpr (summable_long hK D N)
  have hl : longPart K D N = ∑' d : ℕ,
      if D < d + 1 then ((min (d + 1) N : ℕ) : ℝ) * K (d + 1) else 0 := by
    rw [longPart, (summable_long hK D N).tsum_eq_zero_add, ite_eq_right (Nat.not_lt_zero D),
      zero_add]
  rw [hl, crossing, crossing, ← (summable_min hK D).tsum_add hs]
  refine (summable_min hK N).tsum_le_tsum (fun d ↦ ?_) ((summable_min hK D).add hs)
  split_ifs with h
  · exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (K _).2)
  · rw [add_zero]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (K _).2
    omega

/-! ### Windows in the stretch -/

/-- The bound for clusters that have `2 ^ i` points on the line and fewer in the window of radius
`2 ^ r`, for lengths in the stretch. -/
theorem real_sdiff_le_of_stretch (hK : Summable K) {C Λ : ℝ} {D₀ : ℕ} (hC : 1 ≤ C)
    (hC₀ : ∀ (D M X n : ℕ) (U : ℝ), D₀ ≤ D → 4 * D ≤ M → 1 ≤ U → crossing K (4 * X) ≤ U →
      0 < X → C * n ≤ X → (lineLaw K).real (LargeAt n \ Rich (4 * X) n 0) ≤
        C * ((M * U + n * longPart K D (4 * X) + n * crossing K D * √(D / M)) / X))
    (hD : D₀ ≤ D) (hD₁ : 0 < D) (hp : 1 ≤ p) (hΦ : crossing K D ≤ p) (hΛ : 0 ≤ Λ)
    (hl : longPart K D (2 ^ k) ≤ Λ * ((k : ℝ) + 1) ^ a) (hr : 2 ≤ r) (hrk : r ≤ k)
    (hir : i + q ≤ r + 2) (h2q : ((k : ℝ) + 1) ^ (a + 2) ≤ 2 ^ q) (hCq : 16 * C ≤ 2 ^ q)
    (hDr : D * (p : ℝ) ^ 3 * ((k : ℝ) + 1) ^ (a + 2) ≤ 2 ^ (r - 2)) :
    (lineLaw K).real (LargeAt (2 ^ i) \ Rich (2 ^ r) (2 ^ i) 0) ≤
      C * (12 + 20 * Λ) / ((k : ℝ) + 1) ^ 2 := by
  set w : ℝ := (k : ℝ) + 1 with hw
  have hw₁ : 1 ≤ w := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hw₀ : 0 < w := by linarith
  have hwa : 1 ≤ w ^ a := one_le_pow₀ hw₁
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD₁
  have hr' : 4 * 2 ^ (r - 2) = 2 ^ r := by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  set X := 2 ^ (r - 2) with hX
  have hX₀ : (0 : ℝ) < X := Nat.cast_pos.mpr (by positivity)
  have hX' : (X : ℝ) = 2 ^ (r - 2) := by rw [hX]; push_cast; rfl
  have h2q₀ : (0 : ℝ) < 2 ^ q := by positivity
  -- The number of points is small compared with the window.
  have hn : ((2 ^ i : ℕ) : ℝ) * 2 ^ q ≤ 16 * X := by
    rw [hX']
    push_cast
    rw [← pow_add, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hn' : ((2 ^ i : ℕ) : ℝ) / X ≤ 16 / w ^ (a + 2) := by
    rw [div_le_div_iff₀ hX₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h2q (Nat.cast_nonneg _)).trans hn
  have hCn : C * ((2 ^ i : ℕ) : ℝ) ≤ X := by
    have h₁ := mul_le_mul_of_nonneg_left hCq (Nat.cast_nonneg (α := ℝ) (2 ^ i))
    linarith
  have hl' : longPart K D (4 * X) ≤ Λ * w ^ a := by
    rw [hr']
    exact (longPart_mono hK D (Nat.pow_le_pow_right two_pos hrk)).trans hl
  set U : ℝ := p + Λ * w ^ a with hU
  have hΛw : 0 ≤ Λ * w ^ a := by positivity
  have hUΦ : crossing K (4 * X) ≤ U :=
    (crossing_le_add hK D _).trans (add_le_add hΦ hl')
  have h := hC₀ D (4 * D * p ^ 2) X (2 ^ i) U hD (Nat.le_mul_of_pos_right _ (by positivity))
    (by linarith) hUΦ (by positivity) hCn
  rw [hr'] at h
  refine h.trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [add_div, add_div]
  have hsplit : w ^ (a + 2) = w ^ a * w ^ 2 := pow_add _ _ _
  have e₁ : ((4 * D * p ^ 2 : ℕ) : ℝ) * U / X ≤ 4 * (1 + Λ) / w ^ 2 := by
    rw [div_le_div_iff₀ hX₀ (by positivity)]
    have h₁ : U ≤ p * ((1 + Λ) * w ^ a) := by
      have h₂ : (1 : ℝ) * (Λ * w ^ a) ≤ p * (Λ * w ^ a) := mul_le_mul_of_nonneg_right hp' hΛw
      have h₃ : (p : ℝ) * 1 ≤ p * w ^ a := mul_le_mul_of_nonneg_left hwa (by linarith)
      rw [hU]
      linarith
    calc ((4 * D * p ^ 2 : ℕ) : ℝ) * U * w ^ 2
        ≤ ((4 * D * p ^ 2 : ℕ) : ℝ) * (p * ((1 + Λ) * w ^ a)) * w ^ 2 := by gcongr
      _ = 4 * (1 + Λ) * (D * (p : ℝ) ^ 3 * w ^ (a + 2)) := by
          rw [hsplit]
          push_cast
          ring
      _ ≤ 4 * (1 + Λ) * X := by
          rw [hX']
          exact mul_le_mul_of_nonneg_left hDr (by positivity)
  have e₂ : ((2 ^ i : ℕ) : ℝ) * longPart K D (4 * X) / X ≤ 16 * Λ / w ^ 2 := by
    calc _ = ((2 ^ i : ℕ) : ℝ) / X * longPart K D (4 * X) := by ring
      _ ≤ 16 / w ^ (a + 2) * (Λ * w ^ a) :=
          mul_le_mul hn' hl' (longPart_nonneg K D _) (by positivity)
      _ = 16 * Λ / w ^ 2 := by
          rw [hsplit]
          field_simp
  have e₃ : ((2 ^ i : ℕ) : ℝ) * crossing K D * √(D / (4 * D * p ^ 2 : ℕ)) / X ≤ 8 / w ^ 2 := by
    have h₁ : √((D : ℝ) / (4 * D * p ^ 2 : ℕ)) = 1 / (2 * p) := by
      rw [show (D : ℝ) / (4 * D * p ^ 2 : ℕ) = (1 / (2 * p)) ^ 2 by push_cast; field_simp; norm_num,
        Real.sqrt_sq (by positivity)]
    have h₂ : crossing K D * (1 / (2 * p)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have h₃ : 1 / w ^ (a + 2) ≤ 1 / w ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hw₁ (by omega))
    calc _ = ((2 ^ i : ℕ) : ℝ) / X * (crossing K D * (1 / (2 * p))) := by
          rw [h₁]
          ring
      _ ≤ 16 / w ^ (a + 2) * (1 / 2) :=
          mul_le_mul hn' h₂ (mul_nonneg (crossing_nonneg K D) (by positivity)) (by positivity)
      _ = 8 * (1 / w ^ (a + 2)) := by ring
      _ ≤ 8 * (1 / w ^ 2) := mul_le_mul_of_nonneg_left h₃ (by norm_num)
      _ = 8 / w ^ 2 := by ring
  rw [hr'] at e₂
  refine (add_le_add (add_le_add e₁ e₂) e₃).trans_eq ?_
  ring

/-! ### The choice of the scale -/

/-- Among `g` scales there is one at which few points have a cluster of intermediate size. -/
theorem exists_scale (K : ℕ → ℝ≥0) (hq : 1 ≤ q) (hg : 5 * q ≤ g) (hs : q ≤ s₀) :
    ∃ s, s₀ ≤ s ∧ s + 5 * q ≤ s₀ + g ∧
      (lineLaw K).real (Big (s - q) \ Big (s + 4 * q)) ≤ 10 * ((q : ℝ) / g) := by
  set T := g / (5 * q) with hT
  have hT₁ : 1 ≤ T := (Nat.one_le_div_iff (by omega)).mpr hg
  have hT₂ : T * (5 * q) ≤ g := Nat.div_mul_le_self g (5 * q)
  have hT₃ : g ≤ 10 * q * T := by
    have h₁ := Nat.lt_div_mul_add (a := g) (b := 5 * q) (by omega)
    rw [← hT] at h₁
    nlinarith
  let f (j : ℕ) : ℝ := (lineLaw K).real (Big (s₀ - q + 5 * q * j))
  have hsum : ∑ j ∈ range T, (f j - f (j + 1)) ≤ ∑ _j ∈ range T, 1 / (T : ℝ) := by
    rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))]
    have h₁ : f 0 ≤ 1 := measureReal_le_one
    have h₂ : 0 ≤ f T := measureReal_nonneg
    linarith
  obtain ⟨j, hj, hle⟩ := exists_le_of_sum_le ⟨0, mem_range.mpr hT₁⟩ hsum
  have hj : j + 1 ≤ T := mem_range.mp hj
  have hj' : 5 * q * (j + 1) ≤ g := (Nat.mul_le_mul_left _ hj).trans (by rwa [mul_comm])
  have hj₂ : 5 * q * (j + 1) = 5 * q * j + 5 * q := by ring
  refine ⟨s₀ + 5 * q * j, by omega, by omega, ?_⟩
  have h₁ : s₀ + 5 * q * j - q = s₀ - q + 5 * q * j := by omega
  have h₂ : s₀ + 5 * q * j + 4 * q = s₀ - q + 5 * q * (j + 1) := by omega
  rw [h₁, h₂, measureReal_sdiff (big_anti (by omega)) (measurableSet_big _)]
  refine hle.trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr (by omega)), one_mul]
  exact_mod_cast hT₃

theorem meager_le_of_scale (K : ℕ → ℝ≥0) (s q : ℕ) :
    meager K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 5 * q)) (2 ^ (s + 4 * q)) ≤
      (lineLaw K).real (Big (s - q) \ Big (s + 4 * q)) + (lineLaw K).real
        (LargeAt (2 ^ (s + 4 * q)) \ Rich (2 ^ (s + 5 * q)) (2 ^ (s + 4 * q)) 0) := by
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  by_cases h : ω ∈ Big (s + 4 * q)
  · obtain ⟨T, hT, h'⟩ := TwoClusters.exists_finset h
    exact .inr ⟨⟨T, hT, h'⟩, hω.2⟩
  · exact .inl ⟨le_encard_of_rich hω.1, h⟩

theorem le_richness_add (K : ℕ → ℝ≥0) (R n : ℕ) :
    theta K ≤ richness K R n + (lineLaw K).real (LargeAt n \ Rich R n 0) := by
  refine (theta_le_largeAt K n).trans (le_trans (measureReal_mono fun ω hω ↦ ?_)
    (measureReal_union_le (Rich R n 0) _))
  by_cases h : ω ∈ Rich R n 0
  exacts [.inl h, .inr ⟨hω, h⟩]

/-- **One scale.** The hypotheses on `β`, `μ` and `ε` hold for suitable constants. -/
theorem one_stretch {μ ε B : ℝ} {β : ℝ≥0} {d₀ : ℕ} (hθ : 0 < theta K)
    (c₁ : 64 * Joining.cutoff (theta K / 50) ^ 2 ≤ β)
    (c₂ : 128 * Joining.cutoff (theta K / 50) * Real.exp (Joining.cutoff (theta K / 50)) ≤
      β * (theta K / 50))
    (c₃ : 3 * Real.exp (-((theta K / 50) ^ 2 / 16 * β)) ≤ 1 / 2) (c₄ : 0 < μ) (c₅ : 1 ≤ β)
    (c₆ : 1 ≤ β * μ) (hε : 0 ≤ ε)
    (c₇ : 4 * μ + 144 / (√(β * μ) * μ ^ 2) + 72 * Real.exp (-((theta K / 50) ^ 2 / 16 * β)) ≤
      ε * (Joining.defect (theta K / 50) * (24 * (theta K / 50))))
    (hd₀ : ∀ d : ℕ, d₀ ≤ d → 4 / 3 * (β : ℝ) ≤ (d : ℝ) ^ 2 * K d) (hq : 1 ≤ q)
    (hqs : q + 2 ≤ s) (hs : s + 8 * q ≤ k) (hg : 1 ≤ g) (hgk : g ≤ k)
    (h2q : ((k : ℝ) + 1) ^ 2 ≤ 2 ^ q) (e₃ : d₀ ≤ s) (e₄ : (β : ℝ) ≤ s)
    (e₆ : 32 / (theta K / 50) ^ 2 ≤ k) (e₇ : 8 / μ ^ 2 ≤ k)
    (e₈ : 16 * ((k : ℝ) + 3) * 2 ^ k * Real.exp (-((theta K / 200) ^ 2 * (k + 1) ^ 2)) ≤
      1 / ((k : ℝ) + 1) ^ 2)
    (hϑ : theta K / 2 ≤ richness K (2 ^ (s - 2)) (2 ^ (s - q)))
    (hmeager : meager K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 5 * q)) (2 ^ (s + 4 * q)) ≤
      B * (q / g)) :
    Scale K β (theta K / 50) μ ε s q ∧
      rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q ≤ 1 / ((k : ℝ) + 1) ^ 2 ∧
      away K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 6 * q)) (2 ^ (s + 6 * q + 1)) ≤
        (1 + ε) ^ (5 * q) * ((8 / theta K * (416 + 8 * B) + 11) * (q / g)) := by
  set θ := theta K with hθdef
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hg₀ : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hs2 : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  have hkk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hrough : rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
    (rough_le hθ hϑ hq hs h2q).trans e₈
  have H : Scale K β (θ / 50) μ ε s q := {
    one_le := hq
    add_le := hqs
    τ_pos := by positivity
    τ_le := by linarith
    short := by
      rw [div_le_iff₀ (by positivity)] at e₆
      have : 32 ≤ 2 ^ q * (θ / 50) ^ 2 :=
        e₆.trans (mul_le_mul_of_nonneg_right (hkk.trans h2q) (sq_nonneg _))
      linarith
    large := c₁
    large' := c₂
    decay := c₃
    μ_pos := c₄
    short' := by
      rw [div_le_iff₀ (by positivity)] at e₇
      have : 8 ≤ 2 ^ q * μ ^ 2 :=
        e₇.trans (mul_le_mul_of_nonneg_right (hkk.trans h2q) (sq_nonneg _))
      linarith
    one_le_β := c₅
    one_le_mul := c₆
    β_le := e₄.trans hs2
    heavy := fun d hd ↦ by
      have h₁ : s < d := Nat.lt_two_pow_self.trans_le hd
      have h₂ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ (by positivity), mul_comm (K d : ℝ)]
      exact hd₀ d (by omega)
    ε_nonneg := hε
    gain := c₇ }
  refine ⟨H, hrough, H.away_le.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
  -- All the terms are at most a multiple of `q / g`.
  set z : ℝ := q / g with hz
  have hq' : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hk2 : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / g :=
    one_div_le_one_div_of_le hg₀ ((Nat.cast_le.mpr hgk).trans hkk)
  have hgz : 1 / (g : ℝ) ≤ z := div_le_div_of_nonneg_right hq' hg₀.le
  have hz₀ : 0 ≤ z := by positivity
  have h₁ : 1 / (2 : ℝ) ^ q ≤ 1 / ((k : ℝ) + 1) ^ 2 := one_div_le_one_div_of_le (by positivity) h2q
  have h₂ : 1 / (2 : ℝ) ^ q ≤ z := h₁.trans (hk2.trans hgz)
  have h₅ : Scale.base K s q ≤ 8 / θ * ((416 + 8 * B) * z) + z := by
    unfold Scale.base
    refine add_le_add ?_ (hrough.trans (hk2.trans hgz))
    have h₆ : 4 / richness K (2 ^ (s - 2)) (2 ^ (s - q)) ≤ 8 / θ := by
      rw [div_le_div_iff₀ (by linarith) hθ]
      linarith
    refine mul_le_mul h₆ ?_ ?_ (by positivity)
    · rw [div_eq_mul_one_div]
      linarith
    · have := Chain.meager_nonneg K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 5 * q)) (2 ^ (s + 4 * q))
      positivity
  have h₆ : 5 * (q : ℝ) * (rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q + (1 / 2) ^ q) ≤
      10 * z := by
    have h₇ : (1 / 2 : ℝ) ^ q = 1 / 2 ^ q := by rw [div_pow, one_pow]
    have h₈ : rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q + (1 / 2) ^ q ≤ 2 * (1 / g) := by
      rw [h₇]
      linarith
    refine (mul_le_mul_of_nonneg_left h₈ (by positivity)).trans_eq ?_
    rw [hz]
    ring
  linear_combination h₅ + h₆

end Travel
end StatMech.Excess
