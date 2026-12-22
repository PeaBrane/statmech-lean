module

public import StatMech.Potts.Cubic.Tilt
public import StatMech.Potts.Cubic.Critical.Entropy
public import StatMech.Potts.Cubic.Critical.Numbers
public import StatMech.Potts.Cubic.Critical.Simplex
public import StatMech.Potts.Cubic.Critical.Steps

/-!
# An upper bound for the coupling while the order parameter vanishes

The mean fraction of matching edges is bounded through the second moment and the exponential
moment of the color fraction next to a site. Comparing the partition sum with product trial laws
turns that into a bound on `2 * d * β`, uniform in the dimension from 100 on.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

/-- A strict upper bound for `2 * d * β` below the onset, for every `d ≥ 100`. -/
def cap (q : ℕ) : ℝ :=
  if q = 3 then 2.8612 else if q = 4 then 3.3745 else if q = 5 then 4.0775 else 2.48 * Real.log q

namespace Critical

variable {d N : ℕ} [NeZero N] {q : ℕ} [NeZero q] {β : ℝ}

/-- The uniform law on the neighbors of a site. -/
def hop (x : Torus d N) : Torus d N → ℝ := avg (Pi.single x 1)

omit [NeZero N] in
theorem hop_iterate (x : Torus d N) (j : ℕ) (y : Torus d N) :
    avg^[j] (hop x) y = kernel (j + 1) y x := by
  rw [hop, ← Function.iterate_succ_apply, kernel]

theorem hop_iterate_nonneg (x : Torus d N) (j : ℕ) (y : Torus d N) : 0 ≤ avg^[j] (hop x) y := by
  rw [hop_iterate]
  exact kernel_nonneg _ _ _

theorem sum_hop_iterate (hd : 0 < d) (x : Torus d N) (j : ℕ) : ∑ y, avg^[j] (hop x) y = 1 := by
  simp only [hop_iterate, kernel_symm _ _ x]
  exact kernel_sum hd _ _

theorem dot_hop (hd : 0 < d) (x : Torus d N) (g : Torus d N → ℝ) : dot (hop x) g = avg g x := by
  have h := avg_iterate hd 1 g x
  rw [Function.iterate_one] at h
  rw [h, dot]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [kernel_symm, kernel, Function.iterate_one, hop]

/-- The Green energy of one step from a site is the sum of the return probabilities. -/
theorem green_hop (hd : 0 < d) (hN : 2 ∣ N) (x : Torus d N) (k : ℕ) (hk : 2 * (k + 1) < N) :
    green (2 * k) (hop x) = ∑ l ∈ Icc 1 (k + 1), ret d l := by
  have hterm (j : ℕ) : dot (hop x) (avg^[j] (hop x)) = kernel (j + 2) x x := by
    rw [dot_hop hd, ← Function.iterate_succ_apply' avg, hop_iterate]
  have hodd (j : ℕ) : kernel (2 * j + 1) x x = 0 := avg_iterate_odd hN x ⟨j, rfl⟩
  induction k with
  | zero =>
    have h1 := kernel_self (d := d) (N := N) (l := 1) (by omega) x
    simp only [green, hterm]
    simpa using h1
  | succ k ih =>
    have h1 := kernel_self (d := d) (N := N) (l := k + 2) (by omega) x
    have ih := ih (by omega)
    have h2 := hodd (k + 1)
    rw [sum_Icc_succ_top (by omega), ← ih]
    simp only [green, hterm] at ih ⊢
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, h2,
      show 2 * k + 1 + 1 + 2 = 2 * (k + 2) by ring, h1, add_zero]

theorem wiredArm_zero (hd : 0 < d) : wiredArm d q β 0 = 1 := by
  have h : collapse d 0 0 = none := by
    rw [collapse, dite_eq_right]
    intro h
    exact absurd ((mem_filter.mp h).2 ⟨0, hd⟩) (Nat.not_lt_zero _)
  unfold wiredArm
  simp only [h, Network.Linked, ite_true, Weight.expect_const]

/-- Scales at which the boundary effect and the spread of the walk are both negligible. -/
theorem exists_scale (hd : 0 < d) (h : order d q β = 0) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ∃ l, 0 < l ∧ ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 ∧ mark d q β l * (1 + η) ≤ 1 / q + ε ∧
      ∃ k, (2 * l : ℝ) ^ d * (s * ret d (k + 1)) ≤ η := by
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (NeZero.pos q)
  have hq1 : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hq
  have hq0 : 0 < 1 / (q : ℝ) := by positivity
  obtain ⟨l, hl⟩ : ∃ l, wiredArm d q β l < min 1 (ε / 3) :=
    exists_lt_of_ciInf_lt (by rw [← order, h]; positivity)
  have hl0 : 0 < l := by
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [wiredArm_zero hd] at hl
      exact absurd (hl.trans_le (min_le_left _ _)) (lt_irrefl _)
    · exact hl0
  have hη : 0 < min 1 (ε / 3) := by positivity
  refine ⟨l, hl0, min 1 (ε / 3), hη.le, min_le_left _ _, ?_, ?_⟩
  · have h1 : mark d q β l ≤ 1 / q + ε / 3 := by
      have h2 := mul_le_mul_of_nonneg_left (hl.le.trans (min_le_right _ _)) (sub_nonneg.mpr hq1)
      unfold mark
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + min 1 (ε / 3))
    have h4 := mul_le_mul_of_nonneg_right hq1 hη.le
    have h5 := mul_le_mul_of_nonneg_left (min_le_left 1 (ε / 3)) (by linarith : 0 ≤ ε / 3)
    linarith [min_le_right 1 (ε / 3)]
  · have h1 := (((ret_tendsto hd).comp (tendsto_add_atTop_nat 1)).const_mul s).const_mul
      ((2 * l : ℝ) ^ d)
    rw [mul_zero, mul_zero] at h1
    exact (h1.eventually_le_const hη).exists

/-- An average with small coefficients is concentrated at its mean once order vanishes. -/
theorem remainder_le {l : ℕ} (hl : 0 < l) (hN : 2 * l ∣ N) (h4 : 4 * l ≤ N) (hd : 0 < d)
    (hβ : 0 ≤ β) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε)
    (hm : mark d q β l * (1 + η) ≤ 1 / q + ε) (x : Torus d N) (j : ℕ)
    (hsmall : ∀ y, (2 * l : ℝ) ^ d * (s * avg^[j] (hop x) y) ≤ η) :
    (torusSpin d N q β).expect (fun σ ↦ (dot (avg^[j] (hop x)) (first σ) - 1 / q) ^ 2) ≤
      2 * ε + 2 / s := by
  set g := avg^[j] (hop x) with hg
  set μ := torusSpin d N q β with hμ
  have hg0 : ∀ y, 0 ≤ g y := hop_iterate_nonneg x j
  have hg1 : ∑ y, g y = 1 := sum_hop_iterate hd x j
  have hmean : μ.expect (fun σ ↦ dot g (first σ)) = 1 / q := by
    simp only [dot, expect_sum, expect_mul, hμ, expect_first hβ, ← sum_mul, hg1, one_mul]
  have hexp : μ.expect (fun σ ↦ Real.exp (s * dot g (first σ))) ≤ Real.exp (s * (1 / q + ε)) := by
    have h := expect_exp_spread (q := q) hl hN h4 hβ hη hη1 (s • g)
      (fun y ↦ mul_nonneg hs.le (hg0 y)) hsmall
    simp only [dot_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum, hg1, mul_one] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hm hs.le
  have hW (σ : Torus d N → Fin q) : 0 ≤ dot g (first σ) ∧ dot g (first σ) ≤ 1 := by
    have h01 (y : Torus d N) : 0 ≤ first σ y ∧ first σ y ≤ 1 := by
      unfold first
      split <;> norm_num
    refine ⟨dot_nonneg hg0 fun y ↦ (h01 y).1, ?_⟩
    rw [← hg1]
    exact sum_le_sum fun y _ ↦ mul_le_of_le_one_right (hg0 y) (h01 y).2
  have hq : 0 ≤ 1 / (q : ℝ) := by positivity
  have hq1 : 1 / (q : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (NeZero.pos q))]
    exact Nat.one_le_cast.mpr (NeZero.pos q)
  have hpoint (σ : Torus d N → Fin q) : (dot g (first σ) - 1 / q) ^ 2 ≤
      (2 * ε + 1 / q) + (2 / s * Real.exp (-(s * (1 / q + ε))) * Real.exp (s * dot g (first σ)) +
        (-1) * dot g (first σ)) := by
    obtain ⟨h0, h1⟩ := hW σ
    set W := dot g (first σ)
    have h2 : 2 / s * Real.exp (-(s * (1 / q + ε))) * Real.exp (s * W) =
        2 / s * Real.exp (s * (W - (1 / q + ε))) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have h3 : 2 * (W - (1 / q + ε)) ≤ 2 / s * Real.exp (s * (W - (1 / q + ε))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      linarith [Real.add_one_le_exp (s * (W - (1 / q + ε)))]
    have h4 : 0 ≤ 2 / s * Real.exp (s * (W - (1 / q + ε))) := by positivity
    rw [h2]
    rcases le_total W (1 / q) with h5 | h5 <;> nlinarith
  refine (μ.expect_mono hpoint).trans ?_
  rw [Weight.expect_add, Weight.expect_const, Weight.expect_add, expect_mul, expect_mul, hmean]
  have h6 := mul_le_mul_of_nonneg_left hexp
    (by positivity : 0 ≤ 2 / s * Real.exp (-(s * (1 / q + ε))))
  rw [mul_assoc (2 / s), mul_assoc (2 / s), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ← mul_assoc (2 / s)] at h6
  linarith

theorem side_exists {l : ℕ} (hl : 0 < l) (k : ℕ) : ∃ N : ℕ, ∃ _ : NeZero N, 2 * l ∣ N ∧
    4 * l ≤ N ∧ 4 ≤ N ∧ Even N ∧ 2 * (2 * k + 2) < N := by
  have h1 : k + 3 ≤ l * (k + 3) := Nat.le_mul_of_pos_left _ hl
  have h2 : l * 3 ≤ l * (k + 3) := Nat.mul_le_mul_left l (by omega)
  refine ⟨2 * l * (2 * (k + 3)), ⟨by positivity⟩, ⟨_, rfl⟩, ?_, ?_,
    ⟨l * (2 * (k + 3)), by ring⟩, ?_⟩
  all_goals rw [show 2 * l * (2 * (k + 3)) = 4 * (l * (k + 3)) by ring]; omega

theorem avg_first_split (hd : 0 < d) (K : ℕ) (x : Torus d N) (σ : Torus d N → Fin q) :
    avg (first σ) x = dot (sweep K (hop x) - avg (sweep K (hop x))) (first σ) +
      dot (avg^[K] (hop x)) (first σ) := by
  rw [sweep_sub, ← dot_hop hd, dot_comm _ (first σ), dot_comm _ (first σ), dot_comm _ (first σ),
    dot_sub, sub_add_cancel]

omit [NeZero N] in
/-- Second moment of the color fraction next to a site, on suitable large periodic cubes. -/
theorem second_moment (hd : 100 ≤ d) (hβ : 0 < β) (h : order d q β = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ _ : NeZero N, 1 < N ∧ ∀ x : Torus d N,
      (torusSpin d N q β).expect (fun σ ↦ (avg (first σ) x - 1 / q) ^ 2) ≤
        (1 - 1 / q) * (1.02 / (2 * d)) / (2 * d * β) + ε := by
  have hd0 : 0 < d := by omega
  have hq1 : 0 ≤ 1 - 1 / (q : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (NeZero.pos q))]
    exact Nat.one_le_cast.mpr (NeZero.pos q)
  set V := (1 - 1 / (q : ℝ)) * (1.02 / (2 * d)) / (2 * d * β) with hV
  have hV0 : 0 ≤ V := by positivity
  set δ := ε / (2 * (V + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set R := ε / 2 / (1 + 1 / δ) with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨l, hl, η, hη, hη1, hm, k, hk⟩ := exists_scale hd0 h (ε := R / 4) (by positivity) (4 / R)
  obtain ⟨N, hN0, hdiv, h4l, h4, heven, hkN⟩ := side_exists hl k
  refine ⟨N, hN0, by omega, fun x ↦ ?_⟩
  set μ := torusSpin d N q β with hμ
  set u := sweep (2 * k + 1) (hop x) with hu
  have hA : μ.expect (fun σ ↦ dot (u - avg u) (first σ) ^ 2) ≤ V := by
    refine (expect_sq_drop heven h4 hd0 hβ u).trans ?_
    have h1 := (sweep_energy_le (2 * k) (hop_iterate_nonneg x)).trans
      ((green_hop hd0 heven.two_dvd x k (by omega)).trans_le (sum_ret_le hd (k + 1)))
    rw [hV]
    gcongr
  have hB : μ.expect (fun σ ↦ (dot (avg^[2 * k + 1] (hop x)) (first σ) - 1 / q) ^ 2) ≤ R := by
    refine (remainder_le hl hdiv h4l hd0 hβ.le hη hη1 (by positivity : 0 < 4 / R)
      (by positivity) hm x (2 * k + 1) fun y ↦ ?_).trans (le_of_eq ?_)
    · refine le_trans ?_ hk
      have h1 := kernel_le (d := d) hkN y x
      rw [show (2 * k + 2) / 2 = k + 1 by omega] at h1
      rw [hop_iterate]
      gcongr
    · field_simp
      ring
  have hpoint (σ : Torus d N → Fin q) : (avg (first σ) x - 1 / q) ^ 2 ≤
      (1 + δ) * dot (u - avg u) (first σ) ^ 2 +
        (1 + 1 / δ) * (dot (avg^[2 * k + 1] (hop x)) (first σ) - 1 / q) ^ 2 := by
    rw [avg_first_split hd0 (2 * k + 1) x σ]
    set A := dot (u - avg u) (first σ)
    set B := dot (avg^[2 * k + 1] (hop x)) (first σ) - 1 / (q : ℝ) with hBdef
    have h1 : 0 ≤ (δ * A - B) ^ 2 / δ := by positivity
    have h2 : (δ * A - B) ^ 2 / δ = δ * A ^ 2 - 2 * A * B + 1 / δ * B ^ 2 := by
      field_simp
      ring
    rw [add_sub_assoc, ← hBdef]
    linarith
  refine (μ.expect_mono hpoint).trans ?_
  rw [Weight.expect_add, expect_mul, expect_mul]
  have h1 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 1 + δ)
  have h2 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 1 + 1 / δ)
  have h3 : (1 + 1 / δ) * R = ε / 2 := by
    rw [hR]
    field_simp
  have h4 : δ * V ≤ ε / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

omit [NeZero N] in
/-- Exponential moment of the color fraction next to a site. -/
theorem exp_moment (hd : 100 ≤ d) (hβ : 0 < β) (h : order d q β = 0) {t ε : ℝ} (ht : 0 < t)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∃ _ : NeZero N, 1 < N ∧ ∀ x : Torus d N,
      (torusSpin d N q β).expect (fun σ ↦ Real.exp (t * avg (first σ) x)) ≤
        Real.exp (t ^ 2 * ((1 - 1 / q) * (1.02 / (2 * d)) / (2 * (2 * d * β))) +
          t * (1 / q + ε)) := by
  have hd0 : 0 < d := by omega
  have hq1 : 0 ≤ 1 - 1 / (q : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (NeZero.pos q))]
    exact Nat.one_le_cast.mpr (NeZero.pos q)
  set V := (1 - 1 / (q : ℝ)) * (1.02 / (2 * d)) / (2 * (2 * d * β)) with hV
  have hV0 : 0 ≤ V := by positivity
  set δ := ε / (2 * (t * V + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨l, hl, η, hη, hη1, hm, k, hk⟩ :=
    exists_scale hd0 h (ε := ε / 2) (by positivity) ((1 + δ) / δ * t)
  obtain ⟨N, hN0, hdiv, h4l, h4, heven, hkN⟩ := side_exists hl k
  refine ⟨N, hN0, by omega, fun x ↦ ?_⟩
  have hf : ∀ y, 0 ≤ (t • hop x) y := fun y ↦
    mul_nonneg ht.le (hop_iterate_nonneg x 0 y)
  have hsum : ∑ y, (t • hop x) y = t := by
    have h1 := sum_hop_iterate hd0 x 0
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    rw [Function.iterate_zero, id] at h1
    rw [h1, mul_one]
  have h1 := expect_exp_tilt (q := q) hl hdiv h4l hd0 hβ hδ0 hη hη1 (2 * k) (t • hop x) hf
    fun y ↦ by
      refine le_trans ?_ hk
      have h2 := kernel_le (d := d) hkN y x
      rw [show (2 * k + 2) / 2 = k + 1 by omega] at h2
      rw [avg_iterate_smul, Pi.smul_apply, smul_eq_mul, hop_iterate, ← mul_assoc _ t]
      gcongr
  rw [hsum] at h1
  simp only [dot_smul, dot_hop hd0] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hG : green (2 * k) (hop x) ≤ 1.02 / (2 * d) :=
    (green_hop hd0 heven.two_dvd x k (by omega)).trans_le (sum_ret_le hd (k + 1))
  have h3 : (1 + δ) * (1 - 1 / q) * green (2 * k) (t • hop x) / (2 * (2 * d * β)) ≤
      (1 + δ) * (t ^ 2 * V) := by
    rw [green_smul, hV]
    have h5 : (1 + δ) * (1 - 1 / (q : ℝ)) * (t ^ 2 * green (2 * k) (hop x)) / (2 * (2 * d * β)) ≤
        (1 + δ) * (1 - 1 / (q : ℝ)) * (t ^ 2 * (1.02 / (2 * d))) / (2 * (2 * d * β)) := by
      gcongr
    refine h5.trans (le_of_eq ?_)
    ring
  have h4 : δ * (t * V) ≤ ε / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg ht.le hV0]
  have h5 := mul_le_mul_of_nonneg_left h4 ht.le
  have h6 := mul_le_mul_of_nonneg_right hm ht.le
  linarith

/-- The mean local match is asymptotically at most `U` along some periodic cubes. -/
def MatchLe (d q : ℕ) [NeZero q] (β U : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∃ _ : NeZero N, 1 < N ∧ ∀ x : Torus d N,
    (torusSpin d N q β).expect (fun σ ↦ near (σ x) σ x) ≤ U + ε

omit [NeZero N] in
theorem match_le_sq (hd : 100 ≤ d) (hβ : 0 < β) (h : order d q β = 0) :
    MatchLe d q β (1 / q + (q - 1) / 2 * (1.02 / (2 * d))) := by
  intro ε hε
  have hd0 : 0 < d := by omega
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hJ : 0 < 2 * d * β := by positivity
  obtain ⟨N, hN0, hN, hN2⟩ := second_moment (q := q) hd hβ h
    (ε := 2 * ε / (2 * d * β * q)) (by positivity)
  refine ⟨N, hN0, hN, fun x ↦ ?_⟩
  refine (expect_near_le hd0 hN hβ.le x
    (fun σ ↦ 1 / q + 2 * d * β / 2 * ∑ c, (near c σ x - 1 / q) ^ 2)
    (fun σ c ↦ by simp only [near_update hN])
    fun σ ↦ tilted_le_sq (NeZero.pos q) _ (sum_near hd0 σ x) hJ).trans ?_
  rw [Weight.expect_add, Weight.expect_const, expect_mul, expect_sum]
  have h1 (c : Fin q) : (torusSpin d N q β).expect (fun σ ↦ (near c σ x - 1 / q) ^ 2) =
      (torusSpin d N q β).expect (fun σ ↦ (avg (first σ) x - 1 / q) ^ 2) :=
    expect_ind hβ.le c fun f ↦ (avg f x - 1 / q) ^ 2
  simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_left (hN2 x) (by positivity : 0 ≤ 2 * d * β / 2 * q)
  have h3 : 2 * d * β / 2 * q * ((1 - 1 / q) * (1.02 / (2 * d)) / (2 * d * β) +
      2 * ε / (2 * d * β * q)) = (q - 1) / 2 * (1.02 / (2 * d)) + ε := by
    have : β ≠ 0 := hβ.ne'
    field_simp
  rw [h3] at h2
  linarith

omit [NeZero N] in
theorem match_le_soft (hd : 100 ≤ d) (hβ : 0 < β) (h : order d q β = 0) {t : ℝ} (ht : 0 < t) :
    MatchLe d q β (1 / q + Real.log q / t +
      t * ((1 - 1 / q) * (1.02 / (2 * d)) / (2 * (2 * d * β)))) := by
  intro ε hε
  have hd0 : 0 < d := by omega
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  obtain ⟨N, hN0, hN, hN2⟩ := exp_moment (q := q) hd hβ h ht hε
  refine ⟨N, hN0, hN, fun x ↦ ?_⟩
  set V := (1 - 1 / (q : ℝ)) * (1.02 / (2 * d)) / (2 * (2 * d * β))
  set b := Real.exp (t ^ 2 * V + t * (1 / q + ε)) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hz : 0 < q * b := by positivity
  refine (expect_near_le hd0 hN hβ.le x
    (fun σ ↦ t⁻¹ * ((∑ c, Real.exp (t * near c σ x)) / (q * b) - 1 + Real.log (q * b)))
    (fun σ c ↦ by simp only [near_update hN])
    fun σ ↦ tilted_le_soft _ _ ht hz).trans ?_
  have h1 (c : Fin q) : (torusSpin d N q β).expect (fun σ ↦ Real.exp (t * near c σ x)) =
      (torusSpin d N q β).expect (fun σ ↦ Real.exp (t * avg (first σ) x)) :=
    expect_ind hβ.le c fun f ↦ Real.exp (t * avg f x)
  have h2 : (torusSpin d N q β).expect (fun σ ↦
      t⁻¹ * ((∑ c, Real.exp (t * near c σ x)) / (q * b) - 1 + Real.log (q * b))) =
      t⁻¹ * ((q * b)⁻¹ * (q * (torusSpin d N q β).expect
        (fun σ ↦ Real.exp (t * avg (first σ) x))) + (-1 + Real.log (q * b))) := by
    rw [expect_mul]
    congr 1
    simp only [div_eq_inv_mul, sub_eq_add_neg, add_assoc]
    rw [Weight.expect_add, Weight.expect_const, expect_mul, expect_sum]
    simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h2]
  have h3 : (q * b)⁻¹ * (q * (torusSpin d N q β).expect
      (fun σ ↦ Real.exp (t * avg (first σ) x))) ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hz]
    exact mul_le_mul_of_nonneg_left (hN2 x) hq.le
  have h4 : t⁻¹ * ((q * b)⁻¹ * (q * (torusSpin d N q β).expect
      (fun σ ↦ Real.exp (t * avg (first σ) x))) + (-1 + Real.log (q * b))) ≤
      t⁻¹ * Real.log (q * b) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.le)
  refine h4.trans (le_of_eq ?_)
  rw [Real.log_mul hq.ne' hb0.ne', hb, Real.log_exp]
  field_simp
  ring

omit [NeZero N] in
theorem half_le_of_match (hd : 0 < d) (hβ : 0 < β) {U S r : ℝ} (hU : MatchLe d q β U)
    (h : ∀ {N : ℕ} [NeZero N] {W : ℝ}, 1 < N →
      (∀ x : Torus d N, (torusSpin d N q β).expect (fun σ ↦ near (σ x) σ x) ≤ W) →
      d * β * (S - W) ≤ r) :
    d * β * (S - U) ≤ r := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hJ : 0 < d * β := by positivity
  obtain ⟨N, hN0, hN, hN2⟩ := hU (ε / (d * β)) (by positivity)
  have h1 := h hN hN2
  have h2 : d * β * (ε / (d * β)) = ε := by field_simp
  linarith

omit [NeZero N] in
theorem return_le (hd : 100 ≤ d) : 0 ≤ 1.02 / (2 * d : ℝ) ∧ 1.02 / (2 * d : ℝ) ≤ 0.0051 := by
  have h : (100 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

end Critical

open Critical in
/-- Below the onset of order the coupling stays strictly under `cap q`. -/
theorem coupling_lt_cap {d q : ℕ} [NeZero q] {β : ℝ} (hd : 100 ≤ d) (hq : 3 ≤ q) (hβ : 0 < β)
    (h : order d q β = 0) : 2 * d * β < cap q := by
  have hd0 : 0 < d := by omega
  obtain ⟨hr0, hr⟩ := return_le hd
  set r := 1.02 / (2 * d : ℝ) with hrdef
  have hsq := match_le_sq hd hβ h
  rw [← hrdef] at hsq
  by_contra! hJ
  have point {U : ℝ} (hU : MatchLe d q β U) : d * β * (1 - U) ≤ Real.log q :=
    half_le_of_match hd0 hβ hU fun _ hW ↦ entropy_step_point hW hd0 hβ.le
  have positive {U : ℝ} (hU : MatchLe d q β U) (w : Weight (Fin q)) (hw : ∀ c, 0 < w.prob c) :
      d * β * (∑ c, w.prob c ^ 2 - U) ≤ Real.log q + ∑ c, w.prob c * Real.log (w.prob c) :=
    half_le_of_match hd0 hβ hU fun hN hW ↦ entropy_step w hW hd0 hN hβ.le hw
  rcases (by omega : q = 3 ∨ q = 4 ∨ q = 5 ∨ 6 ≤ q) with rfl | rfl | rfl | hq6
  · have h1 := positive hsq (trial 3 4 four_pos) (trial_pos 3 _)
    obtain ⟨h2, h3⟩ := trial_three
    push_cast at h1
    rw [h2, h3] at h1
    norm_num [cap] at hJ
    nlinarith [Real.log_two_lt_d9]
  · have h1 := positive hsq (trial 4 9 (by norm_num)) (trial_pos 4 _)
    obtain ⟨h2, h3⟩ := trial_four
    push_cast at h1
    rw [h2, h3] at h1
    norm_num [cap] at hJ
    nlinarith [Real.log_three_lt_d9]
  · have h1 := point hsq
    push_cast at h1
    norm_num [cap] at hJ
    nlinarith [Real.log_five_lt_d9]
  have hq6' : (6 : ℝ) ≤ q := by exact_mod_cast hq6
  have hL : 0 < Real.log q := Real.log_pos (by linarith)
  rw [cap, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hJ
  suffices h1 : ∃ U, MatchLe d q β U ∧ U < 0.19 by
    obtain ⟨U, hU, hU1⟩ := h1
    nlinarith [point hU]
  rcases le_total (q : ℝ) 40 with hq40 | hq40
  · refine ⟨_, hsq, ?_⟩
    have h1 : 1 / (q : ℝ) ≤ (46 - q) / 240 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  · refine ⟨_, match_le_soft hd hβ h (t := 28 * Real.log q) (by positivity), ?_⟩
    rw [← hrdef]
    have h1 : 1 / (q : ℝ) ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) hq40
    have h2 : Real.log q / (28 * Real.log q) = 1 / 28 := by field_simp
    have h3 : 28 * Real.log q * ((1 - 1 / q) * r / (2 * (2 * d * β))) ≤ 0.03 := by
      have h4 : (1 - 1 / q) * r ≤ 0.0051 := by
        have : 0 ≤ 1 / (q : ℝ) := by positivity
        nlinarith
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    rw [h2]
    linarith

end StatMech.Cubic
