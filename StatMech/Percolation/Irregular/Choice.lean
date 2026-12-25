module

public import StatMech.Percolation.Irregular.Scale
public import StatMech.Percolation.JumpCriterion.Recursion
public import StatMech.Percolation.PowersOfTwo.ScaleSelection
public import StatMech.Percolation.PowersOfTwo.Window
public import StatMech.Percolation.HeavierKernels.Defs

/-!
# The choice of the constants and of the scale

* `exists_constants`: a constant `β` that is large enough for all the steps.
* `le_richness`, `meager_le`: the density of the rich points, and the probability that a rich point
  has a small cluster in a long interval.
* `tendsto_lg_div_sqrt`, `eventually_rough_le`: the terms that tend to zero.
* `Scale.le_real_cluster`: if the mean loss of the largest blocks is small, then an interval has a
  cluster with a positive proportion of its points.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset MeasureTheory Filter Topology
open Peapods.LongRange (Config)
open StatMech.Network (openBonds)
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess
namespace Chain
open Hidden (prob prob_mono prob_nonneg prob_not prob_or_le prob_le_div)
open ScaleSelection (Big le_encard_of_rich)
open Jump (crossing_mono crossing_nonneg)

variable {K : ℕ → ℝ≥0} {s q k : ℕ}

/-! ### The constants -/

theorem exists_constants {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) : ∃ (β : ℝ≥0) (μ : ℝ),
    64 * Joining.cutoff τ ^ 2 ≤ β ∧ 128 * Joining.cutoff τ * Real.exp (Joining.cutoff τ) ≤ β * τ ∧
    3 * Real.exp (-(τ ^ 2 / 16 * β)) ≤ 1 / 2 ∧ 0 < μ ∧ 1 ≤ β ∧ 1 ≤ β * μ ∧
    4 * μ + 144 / (√(β * μ) * μ ^ 2) + 72 * Real.exp (-(τ ^ 2 / 16 * β)) ≤
      ε * (Joining.defect τ * (24 * τ)) := by
  set b := ε * (Joining.defect τ * (24 * τ)) with hb
  have hb₀ : 0 < b := mul_pos hε (mul_pos (Joining.defect_pos τ) (by positivity))
  set μ := b / 12 with hμ
  have hμ₀ : 0 < μ := by positivity
  have h₁ : Tendsto (fun x : ℝ ↦ 144 / (√(x * μ) * μ ^ 2)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop ((Real.tendsto_sqrt_atTop.comp
      (tendsto_id.atTop_mul_const hμ₀)).atTop_mul_const (by positivity)) _
  have h₂ : Tendsto (fun x : ℝ ↦ 72 * Real.exp (-(τ ^ 2 / 16 * x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < τ ^ 2 / 16 by positivity))).const_mul 72
  obtain ⟨x, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (64 * Joining.cutoff τ ^ 2)).and
    ((eventually_ge_atTop (128 * Joining.cutoff τ * Real.exp (Joining.cutoff τ) / τ)).and
    ((eventually_ge_atTop (1 / μ)).and ((h₁.eventually_le_const (show 0 < b / 3 by positivity)).and
    ((h₂.eventually_le_const (show 0 < b / 3 by positivity)).and
      (h₂.eventually_le_const (show (0 : ℝ) < 12 by norm_num)))))))).exists
  have hx : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x (by linarith)
  refine ⟨x.toNNReal, μ, ?_⟩
  rw [hx]
  refine ⟨h₄, (div_le_iff₀ hτ).mp h₅, by linarith, hμ₀, ?_, (div_le_iff₀ hμ₀).mp h₆, ?_⟩
  · rw [← NNReal.coe_le_coe, hx]
    exact h₃
  · have h₁₀ : 4 * μ = b / 3 := by rw [hμ]; ring
    linarith

/-! ### Clusters on the line -/

/-- A cluster with at least `n` points on the line usually has `n` points in a long window. -/
theorem real_largeAt_sdiff_le (hK : Summable K) {R : ℕ} (hR : 0 < R) (n : ℕ) :
    (lineLaw K).real (LargeAt n \ Rich R n 0) ≤ 2 * n * crossing K R / R := by
  have hmono : Monotone (Window.Exit R n) := fun M M' h ω ⟨hn, x, y, hx, hy, hyM, ho⟩ ↦
    ⟨hn, x, y, hx, hy, hyM.trans h, ho⟩
  refine (measureReal_mono (s₂ := ⋃ M, Window.Exit R n M) (fun ω hω ↦ ?_)
    (measure_ne_top _ _)).trans (le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (μ := lineLaw K) hmono)) (Window.real_exit_le hK hR n))
  exact (Window.largeAt_subset R n hω.1).resolve_left hω.2

theorem meager_le (hK : Summable K) (hs : s + 5 * q ≤ k) :
    meager K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 5 * q)) (2 ^ (s + 4 * q)) ≤
      (lineLaw K).real (Big (s - q) \ Big (s + 4 * q)) + 2 * (crossing K (2 ^ k) / 2 ^ q) := by
  have h₁ := real_largeAt_sdiff_le hK (R := 2 ^ (s + 5 * q)) (by positivity) (2 ^ (s + 4 * q))
  have h₂ : 2 * ((2 ^ (s + 4 * q) : ℕ) : ℝ) * crossing K (2 ^ (s + 5 * q)) / (2 ^ (s + 5 * q) : ℕ) ≤
      2 * (crossing K (2 ^ k) / 2 ^ q) := by
    have h₃ := crossing_mono hK (Nat.pow_le_pow_right two_pos hs)
    rw [show s + 5 * q = s + 4 * q + q by ring] at h₃ ⊢
    rw [pow_add 2 (s + 4 * q) q, Nat.cast_mul, mul_right_comm, ← div_div,
      mul_div_cancel_right₀ _ (by positivity), ← mul_div_assoc]
    push_cast
    rw [← pow_add]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine le_trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans (add_le_add_right (h₁.trans h₂) _))
  by_cases h : ω ∈ Big (s + 4 * q)
  · obtain ⟨T, hT, h'⟩ := TwoClusters.exists_finset h
    exact .inr ⟨⟨T, hT, h'⟩, hω.2⟩
  · exact .inl ⟨le_encard_of_rich hω.1, h⟩

theorem le_richness (hK : Summable K) (hq : q ≤ s) (hs : 2 ≤ s) (hk : s ≤ k) :
    theta K - 8 * (crossing K (2 ^ k) / 2 ^ q) ≤ richness K (2 ^ (s - 2)) (2 ^ (s - q)) := by
  refine le_trans (sub_le_sub_left ?_ _) (theta_sub_le_rich hK (by positivity) _)
  have h₁ := crossing_mono hK (Nat.pow_le_pow_right two_pos ((Nat.sub_le s 2).trans hk))
  have h₂ : ((2 ^ (s - q) : ℕ) : ℝ) * 2 ^ q = 2 ^ s := by
    push_cast
    rw [← pow_add, Nat.sub_add_cancel hq]
  have h₃ : ((2 ^ (s - 2) : ℕ) : ℝ) * 4 = 2 ^ s := by
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hs]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 2 * ((2 ^ (s - q) : ℕ) : ℝ) * crossing K (2 ^ (s - 2)) * 2 ^ q
      = 2 * crossing K (2 ^ (s - 2)) * (((2 ^ (s - q) : ℕ) : ℝ) * 2 ^ q) := by ring
    _ ≤ 2 * crossing K (2 ^ k) * (((2 ^ (s - q) : ℕ) : ℝ) * 2 ^ q) := by gcongr
    _ = 8 * crossing K (2 ^ k) * (2 ^ (s - 2) : ℕ) := by
        rw [h₂, ← h₃]
        ring

/-! ### Terms that tend to zero -/

/-- The number of binary digits. -/
def lg (k : ℕ) : ℕ := Nat.log 2 k + 1

theorem lt_two_pow_lg (k : ℕ) : k < 2 ^ lg k := Nat.lt_pow_succ_log_self one_lt_two k

theorem two_pow_lg_le (hk : k ≠ 0) : 2 ^ lg k ≤ 2 * k := by
  rw [lg, pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hk)

theorem tendsto_log_two : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨2 ^ b, fun _ hk ↦ Nat.le_log_of_pow_le one_lt_two hk⟩

theorem tendsto_lg_div_sqrt : Tendsto (fun k : ℕ ↦ (lg k : ℝ) / √k) atTop (𝓝 0) := by
  set r : ℝ := (√2)⁻¹ with hr
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))
  have h₁ : Tendsto (fun j : ℕ ↦ (j : ℝ) * r ^ j + r ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one hr₀.le hr₁).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁)
  refine squeeze_zero' (.of_forall fun k ↦ by positivity) ?_ (h₁.comp tendsto_log_two)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h₂ : ((2 : ℝ) ^ Nat.log 2 k) ≤ k := by
    exact_mod_cast Nat.pow_log_le_self 2 hk.ne'
  have h₃ : √2 ^ Nat.log 2 k ≤ √k := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    exact h₂
  have h₄ : (0 : ℝ) < √2 ^ Nat.log 2 k := by positivity
  simp only [Function.comp_apply]
  rw [hr, inv_pow, ← add_one_mul, ← div_eq_mul_inv, lg]
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) h₄ h₃

theorem eventually_rough_le {c : ℝ} (hc : 0 < c) : ∀ᶠ k : ℕ in atTop,
    16 * ((k : ℝ) + 3) * 2 ^ k * Real.exp (-(c * (k + 1) ^ 2)) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  have h₁ : Tendsto (fun k : ℕ ↦ 48 * (((k : ℝ) + 1) ^ 3 * Real.exp (-((k : ℝ) + 1)))) atTop
      (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul 48
  filter_upwards [h₁.eventually_le_const one_pos,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / c)] with k hk hkc
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h₂ : (2 : ℝ) ^ k ≤ Real.exp (k + 1) := by
    calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) k
      _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h₃ : Real.exp (-(c * ((k : ℝ) + 1) ^ 2)) ≤ Real.exp (-(k + 1) + -(k + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have h₄ : 2 ≤ c * (k + 1) := by
      rw [div_le_iff₀ hc] at hkc
      nlinarith
    nlinarith
  have h₄ : (2 : ℝ) ^ k * Real.exp (-(c * ((k : ℝ) + 1) ^ 2)) ≤ Real.exp (-(k + 1)) := by
    refine (mul_le_mul h₂ h₃ (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [le_div_iff₀ (by positivity)]
  have h₅ : 0 ≤ Real.exp (-((k : ℝ) + 1)) := (Real.exp_pos _).le
  calc _ = 16 * ((k : ℝ) + 3) * (k + 1) ^ 2 *
        (2 ^ k * Real.exp (-(c * ((k : ℝ) + 1) ^ 2))) := by ring
    _ ≤ 16 * ((k : ℝ) + 3) * (k + 1) ^ 2 * Real.exp (-(k + 1)) := by gcongr
    _ ≤ 48 * (((k : ℝ) + 1) ^ 3 * Real.exp (-((k : ℝ) + 1))) := by
        have h₆ : 16 * ((k : ℝ) + 3) * (k + 1) ^ 2 ≤ 48 * (k + 1) ^ 3 := by
          have : 0 ≤ ((k : ℝ) + 1) ^ 2 := by positivity
          nlinarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₆ h₅
    _ ≤ 1 := hk

theorem rough_le {ϑ θ : ℝ} (hθ : 0 < θ) (hϑ : θ / 2 ≤ ϑ) (hq : 1 ≤ q) (hs : s + 8 * q ≤ k)
    (hk : ((k : ℝ) + 1) ^ 2 ≤ 2 ^ q) :
    rough ϑ s q ≤ 16 * ((k : ℝ) + 3) * 2 ^ k * Real.exp (-((θ / 200) ^ 2 * (k + 1) ^ 2)) := by
  have h₁ : (2 : ℝ) * ((2 ^ (q - 1) : ℕ) : ℝ) = 2 ^ q := by
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hq]
  have h₂ : Real.exp (-(2 * (ϑ / 100) ^ 2 * (2 ^ (q - 1) : ℕ))) ≤
      Real.exp (-((θ / 200) ^ 2 * (k + 1) ^ 2)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [show 2 * (ϑ / 100) ^ 2 * ((2 ^ (q - 1) : ℕ) : ℝ) =
      (ϑ / 100) ^ 2 * (2 * ((2 ^ (q - 1) : ℕ) : ℝ)) by ring, h₁]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hk (by positivity)
      (by positivity)
  have h₃ : (2 : ℝ) ^ (6 * q + 3) * ((2 ^ s : ℕ) * 2) ≤ 16 * 2 ^ k := by
    push_cast
    rw [← pow_succ, ← pow_add, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have h₄ : ((6 * q + 3 : ℕ) : ℝ) ≤ k + 3 := by exact_mod_cast (by omega : 6 * q + 3 ≤ k + 3)
  calc rough ϑ s q = (6 * q + 3 : ℕ) * (2 ^ (6 * q + 3) * ((2 ^ s : ℕ) * 2)) *
        Real.exp (-(2 * (ϑ / 100) ^ 2 * (2 ^ (q - 1) : ℕ))) := by
        unfold rough
        ring
    _ ≤ (k + 3) * (16 * 2 ^ k) * Real.exp (-((θ / 200) ^ 2 * (k + 1) ^ 2)) := by gcongr
    _ = _ := by ring

/-! ### A cluster of positive density -/

/-- If the mean loss of the largest blocks is small, then some cluster of the interval has a
positive proportion of its points. -/
theorem Scale.le_real_cluster {β : ℝ≥0} {τ μ ε θ : ℝ} (H : Scale K β τ μ ε s q) (hθ : 0 < θ)
    (hϑ : θ / 2 ≤ richness K (2 ^ (s - 2)) (2 ^ (s - q)))
    (h₁ : away K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 6 * q)) (2 ^ (s + 6 * q + 1)) ≤ θ / 32)
    (h₂ : rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q ≤ 1 / 4) :
    1 / 2 ≤ (lineLaw K).real {ω | ∃ x : Fin (2 ^ (s + 6 * q + 1) + 2 * 2 ^ (s + 6 * q)),
      θ / 16 * (2 ^ (s + 6 * q + 1) + 2 * 2 ^ (s + 6 * q) : ℕ) ≤ #(internalCluster _ ω x)} := by
  set W := 2 ^ (s + 6 * q) with hW
  set h := 2 ^ (s + 6 * q + 1) with hh
  set R := 2 ^ (s - 2) with hR
  set n := 2 ^ (s - q) with hn
  have hhW : h = 2 * W := by rw [hh, hW, pow_succ, mul_comm]
  have hh₀ : 0 < h := by positivity
  have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr hh₀
  have hq := H.one_le
  let P (ω : IntervalEdge (h + 2 * W) → Bool) : Prop := ∃ x : Fin (h + 2 * W),
    θ / 16 * (h + 2 * W : ℕ) ≤ #({y | (interval (h + 2 * W)).Linked (openBonds ω) x y} : Finset _)
  have h₃ : prob (rate K (h + 2 * W)) (fun ω ↦ ¬P ω) ≤ 1 / 2 := by
    refine (prob_mono (Q := fun ω ↦ cnt (rich R n ω) W h < richness K R n / 2 * h ∨
      θ / 8 ≤ loss (interval (h + 2 * W)) (openBonds ω) (rich R n ω) W h) fun ω hω ↦ ?_).trans
        ((prob_or_le _ _ _).trans ?_)
    · by_contra! hno
      obtain ⟨h₃, h₄⟩ := hno
      refine hω ?_
      have : Nonempty (Fin (h + 2 * W)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite
        (f := fun x ↦ held (interval (h + 2 * W)) (openBonds ω) (rich R n ω) x W h)
      refine ⟨x, ?_⟩
      have h₅ : held (interval (h + 2 * W)) (openBonds ω) (rich R n ω) x W h ≤
          #({y | (interval (h + 2 * W)).Linked (openBonds ω) x y} : Finset _) :=
        Nat.cast_le.mpr (card_le_card (inter_subset_left.trans inter_subset_right))
      refine le_trans ?_ h₅
      rw [loss, ← hx, div_lt_iff₀ hh'] at h₄
      have h₆ : ((h + 2 * W : ℕ) : ℝ) = 2 * h := by
        rw [← hhW]
        push_cast
        ring
      rw [h₆]
      nlinarith
    · have h₃ := H.prob_few_le (N := h + 2 * W) (o := W) (i := s + 6 * q + 1) (by omega)
        (Scale.radius_le _) (by have := Scale.radius_le (s := s) (6 * q); omega)
      have h₄ := (prob_le_div (u := rate K (h + 2 * W)) (P := fun ω ↦
        θ / 8 ≤ loss (interval (h + 2 * W)) (openBonds ω) (rich R n ω) W h)
        (fun ω ↦ loss_nonneg _ _) (show 0 < θ / 8 by positivity) fun ω hω ↦ hω).trans
          (div_le_div_of_nonneg_right h₁ (by positivity))
      have h₅ : θ / 32 / (θ / 8) = 1 / 4 := by
        field_simp
        norm_num
      rw [h₅] at h₄
      linarith [h₃.trans h₂]
  rw [prob_not] at h₃
  have h₄ := lineLaw_see K 0 (h + 2 * W) P
  unfold prob at h₃
  rw [← h₄] at h₃
  have h₅ : {ω : Config 1 | P (see 0 (h + 2 * W) ω)} = {ω | ∃ x : Fin (h + 2 * W),
      θ / 16 * (h + 2 * W : ℕ) ≤ #(internalCluster _ ω x)} := rfl
  rw [h₅] at h₃
  linarith

end Chain
end StatMech.Excess
