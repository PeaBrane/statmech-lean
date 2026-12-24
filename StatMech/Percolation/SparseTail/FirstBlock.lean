module

public import StatMech.Percolation.PowersOfTwo.Criterion
public import StatMech.Percolation.SparseTail.Block
public import StatMech.Percolation.SparseTail.Errors
public import StatMech.Percolation.SparseTail.Parameters

/-!
# The existence of a first block

If there is percolation at `β J`, then there is a first block for the renormalization. It is good
with probability close to one at `β J`. The other conditions hold for all parameters in `[β / 2, β]`
at which a point is rich with probability at least `θ / 3`, where `θ` is the density at `β J`.

* `SparseTail.FirstBlock`: the conditions on the block.
* `SparseTail.exists_firstBlock`: the existence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NNReal Filter Topology Finset Classical
open Peapods.LongRange
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess.SparseTail
open Digits Fibres SparseCube TailScales

variable {J : ℕ → ℝ≥0} {D : ℕ → ℕ} {g : ℕ → ℝ} {c A : ℝ} {β : ℝ≥0}

/-- A first block at `β J` that can also be used at parameters slightly below `β`. Rich points have
the window `R` and the size `n`. -/
structure FirstBlock (J : ℕ → ℝ≥0) (D : ℕ → ℕ) (A : ℝ) (β : ℝ≥0) (θ ε G q : ℝ) {I : Type}
    [Fintype I] (B : Marks I) (s R n j₀ f : ℕ) : Prop where
  s_le : s ≤ j₀
  growth : ∀ j ≥ j₀, j ^ 4 * D j ≤ D (j + 1)
  size_le : B.size ≤ D j₀
  f_pos : 0 < f
  fiber : ∀ y, #{i | B.pos i = y} ≤ f
  good : (lineLaw (β • J)).real (B.Good B.size {0} (θ ^ 2 / 72 / 16))ᶜ < ε
  rich : θ / 2 ≤ (lineLaw (β • J)).real (Rich R n 0)
  thin : ∀ K : ℕ → ℝ≥0, θ / 3 ≤ (lineLaw K).real (Rich R n 0) → ∀ d ≥ B.size,
    (lineLaw K).real (B.Thin d (θ ^ 2 / 72)) ≤ q
  rate : ∀ β' : ℝ≥0, (β : ℝ) / 2 ≤ β' → ∀ t : ℕ, G * Real.exp (-(A * t)) ≤
    ((β' • J) (D (j₀ + t)) : ℝ) * (θ ^ 2 / 72 / 4 * (Fintype.card I / f))

theorem tendsto_two_pow_digits : Tendsto (fun r ↦ (2 : ℝ) ^ digits r) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_log_natCast
  filter_upwards [eventually_ge_atTop 2, tendsto_log_natCast.eventually_ge_atTop 1] with r h₁ h₂
  exact (le_self_pow₀ h₂ two_ne_zero).trans (sq_log_le_two_pow h₁)

theorem eventually_le_digits (m₀ : ℕ) : ∀ᶠ r : ℕ in atTop, m₀ ≤ digits r := by
  filter_upwards [tendsto_two_pow_digits.eventually_ge_atTop (2 ^ m₀)] with r h
  exact (pow_le_pow_iff_right₀ one_lt_two).mp h

theorem eventually_exp_le {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    ∀ᶠ r : ℕ in atTop, 2 * Real.exp (-(b * 2 ^ digits r)) ≤ q := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_two_pow_digits.const_mul_atTop hb)).const_mul 2
  rw [mul_zero] at h
  exact (h.eventually_lt_const hq).mono fun r hr ↦ hr.le

/-- **The existence of a first block.** -/
theorem exists_firstBlock (h : SparseTail J D g c A) (hJ : Summable J) (hc : 0 < c)
    (hθ : 0 < theta (β • J)) {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (G : ℝ) (s : ℕ) :
    ∃ (k m : ℕ) (B : Marks ((Fin k → Bool) × (Fin m → Bool))) (R n j₀ f : ℕ),
      FirstBlock J D A β (theta (β • J)) ε G q B s R n j₀ f := by
  have hA := h.nonneg hc
  have hβ : 0 < β := Criterion.pos_of_theta_pos hθ
  obtain ⟨θ, hθ'⟩ : ∃ θ, θ = theta (β • J) := ⟨_, rfl⟩
  rw [← hθ'] at hθ ⊢
  have hθ₂ : 0 < θ ^ 2 := by positivity
  obtain ⟨w, hw⟩ := exists_nat_ge (Real.exp (2 * (A + 2)))
  have hw₀ : 0 < w := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hw)
  have hw' : Real.exp (2 * (A + 2)) ≤ 2 * w + 1 := by linarith [Real.exp_pos (2 * (A + 2))]
  obtain ⟨C, hC, i₁, hsplit⟩ := h.exists_split_le (B := 2 * A + 12) hJ hc hβ (by linarith)
  obtain ⟨i₂, hi₂⟩ := eventually_atTop.mp (h.eventually_mul_le (4 * w + 1))
  obtain ⟨i₃, hi₃⟩ := eventually_atTop.mp h.growth
  obtain ⟨i₀, h₀₁, h₀₂, h₀₃⟩ : ∃ i₀, i₁ ≤ i₀ ∧ i₂ ≤ i₀ ∧ 1 ≤ i₀ :=
    ⟨max (max i₁ i₂) 1, by omega, by omega, by omega⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = θ ^ 2 / 72 / 48 := ⟨_, rfl⟩
  have hδ₀ : 0 < δ := by rw [hδ]; positivity
  obtain ⟨τ, hτ, m₀, -, hfib⟩ := real_fibre_not_good_le (half_pos hθ) hδ₀
  obtain ⟨κ, hκ, herr⟩ := exists_error_lt (c₁ := 4 * w) (v₀ := θ ^ 2 / 4) (by positivity) hδ₀ hτ hC
    (by positivity) hε
  obtain ⟨r, ⟨r', hn, hρ⟩, hsplit, herr, hrich, hrate, hexp, hl, hm₀, hm, hN, hL, hrs, hr₃⟩ :=
    ((frequently_scale (β • J) hc hA (B := 2 * A + 12) (by linarith) h.monotone h.lower h.step
      hκ).and_eventually (hsplit.and (herr.and ((h.eventually_rich hJ hc (hθ' ▸ hθ)).and
        ((h.eventually_rate (B := 2 * A + 12) hc (by linarith) hβ (b := θ ^ 2 / 72) (by positivity)
          G i₀).and
          ((eventually_exp_le (b := θ ^ 2 / 36) (by positivity) hq).and
            ((tendsto_sub_digits.eventually_ge_atTop i₀).and ((eventually_le_digits m₀).and
              (eventually_two_mul_digits_le.and ((eventually_forall_ge_atTop.mpr h.crossing_le).and
                ((tendsto_sub_digits.eventually h.crossing_le).and
                  ((eventually_ge_atTop (max s 4)).and (eventually_ge_atTop i₃))))))))))))).exists
  rw [← hθ'] at hrich
  have hrr := hn.lt
  obtain ⟨N, hN₁, hN₂, hN₃⟩ := hN r' hrr.le
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := hL
  have hrich := hrich.2 L hL₁ hL₃
  have hN₄ : 4 * D (r + 1) ≤ N :=
    (Nat.mul_le_mul (by omega) (h.strictMono.monotone hrr)).trans hN₁
  have hS := shape h.strictMono hw₀ (fun j hj ↦ hi₂ j (h₀₂.trans hj)) hl (by omega) hL₂ hN₄
  have hN₈ : 8 ≤ N := by
    have h₁ : r + 1 ≤ D (r + 1) := h.strictMono.le_apply
    omega
  set n := lowerSize g A r
  set ϑ := (lineLaw (β • J)).real (Rich (L / 4) n 0) with hϑ
  have hϑ₂ : θ ^ 2 / 4 ≤ ϑ ^ 2 := by
    refine (le_of_eq ?_).trans (pow_le_pow_left₀ (half_pos hθ).le hrich 2)
    ring
  have hr₀ : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  obtain ⟨y, hy, hle⟩ := exists_position (β • J) hS hN₈ hδ₀ n (upperSize g r)
    (ρ := (lineLaw (β • J)).real (AtLeast n \ AtLeast (upperSize g r))) (β := C / (r : ℝ) ^ 4)
    (η := Real.exp (-(2 : ℝ) ^ ((digits r : ℝ) / 2))) (by rw [hδ]; linarith) hτ
    (fun y u hy ↦ by
      have hplace (z : Fin (digits r) → Bool) := (hS.place_le hy (u, z)).2
      simp only [place] at hplace
      refine (hfib (K := β • J) (N := N) (R := L / 4) (n := n) (M := upperSize g r)
        (w := y + 1 + lift (longStep D i₀ r w) u) hm₀ hrich hS.growth
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num)) hS.window) (by omega)
        fun z ↦ by have := hplace z; omega).trans ?_
      refine add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦
        add_le_add_left ?_ _) (by positivity)) _
      rw [Criterion.real_defective]
      exact measureReal_mono (defective_subset _ _ _))
    (fun j hj ↦ hsplit r' N hn hN₁ hN₃ _ (by omega) (by omega) _ _)
    fun i ↦ hsplit r' N hn hN₁ hN₃ _ (by omega)
      (by have := (finProdFinEquiv.symm i).1.2; omega) _ _
  have hgood := hle.trans_lt (herr _ (by
    have h₁ : ((r + 1 - i₀) * (2 * w) : ℕ) ≤ 4 * w * r := by
      calc (r + 1 - i₀) * (2 * w) ≤ r * (2 * w) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 4 * w * r := by
          rw [mul_comm r]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    exact_mod_cast h₁) _ _ hρ hϑ₂)
  refine ⟨_, _, marks hS hy n, L / 4, n, r' + 1, 2 ^ digits r * w.centralBinom ^ (r + 1 - i₀), ?_⟩
  exact
  { s_le := by omega
    growth := fun j hj ↦ hi₃ j (by omega)
    size_le := by
      change N ≤ D (r' + 1)
      omega
    f_pos := Nat.mul_pos (by positivity) (pow_pos w.centralBinom_pos _)
    fiber := card_place_le (card_lift_le (fun j _ ↦ hi₂ (i₀ + j) (by omega))
      (h₀₃.trans h.strictMono.le_apply))
    good := (measureReal_mono (Set.compl_subset_compl.mpr (captured_subset_good hS hy
      (by rw [hδ]; linarith)))).trans_lt hgood
    rich := hrich
    thin := fun K hK d hd ↦ by
      have h₁ : θ ^ 2 / 9 ≤ (lineLaw K).real (Rich (L / 4) n 0) ^ 2 := by
        refine (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity) hK 2)
        ring
      refine (measureReal_mono (Marks.thin_mono _ (by linarith))).trans
        ((real_thin_le K hS hy n hd).trans (le_trans ?_ hexp))
      have h₂ : θ ^ 2 / 36 ≤ (lineLaw K).real (Rich (L / 4) n 0) ^ 2 / 4 := by linarith
      gcongr
    rate := fun β' hβ' t ↦ by
      refine hrate r' hn β' hβ' t _ ((exp_le_card_div hw' (r + 1 - i₀) (digits r)).trans_eq ?_)
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      rfl }

end StatMech.Excess.SparseTail
