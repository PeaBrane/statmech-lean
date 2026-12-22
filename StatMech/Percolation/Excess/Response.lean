module

public import StatMech.Percolation.Excess.Finite

/-!
# A lower bound for the response of the excess in a finite network

Give a cluster `C` the weight `exp (-h |C|)`. Adding an edge between the clusters `C` and `C'`
changes the total weight by at least `(1 - exp (-h |C|)) (1 - exp (-h |C'|)) - 1`. By Harris's
inequality the mean excess therefore responds to added rates `v` at least like `∑_e v e m m'`,
where `m` and `m'` are the means of `1 - exp (-h |C|)` at the two ends of `e`, up to an error
controlled by `profile`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess

/-! ### Two functions of the cluster size -/

/-- The probability `1 - exp (-h n)` that a cluster of size `n` is hit at rate `h` per vertex. -/
def hit (h : ℝ) (n : ℕ) : ℝ := 1 - Real.exp (-(h * n))

/-- `γ(h n)` with `γ(t) = 1 - (1 - exp (-t)) / t`, and `γ(0) = 0`. -/
def profile (h : ℝ) (n : ℕ) : ℝ := (h * n - hit h n) / (h * n)

variable {h : ℝ}

theorem hit_mono (hh : 0 ≤ h) : Monotone (hit h) := fun _ _ hmn ↦
  sub_le_sub_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hh))) _

theorem hit_mem_Icc (hh : 0 ≤ h) (n : ℕ) : hit h n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh n.cast_nonneg))),
    sub_le_self _ (Real.exp_pos _).le⟩

theorem hit_le (n : ℕ) : hit h n ≤ h * n := by
  have := Real.add_one_le_exp (-(h * n))
  unfold hit
  linarith

/-- `(1 - exp (-t)) / t` decreases in `t > 0`. -/
theorem slope_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (1 - Real.exp (-t)) / t ≤ (1 - Real.exp (-s)) / s := by
  have ht : 0 < t := hs.trans_le hst
  have hc := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ 0) (div_nonneg hs.le ht.le)
    (sub_nonneg.mpr ((div_le_one ht).mpr hst)) (add_sub_cancel _ _)
  have he : s / t * -t + (1 - s / t) * 0 = -s := by field_simp; ring
  simp only [smul_eq_mul, he, Real.exp_zero, mul_one] at hc
  rw [div_le_div_iff₀ ht hs]
  have := mul_le_mul_of_nonneg_right hc ht.le
  have he' : (s / t * Real.exp (-t) + (1 - s / t)) * t = s * Real.exp (-t) + t - s := by
    field_simp
    ring
  linarith

theorem profile_eq (hh : 0 < h) {n : ℕ} (hn : 0 < n) : profile h n = 1 - hit h n / (h * n) := by
  have : h * n ≠ 0 := (mul_pos hh (Nat.cast_pos.mpr hn)).ne'
  rw [profile, _root_.sub_div, div_self this]

theorem profile_nonneg (hh : 0 ≤ h) (n : ℕ) : 0 ≤ profile h n :=
  div_nonneg (sub_nonneg.mpr (hit_le n)) (mul_nonneg hh n.cast_nonneg)

theorem profile_le_one (hh : 0 ≤ h) (n : ℕ) : profile h n ≤ 1 :=
  div_le_one_of_le₀ (sub_le_self _ (hit_mem_Icc hh n).1) (mul_nonneg hh n.cast_nonneg)

theorem profile_mono (hh : 0 < h) : Monotone (profile h) := by
  intro m n hmn
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [profile] using profile_nonneg hh.le n
  · rw [profile_eq hh hm, profile_eq hh (hm.trans_le hmn)]
    exact sub_le_sub_left (slope_anti (mul_pos hh (Nat.cast_pos.mpr hm))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hh.le)) _

/-- The profile is at most linear. -/
theorem profile_le (hh : 0 ≤ h) (n : ℕ) : profile h n ≤ h * n := by
  rcases (mul_nonneg hh n.cast_nonneg).eq_or_lt with h₀ | h₀
  · rw [profile, ← h₀, div_zero]
  rw [profile, div_le_iff₀ h₀]
  -- This is `t - 1 + exp (-t) ≤ t²` for `t ≥ 0`.
  have h₁ := Real.add_one_le_exp (h * n)
  have h₂ : Real.exp (-(h * n)) ≤ 1 / (h * n + 1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h₁
  have h₃ : 1 / (h * n + 1) ≤ 1 - h * n + (h * n) * (h * n) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg h₀.le (mul_nonneg h₀.le h₀.le)]
  unfold hit
  linarith

/-! ### Weighted cluster sums -/

variable {V E : Type*} [Fintype V] (G : Network V E)

/-- The sum of `exp (-h |C|)` over clusters is the number of clusters, minus `h` per vertex, plus
`h` times the sum of the profile. -/
theorem clusterSum_exp (hh : 0 < h) (A : Finset E) :
    clusterSum G A (fun n ↦ Real.exp (-(h * n))) =
      G.count A - h * Fintype.card V + h * ∑ x, profile h (size G A x) := by
  rw [← clusterSum_one, clusterSum, clusterSum, mul_sum, ← card_univ, mul_comm h, ← nsmul_eq_mul,
    ← sum_const, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  have : (size G A x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (size_pos G A x).ne'
  rw [profile, hit]
  field_simp
  ring

/-- Opening an edge raises the weighted number of clusters by at least the product of the two
hitting probabilities, minus one. -/
theorem hit_mul_hit_le [DecidableEq E] (hh : 0 ≤ h) (A : Finset E) (e : E) :
    hit h (size G A (G.src e)) * hit h (size G A (G.dst e)) ≤
      1 + (clusterSum G (insert e A) (fun n ↦ Real.exp (-(h * n))) -
        clusterSum G A fun n ↦ Real.exp (-(h * n))) := by
  by_cases he : G.Linked A (G.src e) (G.dst e)
  · have : clusterSum G (insert e A) (fun n ↦ Real.exp (-(h * n))) =
        clusterSum G A fun n ↦ Real.exp (-(h * n)) :=
      sum_congr rfl fun x _ ↦ by rw [size_insert_of_linked G A e he]
    rw [this, sub_self, add_zero]
    exact (mul_le_of_le_one_right (hit_mem_Icc hh _).1 (hit_mem_Icc hh _).2).trans
      (hit_mem_Icc hh _).2
  · rw [clusterSum_insert G A e _ he]
    push_cast
    rw [mul_add, neg_add, Real.exp_add]
    unfold hit
    linarith

variable [Fintype E]

theorem size_openBonds_mono (x : V) : Monotone fun ω ↦ size G (openBonds ω) x :=
  fun _ _ hω ↦ size_mono G (openBonds_mono hω) x

/-- The response of the mean excess of a finite network to added rates `v`, for every `h > 0`. -/
theorem response_le (hh : 0 < h) (u v : E → ℝ≥0) :
    ∑ e, (v e : ℝ) * (bitMean (fun e ↦ u e) (fun ω ↦ hit h (size G (openBonds ω) (G.src e))) *
        bitMean (fun e ↦ u e) fun ω ↦ hit h (size G (openBonds ω) (G.dst e))) -
      h * ∑ x, (bitMean (fun e ↦ (u + v) e) (fun ω ↦ profile h (size G (openBonds ω) x)) -
        bitMean (fun e ↦ u e) fun ω ↦ profile h (size G (openBonds ω) x)) ≤
    meanExcess G (u + v) - meanExcess G u := by
  let W : (E → Bool) → ℝ := fun ω ↦ clusterSum G (openBonds ω) fun n ↦ Real.exp (-(h * n))
  have hu : 0 ≤ fun e ↦ (u e : ℝ) := fun e ↦ (u e).2
  have hv : 0 ≤ fun e ↦ (v e : ℝ) := fun e ↦ (v e).2
  have hm (x : V) : Monotone fun ω ↦ hit h (size G (openBonds ω) x) :=
    (hit_mono hh.le).comp (size_openBonds_mono G x)
  have hd (s : ℝ) : HasDerivAt
      (fun s ↦ ∑ e, ((u e : ℝ) + s * v e) + bitMean (fun e ↦ (u e : ℝ) + s * v e) W)
      (∑ e, (v e : ℝ) * bitMean (fun e ↦ (u e : ℝ) + s * v e)
        fun ω ↦ 1 + (W (Function.update ω e true) - W ω)) s := by
    have h₁ : HasDerivAt (fun s ↦ ∑ e, ((u e : ℝ) + s * v e)) (∑ e, (v e : ℝ)) s := by
      refine HasDerivAt.fun_sum fun e _ ↦ ?_
      simpa using ((hasDerivAt_id s).mul_const (v e : ℝ)).const_add (u e : ℝ)
    refine (h₁.add (hasDerivAt_bitMean _ _ W s)).congr_deriv ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [bitMean_add, bitMean_const, mul_one_add]
  have key := add_le_of_hasDerivAt (c := ∑ e, (v e : ℝ) *
      (bitMean (fun e ↦ u e) (fun ω ↦ hit h (size G (openBonds ω) (G.src e))) *
        bitMean (fun e ↦ u e) fun ω ↦ hit h (size G (openBonds ω) (G.dst e)))) hd
    fun s hs ↦ sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (v e).2
  · have hW (w : E → ℝ) : bitMean w W = bitMean w (fun ω ↦ (G.count (openBonds ω) : ℝ)) -
        h * Fintype.card V + h * ∑ x, bitMean w fun ω ↦ profile h (size G (openBonds ω) x) := by
      simp only [W, clusterSum_exp G hh]
      rw [bitMean_add, bitMean_sub, bitMean_const, bitMean_const_mul, bitMean_sum]
    simp only [zero_mul, add_zero, one_mul, hW] at key
    rw [meanExcess_eq, meanExcess_eq, sum_sub_distrib]
    simp only [Pi.add_apply, NNReal.coe_add] at key ⊢
    linarith
  · have hs' := line_nonneg hu hv hs.1
    have hle : (fun e ↦ (u e : ℝ)) ≤ fun e ↦ (u e : ℝ) + s * v e := fun e ↦
      le_add_of_nonneg_right (mul_nonneg hs.1 (hv e))
    refine (mul_le_mul (bitMean_mono_rates hu hle (hm _)) (bitMean_mono_rates hu hle (hm _))
      (bitMean_nonneg hu fun _ ↦ (hit_mem_Icc hh.le _).1)
      (bitMean_nonneg hs' fun _ ↦ (hit_mem_Icc hh.le _).1)).trans ?_
    refine (harris hs' (hm _) (hm _)).trans (bitMean_le hs' fun ω ↦ ?_)
    simp only [W, openBonds_update]
    exact hit_mul_hit_le G hh.le _ e

/-! ### Deleting rates cannot make a finite cluster infinite -/

/-- If each vertex has added rate at most `c`, then a cluster of the denser network is large only
if the cluster of the sparser one is large or receives an added edge. The second event has
probability at most `1 - exp (-c n)` for a cluster of size `n`. -/
theorem large_le_hit {c : ℝ} (hc : 0 ≤ c) (u v : E → ℝ≥0)
    (hv : ∀ y, ∑ e with G.src e = y ∨ G.dst e = y, (v e : ℝ) ≤ c) (x : V) (M : ℕ) :
    bitMean (fun e ↦ (u + v) e) (fun ω ↦ if M ≤ size G (openBonds ω) x then 1 else 0) ≤
      bitMean (fun e ↦ u e) (fun ω ↦ hit c (size G (openBonds ω) x)) + Real.exp (-(c * M)) := by
  let S : (E → Bool) → ℕ := fun ω ↦ size G (openBonds ω) x
  let g : ℝ → (E → Bool) → ℝ := fun s ω ↦
    if M ≤ S ω then 0 else Real.exp (-(c * (1 - s) * S ω))
  have hg (s : ℝ) (ω : E → Bool) : HasDerivAt (fun s ↦ g s ω) (c * S ω * g s ω) s := by
    by_cases hS : M ≤ S ω
    · simpa only [g, ite_eq_left hS, mul_zero] using hasDerivAt_const s (0 : ℝ)
    · simp only [g, ite_eq_right hS]
      have h₁ : HasDerivAt (fun s : ℝ ↦ -(c * (1 - s) * S ω)) (-(c * (-1) * S ω)) s :=
        ((((hasDerivAt_id s).const_sub 1).const_mul c).mul_const (S ω : ℝ)).neg
      exact h₁.exp.congr_deriv (by ring)
  have hg₀ (s : ℝ) (ω : E → Bool) : 0 ≤ g s ω := by
    dsimp only [g]
    split_ifs
    exacts [le_rfl, (Real.exp_pos _).le]
  -- The added edges that touch the cluster have total rate at most `c` times its size.
  have touch (ω : E → Bool) : ∑ e with G.Linked (openBonds ω) x (G.src e) ∨
      G.Linked (openBonds ω) x (G.dst e), (v e : ℝ) ≤ c * S ω := by
    let C := univ.filter fun y ↦ G.Linked (openBonds ω) x y
    have single (e : E) (y : V) (hy : y ∈ C) (h : G.src e = y ∨ G.dst e = y) :
        (v e : ℝ) ≤ ∑ y ∈ C, if G.src e = y ∨ G.dst e = y then (v e : ℝ) else 0 := by
      refine le_trans (le_of_eq (ite_eq_left h).symm) (single_le_sum
        (f := fun y ↦ if G.src e = y ∨ G.dst e = y then (v e : ℝ) else 0) (fun y _ ↦ ?_) hy)
      split_ifs <;> simp
    calc _ ≤ ∑ e, ∑ y ∈ C, if G.src e = y ∨ G.dst e = y then (v e : ℝ) else 0 := by
          rw [sum_filter]
          refine sum_le_sum fun e _ ↦ ?_
          split_ifs with h
          · rcases h with h | h
            · exact single e _ (mem_filter.mpr ⟨mem_univ _, h⟩) (.inl rfl)
            · exact single e _ (mem_filter.mpr ⟨mem_univ _, h⟩) (.inr rfl)
          · exact sum_nonneg fun y _ ↦ by split_ifs <;> simp
      _ = ∑ y ∈ C, ∑ e with G.src e = y ∨ G.dst e = y, (v e : ℝ) := by
          rw [sum_comm]
          exact sum_congr rfl fun y _ ↦ (sum_filter _ _).symm
      _ ≤ ∑ _y ∈ C, c := sum_le_sum fun y _ ↦ hv y
      _ = c * S ω := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
  have key := add_le_of_hasDerivAt (c := 0)
    (fun s ↦ hasDerivAt_bitMean' (fun e ↦ (u e : ℝ)) (fun e ↦ (v e : ℝ)) (hg s)) fun s hs ↦ by
      have hw := line_nonneg (fun e ↦ (u e).2) (fun e ↦ (v e).2) hs.1 (a := fun e ↦ (u e : ℝ))
        (v := fun e ↦ (v e : ℝ))
      simp only [← bitMean_const_mul]
      rw [← bitMean_sum, ← bitMean_add]
      refine bitMean_nonneg hw fun ω ↦ ?_
      have h₁ : -(∑ e with G.Linked (openBonds ω) x (G.src e) ∨
          G.Linked (openBonds ω) x (G.dst e), (v e : ℝ) * g s ω) ≤
          ∑ e, (v e : ℝ) * (g s (Function.update ω e true) - g s ω) := by
        rw [sum_filter, ← sum_neg_distrib]
        refine sum_le_sum fun e _ ↦ ?_
        split_ifs with he
        · have := mul_nonneg (NNReal.coe_nonneg (v e)) (hg₀ s (Function.update ω e true))
          change _ ≤ (v e : ℝ) * _
          rw [mul_sub]
          linarith
        · rw [not_or] at he
          have : S (Function.update ω e true) = S ω := by
            simp only [S, openBonds_update]
            exact size_insert_of_not_touch G _ e x he.1 he.2
          simp only [g, this, sub_self, mul_zero, neg_zero, le_refl]
      have h₂ := mul_le_mul_of_nonneg_right (touch ω) (hg₀ s ω)
      rw [sum_mul] at h₂
      linarith
  have h₀ : 1 - bitMean (fun e ↦ (u e : ℝ)) (fun ω ↦ hit c (S ω)) - Real.exp (-(c * M)) ≤
      bitMean (fun e ↦ (u e : ℝ)) (g 0) := by
    rw [one_sub_bitMean, ← bitMean_const (fun e ↦ (u e : ℝ)) (Real.exp (-(c * M))), ← bitMean_sub]
    refine bitMean_le (fun e ↦ (u e).2) fun ω ↦ ?_
    dsimp only [g, hit]
    split_ifs with hS
    · have : Real.exp (-(c * S ω)) ≤ Real.exp (-(c * M)) := Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS) hc))
      linarith
    · have := Real.exp_pos (-(c * M))
      rw [sub_zero, mul_one]
      linarith
  have h₁ : bitMean (fun e ↦ ((u + v) e : ℝ)) (fun ω ↦ if M ≤ S ω then 1 else 0) =
      1 - bitMean (fun e ↦ (u e : ℝ) + 1 * v e) (g 1) := by
    rw [one_sub_bitMean]
    simp only [Pi.add_apply, NNReal.coe_add, one_mul]
    congr 1
    funext ω
    dsimp only [g]
    split_ifs <;> simp
  change bitMean (fun e ↦ ((u + v) e : ℝ)) (fun ω ↦ if M ≤ S ω then 1 else 0) ≤ _
  simp only [zero_mul, add_zero] at key
  rw [h₁]
  linarith

end StatMech.Excess
