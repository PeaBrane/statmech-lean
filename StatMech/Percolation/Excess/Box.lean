module

public import StatMech.Percolation.Excess.Density
public import StatMech.Percolation.Excess.Response

/-!
# Cluster sizes in growing boxes and the response of the density

For an increasing bounded function `φ` of the cluster size, the mean of `φ` at the center of a box
grows with the box. Its limit is `clusterMean K φ`. Cluster means at any point of an interval lie
between those of a small box around the point and the limit. This turns the finite response
inequality into one for the excess per vertex.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
namespace StatMech.Excess

variable {K H D : ℕ → ℝ≥0} {φ ψ : ℕ → ℝ}

/-- The mean of `φ` of the size of the cluster of `x` in an interval with `N` points. -/
def siteMean (K : ℕ → ℝ≥0) (φ : ℕ → ℝ) (N : ℕ) (x : Fin N) : ℝ :=
  bitMean (fun e ↦ rate K N e) fun ω ↦ φ (size (interval N) (openBonds ω) x)

/-- The midpoint of an interval with `2 R + 1` points. -/
def center (R : ℕ) : Fin (2 * R + 1) := ⟨R, by omega⟩

/-- The mean of `φ` of the size of the cluster of the midpoint of a box of radius `R`. -/
def boxMean (K : ℕ → ℝ≥0) (φ : ℕ → ℝ) (R : ℕ) : ℝ := siteMean K φ (2 * R + 1) (center R)

/-- The limit of `boxMean K φ R` as `R → ∞`, for increasing bounded `φ`. -/
def clusterMean (K : ℕ → ℝ≥0) (φ : ℕ → ℝ) : ℝ := ⨆ R, boxMean K φ R

theorem siteMean_le {N : ℕ} (h : ∀ n, φ n ≤ ψ n) (x : Fin N) :
    siteMean K φ N x ≤ siteMean K ψ N x :=
  bitMean_le (fun _ ↦ NNReal.coe_nonneg _) fun _ ↦ h _

theorem siteMean_const (c : ℝ) {N : ℕ} (x : Fin N) : siteMean K (fun _ ↦ c) N x = c :=
  bitMean_const _ c

theorem siteMean_mono_rates (hφ : Monotone φ) (hHK : H ≤ K) {N : ℕ} (x : Fin N) :
    siteMean H φ N x ≤ siteMean K φ N x :=
  bitMean_mono_rates (fun _ ↦ NNReal.coe_nonneg _) (fun _ ↦ NNReal.coe_le_coe.mpr (hHK _))
    (hφ.comp (size_openBonds_mono _ x))

/-- A larger interval has larger clusters. -/
theorem siteMean_shift (hφ : Monotone φ) {n N a : ℕ} (h : a + n ≤ N) (x : Fin n) :
    siteMean K φ n x ≤ siteMean K φ N (shift a h x) := by
  rw [siteMean, ← bitMean_pull K a h fun ω ↦ φ (size (interval n) (openBonds ω) x)]
  exact bitMean_le (fun _ ↦ NNReal.coe_nonneg _) fun ω ↦ hφ (size_pull a h ω x)

theorem boxMean_le_siteMean (hφ : Monotone φ) {R N : ℕ} {x : Fin N} (h₁ : R ≤ x)
    (h₂ : (x : ℕ) + R < N) : boxMean K φ R ≤ siteMean K φ N x := by
  have h : (x : ℕ) - R + (2 * R + 1) ≤ N := by omega
  have hx : shift ((x : ℕ) - R) h (center R) = x := Fin.ext (Nat.add_sub_cancel' h₁)
  exact (siteMean_shift hφ h (center R)).trans_eq (by rw [hx])

theorem siteMean_le_boxMean (hφ : Monotone φ) {N : ℕ} (x : Fin N) :
    siteMean K φ N x ≤ boxMean K φ N := by
  have h : N - (x : ℕ) + N ≤ 2 * N + 1 := by omega
  have hx : shift (N - (x : ℕ)) h x = center N := Fin.ext (Nat.add_sub_cancel' x.2.le)
  exact (siteMean_shift hφ h x).trans_eq (by rw [hx]; rfl)

theorem boxMean_mono (hφ : Monotone φ) : Monotone (boxMean K φ) := fun R R' h ↦
  boxMean_le_siteMean hφ h (by simp only [center]; omega)

theorem boxMean_le_one (h₁ : ∀ n, φ n ≤ 1) (R : ℕ) : boxMean K φ R ≤ 1 :=
  (siteMean_le h₁ _).trans_eq (siteMean_const 1 _)

theorem bddAbove_boxMean (h₁ : ∀ n, φ n ≤ 1) : BddAbove (Set.range (boxMean K φ)) :=
  ⟨1, Set.forall_mem_range.mpr (boxMean_le_one h₁)⟩

theorem tendsto_boxMean (hφ : Monotone φ) (h₁ : ∀ n, φ n ≤ 1) :
    Tendsto (boxMean K φ) atTop (𝓝 (clusterMean K φ)) :=
  tendsto_atTop_ciSup (boxMean_mono hφ) (bddAbove_boxMean h₁)

theorem siteMean_le_clusterMean (hφ : Monotone φ) (h₁ : ∀ n, φ n ≤ 1) {N : ℕ} (x : Fin N) :
    siteMean K φ N x ≤ clusterMean K φ :=
  (siteMean_le_boxMean hφ x).trans (le_ciSup (bddAbove_boxMean h₁) N)

theorem clusterMean_mono_rates (hφ : Monotone φ) (h₁ : ∀ n, φ n ≤ 1) (hHK : H ≤ K) :
    clusterMean H φ ≤ clusterMean K φ :=
  ciSup_mono (bddAbove_boxMean h₁) fun _ ↦ siteMean_mono_rates hφ hHK _

/-! ### Averages over the pairs of a long interval -/

/-- The sum over the pairs of an interval of a summable function of the distance grows linearly,
with the sum over all distances as its rate. -/
theorem tendsto_sum_separation_div {f : ℕ → ℝ} (hf : Summable fun d ↦ f (d + 1)) :
    Tendsto (fun n : ℕ ↦ (∑ e : IntervalEdge n, f (separation e)) / n) atTop
      (𝓝 (∑' d, f (d + 1))) := by
  refine hf.hasSum.tendsto_sum_nat.cesaro.congr fun n ↦ ?_
  rw [sum_separation, inv_mul_eq_div]

theorem tendsto_ratio (c : ℕ) : Tendsto (fun n : ℕ ↦ ((n + c : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).const_add 1
  rw [add_zero] at h
  refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change _ = ((n + c : ℕ) : ℝ) / n
  rw [Nat.cast_add, add_div, div_self this]

/-- The excess per vertex can be computed on intervals with a margin. -/
theorem tendsto_intervalExcess_margin (hK : Summable K) (c : ℕ) :
    Tendsto (fun n : ℕ ↦ intervalExcess K (n + c) / n) atTop (𝓝 (density K)) := by
  have h := ((tendsto_intervalExcess_div hK).comp (tendsto_add_atTop_nat c)).mul (tendsto_ratio c)
  rw [mul_one] at h
  refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have : ((n + c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact div_mul_div_cancel₀ this

/-! ### Response of the density -/

/-- The finite response inequality on an interval, in terms of site means. -/
theorem response_interval {h : ℝ} (hh : 0 < h) (H D : ℕ → ℝ≥0) (N : ℕ) :
    ∑ e : IntervalEdge N, (D (separation e) : ℝ) *
        (siteMean H (hit h) N e.1.1 * siteMean H (hit h) N e.1.2) -
      h * (∑ x, siteMean (H + D) (profile h) N x - ∑ x, siteMean H (profile h) N x) ≤
    intervalExcess (H + D) N - intervalExcess H N := by
  rw [← sum_sub_distrib]
  exact response_le (interval N) hh (rate H N) (rate D N)

theorem siteMean_nonneg (h₀ : ∀ n, 0 ≤ φ n) {N : ℕ} (x : Fin N) : 0 ≤ siteMean K φ N x :=
  bitMean_nonneg (fun _ ↦ NNReal.coe_nonneg _) fun _ ↦ h₀ _

/-- The finite response inequality on an interval with margin `R` on both sides. -/
private theorem response_margin {h : ℝ} (hh : 0 < h) (H D : ℕ → ℝ≥0) (R n : ℕ) :
    (∑ e : IntervalEdge n, (D (separation e) : ℝ)) * boxMean H (hit h) R ^ 2 -
      h * ((n + 2 * R : ℕ) * clusterMean (H + D) (profile h) - n * boxMean H (profile h) R) ≤
    intervalExcess (H + D) (n + 2 * R) - intervalExcess H (n + 2 * R) := by
  have hR : R + n ≤ n + 2 * R := by omega
  generalize hN : n + 2 * R = N at hR ⊢
  have inside {φ : ℕ → ℝ} (hφ : Monotone φ) (x : Fin n) :
      boxMean H φ R ≤ siteMean H φ N (shift R hR x) :=
    boxMean_le_siteMean hφ (Nat.le_add_left _ _) (by simp only [shift]; omega)
  have h₁ : (∑ e : IntervalEdge n, (D (separation e) : ℝ)) * boxMean H (hit h) R ^ 2 ≤
      ∑ e : IntervalEdge N, (D (separation e) : ℝ) *
        (siteMean H (hit h) N e.1.1 * siteMean H (hit h) N e.1.2) := by
    have hs {N : ℕ} (x : Fin N) : 0 ≤ siteMean H (hit h) N x :=
      siteMean_nonneg (fun n ↦ (hit_mem_Icc hh.le n).1) x
    refine le_trans ?_ (sum_shiftEdge_le R hR (F := fun e ↦ (D (separation e) : ℝ) *
      (siteMean H (hit h) N e.1.1 * siteMean H (hit h) N e.1.2)) fun e ↦
        mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (hs _) (hs _)))
    rw [sum_mul]
    refine sum_le_sum fun e _ ↦ ?_
    rw [separation_shiftEdge, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (inside (hit_mono hh.le) e.1.1)
      (inside (hit_mono hh.le) e.1.2) (hs _) (hs _)) (NNReal.coe_nonneg _)
  have h₂ : ∑ x, siteMean (H + D) (profile h) N x ≤ N * clusterMean (H + D) (profile h) := by
    refine (sum_le_card_nsmul univ _ (clusterMean (H + D) (profile h)) fun x _ ↦
      siteMean_le_clusterMean (profile_mono hh) (profile_le_one hh.le) x).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₃ : n * boxMean H (profile h) R ≤ ∑ x, siteMean H (profile h) N x := by
    refine le_trans ?_ (sum_shift_le R hR fun x ↦ siteMean_nonneg (profile_nonneg hh.le) x)
    refine Eq.trans_le ?_ (card_nsmul_le_sum univ _ (boxMean H (profile h) R) fun x _ ↦
      inside (profile_mono hh) x)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₄ := mul_le_mul_of_nonneg_left (sub_le_sub h₂ h₃) hh.le
  exact (sub_le_sub h₁ h₄).trans (response_interval hh H D N)

/-- The response of the excess per vertex to added rates `D`, for every `h > 0`. Here
`clusterMean` is the limit over growing boxes of the mean of a function of the size of the central
cluster. -/
theorem density_response {h : ℝ} (hh : 0 < h) (hH : Summable H) (hD : Summable D) :
    (∑' d, (D (d + 1) : ℝ)) * clusterMean H (hit h) ^ 2 -
      h * (clusterMean (H + D) (profile h) - clusterMean H (profile h)) ≤
    density (H + D) - density H := by
  have hR (R : ℕ) : (∑' d, (D (d + 1) : ℝ)) * boxMean H (hit h) R ^ 2 -
      h * (clusterMean (H + D) (profile h) - boxMean H (profile h) R) ≤
      density (H + D) - density H := by
    have h₁ := ((tendsto_sum_separation_div (f := fun d ↦ (D d : ℝ))
      (summable_shift hD)).mul_const (boxMean H (hit h) R ^ 2)).sub
        ((((tendsto_ratio (2 * R)).mul_const (clusterMean (H + D) (profile h))).sub_const
          (boxMean H (profile h) R)).const_mul h)
    rw [one_mul] at h₁
    refine le_of_tendsto_of_tendsto h₁ ((tendsto_intervalExcess_margin (hH.add hD) (2 * R)).sub
      (tendsto_intervalExcess_margin hH (2 * R))) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have := div_le_div_of_nonneg_right (response_margin hh H D R n) hn'.le
    rw [_root_.sub_div, _root_.sub_div] at this
    refine le_trans (le_of_eq ?_) this
    field_simp
  exact le_of_tendsto' (((((tendsto_boxMean (hit_mono hh.le) fun n ↦
    (hit_mem_Icc hh.le n).2).pow 2).const_mul _)).sub
      (((tendsto_boxMean (profile_mono hh) (profile_le_one hh.le)).const_sub _).const_mul h)) hR

end StatMech.Excess
