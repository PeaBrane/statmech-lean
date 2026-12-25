module

public import StatMech.FK.Separation.Lower
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Removal of the root

The two bounds for the effect of the field `B` are compared by their derivatives along the ray
`z B`. For every vertex this is the estimate from the rooted inequality with that vertex as the
root. So the rooted inequality for all roots implies the unrooted one.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Separation
open Network

variable {V E : Type*} [Fintype V] {v : E → ℝ} {G : Network V E}

/-- The value of `f` at the cell of `x`. -/
def pick (x : V) (f : Finset V → ℝ) (C : Finset (Finset V)) : ℝ := ∑ K ∈ C, if x ∈ K then f K else 0

omit [Fintype V] in
theorem pick_eq {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c) (x : V)
    (f : Finset V → ℝ) : pick x f C = f (c x) := by
  rw [pick, sum_eq_single_of_mem (c x) (hc.mem x), ite_eq_left (hc.self x)]
  exact fun K hK hne ↦ ite_eq_right fun hx ↦ hne (hc.uniq K hK x hx).symm

/-- A sum over cells of `f K` times the field is a sum over vertices. -/
theorem sum_mul_eq {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c) (B : V → ℝ)
    (f : Finset V → ℝ) : ∑ K ∈ C, (∑ x ∈ K, B x) * f K = ∑ x, B x * pick x f C := by
  simp only [pick_eq hc]
  rw [hc.sum_eq fun x K ↦ B x * f K]
  exact sum_congr rfl fun K _ ↦ sum_mul _ _ _

/-- The derivative of the partition function along a ray. -/
theorem hasDerivAt_fieldSum {q : ℝ} (hq : 1 ≤ q) (T : V → ℝ) (C R : Finset E) (z : ℝ) :
    HasDerivAt (fun z ↦ cellSum v G C R (fieldProd q fun x ↦ z * T x))
      (∑ x, T x * (cellSum v G C R (fieldProd q fun x ↦ z * T x) / q +
        (q - 1) / q * cellSum v G C R (fieldMark q (fun x ↦ z * T x) x))) z := by
  have hq₀ : 0 < q := by linarith
  have hX : ∀ X, HasDerivAt (fun z ↦ fieldProd q (fun x ↦ z * T x) (G.clusters X))
      (∑ x, T x * (fieldProd q (fun x ↦ z * T x) (G.clusters X) / q +
        (q - 1) / q * fieldMark q (fun x ↦ z * T x) x (G.clusters X))) z := by
    intro X
    have hc := G.isCells X
    have h := HasDerivAt.fun_finsetProd (u := G.clusters X) (x := z)
      (f := fun K z ↦ q - 1 + Real.exp (∑ x ∈ K, z * T x))
      (f' := fun K ↦ Real.exp (∑ x ∈ K, z * T x) * ∑ x ∈ K, T x) fun K _ ↦ by
        have h₁ : HasDerivAt (fun z ↦ ∑ x ∈ K, z * T x) (∑ x ∈ K, T x) z := by
          simp only [← mul_sum]
          simpa using (hasDerivAt_id z).mul_const (∑ x ∈ K, T x)
        exact h₁.exp.const_add (q - 1)
    refine h.congr_deriv ?_
    calc _ = ∑ K ∈ G.clusters X, (∑ x ∈ K, T x) * ((∏ L ∈ (G.clusters X).erase K,
          (q - 1 + Real.exp (∑ x ∈ L, z * T x))) * Real.exp (∑ x ∈ K, z * T x)) := by
          refine sum_congr rfl fun K _ ↦ ?_
          rw [smul_eq_mul]
          ring
      _ = _ := by
          rw [sum_mul_eq hc]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [pick_eq hc, fieldProd, fieldMark, prod_mark hc, prod_eq_mark hc x]
          field_simp
          ring
  have h := HasDerivAt.fun_sum (u := R.powerset) (x := z)
    (A := fun A z ↦ bondMass v A * fieldProd q (fun x ↦ z * T x) (G.clusters (C ∪ A)))
    fun A _ ↦ (hX (C ∪ A)).const_mul (bondMass v A)
  refine h.congr_deriv ?_
  change total v C R (fun X ↦ ∑ x, T x * (fieldProd q (fun x ↦ z * T x) (G.clusters X) / q +
    (q - 1) / q * fieldMark q (fun x ↦ z * T x) x (G.clusters X))) = _
  rw [total_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [total_const_mul, total_add, total_const_mul]
  simp only [div_eq_inv_mul]
  rw [total_const_mul]

variable {d : Data V}

/-- The derivative of the lower bound, for one cluster. -/
def Data.slope (d : Data V) (z : ℝ) (K : Finset V) : ℝ :=
  if d.large K then d.t / (10 * d.q) else
    d.t * (Real.exp (z * d.t * d.bSum K) / (d.q - 1 + Real.exp (z * d.t * d.bSum K)) - 1 / d.q)

theorem hasDerivAt_lowerSum (h : d.Valid) (C R : Finset E) (z : ℝ) :
    HasDerivAt (fun z ↦ cellSum v G C R fun C ↦ d.sepWeight C * d.lowerLog (z * d.t) C)
      (∑ x, d.B x * cellSum v G C R fun C ↦ d.sepWeight C * pick x (d.slope z) C) z := by
  have hX : ∀ X, HasDerivAt (fun z ↦ d.lowerLog (z * d.t) (G.clusters X))
      (∑ x, d.B x * pick x (d.slope z) (G.clusters X)) z := by
    intro X
    rw [← sum_mul_eq (G.isCells X)]
    refine HasDerivAt.fun_sum fun K _ ↦ ?_
    have h₁ : HasDerivAt (fun z ↦ z * d.t * d.bSum K) (d.t * d.bSum K) z := by
      simpa using ((hasDerivAt_id z).mul_const d.t).mul_const (d.bSum K)
    unfold Data.slope
    split_ifs
    · refine (h₁.div_const (10 * d.q)).congr_deriv ?_
      change _ = d.bSum K * _
      ring
    · refine ((hasDerivAt_colorLog h.one_le _).comp z h₁).congr_deriv ?_
      change _ = d.bSum K * _
      ring
  have hs := HasDerivAt.fun_sum (u := R.powerset) (x := z)
    (A := fun A z ↦ bondMass v A * (d.sepWeight (G.clusters (C ∪ A)) *
      d.lowerLog (z * d.t) (G.clusters (C ∪ A))))
    fun A _ ↦ ((hX (C ∪ A)).const_mul (d.sepWeight (G.clusters (C ∪ A)))).const_mul
      (bondMass v A)
  refine hs.congr_deriv ?_
  change total v C R (fun X ↦ d.sepWeight (G.clusters X) *
    ∑ x, d.B x * pick x (d.slope z) (G.clusters X)) = _
  simp only [mul_sum]
  rw [total_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← total_const_mul]
  exact total_congr fun X _ ↦ by ring

/-- The constant `h (1 + 5 t) / 10` of the original proof. -/
def Data.gain (d : Data V) : ℝ := d.enlarge * (1 + 5 * d.t) / 10

/-- The estimate for one vertex, compared with the derivative of the lower bound. -/
theorem slope_ge (h : d.Valid) (hv : ∀ e, 0 ≤ v e) {C R : Finset E} {i : V} {z : ℝ} (hz : 0 ≤ z)
    (hi : (d.atRoot {i} (fun x ↦ z * d.enlarge * d.B x) i).Holds v G C R) :
    cellSum v G C R d.sepWeight * ((d.t / d.enlarge) ^ 2 * (d.enlarge * ((d.q - 1) / d.q)) *
        (cellSum v G C R (fieldMark d.q (fun x ↦ z * d.enlarge * d.B x) i) /
          cellSum v G C R (fieldProd d.q fun x ↦ z * d.enlarge * d.B x))) ≤
      cellSum v G C R fun C ↦ d.sepWeight C * pick i (d.slope z) C := by
  have hq := h.q_pos
  have hq₁ : 0 ≤ d.q - 1 := by linarith [h.one_le]
  have ht := h.t_pos
  have hk := ten_le_enlarge h
  have hk₀ : 0 < d.enlarge := by linarith
  have hc₁ : 1 ≤ d.gain := by
    unfold Data.gain
    nlinarith
  have hc₀ : 0 < d.gain := by linarith
  have hqc : 10 * (d.q - 1) ≤ d.q * d.gain := by
    have h₁ := le_mul_enlarge h
    have h₂ : 0 ≤ d.q * d.enlarge * d.t := by positivity
    unfold Data.gain
    nlinarith
  set T : V → ℝ := fun x ↦ z * d.enlarge * d.B x with hTdef
  have hT : ∀ x, 0 ≤ T x := fun x ↦ mul_nonneg (mul_nonneg hz hk₀.le) (h.B_nonneg x)
  have key := vertex_estimate h hv hT hi
  set m := cellSum v G C R (fieldMark d.q T i) / cellSum v G C R (fieldProd d.q T)
  set k₀ := (d.q - 1) * d.t / (d.q ^ 2 * d.gain) with hk₀def
  have hk₀' : 0 ≤ k₀ := by positivity
  have hconst : (d.t / d.enlarge) ^ 2 * (d.enlarge * ((d.q - 1) / d.q)) = k₀ * (d.q * d.a) := by
    rw [hk₀def, Data.gain, Data.a]
    field_simp
  -- The difference of the two sums over `D`, cluster by cluster.
  have hpoint : k₀ * (cellSum v G C R d.sepWeight - cellSum v G C R (d.withField {i} T).pen) ≤
      cellSum v G C R fun C ↦ d.sepWeight C * pick i (d.slope z) C := by
    rw [sub_eq_add_neg, neg_eq_neg_one_mul, cellSum, cellSum, ← total_const_mul, ← total_add,
      ← total_const_mul]
    refine total_mono hv fun X _ ↦ ?_
    have hc := G.isCells X
    change _ ≤ d.sepWeight (G.clusters X) * pick i (d.slope z) (G.clusters X)
    rw [pick_eq hc]
    unfold Data.sepWeight Data.pen
    change k₀ * (_ + -1 * (if d.sep (G.clusters X) ∧ _ then _ else _)) ≤ _
    by_cases hs : d.sep (G.clusters X)
    swap
    · simp [hs]
    have hh : ∀ K, (d.withField {i} T).hits K ↔ i ∈ K := fun K ↦
      ⟨fun ⟨x, hx, hxi⟩ ↦ (Set.mem_singleton_iff.mp hxi) ▸ hx, fun hi ↦ ⟨i, hi, rfl⟩⟩
    have hclear : (d.withField {i} T).clear (G.clusters X) ↔ ¬ d.large (G.cluster X i) := by
      constructor
      · exact fun hcl hl ↦ hcl _ (hc.mem i) hl ((hh _).mpr (hc.self i))
      · intro hl K hK hKl hKh
        exact hl ((hc.uniq K hK i ((hh K).mp hKh)).symm ▸ hKl)
    simp only [hs, hclear, true_and, ite_true]
    have hpow : 0 < d.q ^ #(G.clusters X) := pow_pos hq _
    have hb := h.bSum_nonneg (G.cluster X i)
    unfold Data.slope
    by_cases hl : d.large (G.cluster X i)
    · simp only [hl, not_true, ite_true, ite_false, mul_zero, add_zero]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hpow.le
      rw [hk₀def, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hqc (mul_nonneg ht.le hq.le)
      nlinarith
    · simp only [hl, not_false_iff, ite_true, ite_false]
      set u := z * d.t * d.bSum (G.cluster X i) with hu
      have hu₀ : 0 ≤ u := by positivity
      have hprod : ∏ K ∈ G.clusters X, (d.withField {i} T).penFactor K =
          d.q ^ #(G.clusters X) * Real.exp (-(d.gain * u)) := by
        have e : ∀ K, (d.withField {i} T).penFactor K =
            d.q * if i ∈ K then Real.exp (-(d.a * ∑ x ∈ K, T x)) else 1 := by
          intro K
          simp only [Data.penFactor, hh]
          split_ifs
          · rfl
          · rw [Real.exp_zero]
            rfl
        have hexp : d.a * ∑ x ∈ G.cluster X i, T x = d.gain * u := by
          rw [hu, hTdef, ← mul_sum, Data.gain, Data.a]
          change _ = _ * (z * d.t * ∑ x ∈ G.cluster X i, d.B x)
          ring
        rw [prod_congr rfl fun K _ ↦ e K, prod_mul_distrib, prod_const, prod_mark hc,
          prod_const_one, mul_one, hexp]
      rw [hprod]
      have hbern : 1 - Real.exp (-(d.gain * u)) ≤ d.gain * (1 - Real.exp (-u)) := by
        have h₁ := one_add_mul_self_le_rpow_one_add (s := Real.exp (-u) - 1)
          (by linarith [Real.exp_pos (-u)]) hc₁
        rw [add_sub_cancel, ← Real.exp_mul] at h₁
        have e : -u * d.gain = -(d.gain * u) := by ring
        rw [e] at h₁
        linarith
      have hder := le_colorLog_deriv h.one_le hu₀
      calc _ = d.q ^ #(G.clusters X) * (k₀ * (1 - Real.exp (-(d.gain * u)))) := by ring
        _ ≤ d.q ^ #(G.clusters X) * (k₀ * (d.gain * (1 - Real.exp (-u)))) := by gcongr
        _ = d.q ^ #(G.clusters X) * (d.t * ((d.q - 1) / d.q ^ 2 * (1 - Real.exp (-u)))) := by
          rw [hk₀def]
          field_simp
        _ ≤ _ := by gcongr
  refine le_trans ?_ hpoint
  rw [hconst]
  have := mul_le_mul_of_nonneg_left key hk₀'
  linarith

/-- The generating function at the larger field is bounded by the sum over `D`. -/
theorem colorSum_le (h : d.Valid) (hv : ∀ e, 0 ≤ v e) {C R : Finset E}
    (hD : 0 < cellSum v G C R d.sepWeight)
    (hi : ∀ i, 0 < d.B i → ∀ r, 0 ≤ r →
      (d.atRoot {i} (fun x ↦ r * d.B x) i).Holds v G C R) :
    cellSum v G C R d.sepWeight * ((d.t / d.enlarge) ^ 2 *
        (Real.log (cellSum v G C R (d.colorProd d.enlarge)) -
          Real.log (cellSum v G C R fun C ↦ d.q ^ #C))) ≤
      cellSum v G C R fun C ↦ d.sepWeight C * d.lowerLog d.t C := by
  have hq := h.q_pos
  have hk₀ : 0 < d.enlarge := by linarith [ten_le_enlarge h]
  set k := d.enlarge with hk
  set D := cellSum v G C R d.sepWeight with hDdef
  set S := ∑ x, d.B x with hS
  let Z : ℝ → ℝ := fun z ↦ cellSum v G C R (fieldProd d.q fun x ↦ z * (k * d.B x))
  have hZpos : ∀ z, 0 < Z z := fun z ↦ fieldSum_pos h hv _
  -- The generating function in terms of the partition function in the field.
  have hcolor : cellSum v G C R (d.colorProd k) = Z 1 * Real.exp (-(k * S / d.q)) := by
    have e : ∀ X, d.colorProd k (G.clusters X) =
        Real.exp (-(k * S / d.q)) * fieldProd d.q (fun x ↦ 1 * (k * d.B x)) (G.clusters X) := by
      intro X
      rw [Data.colorProd, prod_congr rfl fun K _ ↦ exp_colorLog h.one_le _, prod_mul_distrib,
        ← Real.exp_sum, sum_neg_distrib, ← sum_div, ← mul_sum, sum_bSum (G.isCells X), mul_comm]
      congr 1
      refine prod_congr rfl fun K _ ↦ ?_
      simp only [one_mul, ← mul_sum]
      rfl
    rw [cellSum, total_congr fun X _ ↦ e X, total_const_mul, mul_comm]
  have hZ₀ : Z 0 = cellSum v G C R fun C ↦ d.q ^ #C := by
    refine total_congr fun X _ ↦ ?_
    simp [fieldProd]
  rw [hcolor, Real.log_mul (hZpos 1).ne' (Real.exp_pos _).ne', Real.log_exp, ← hZ₀]
  -- Compare the derivatives along the ray.
  let F : ℝ → ℝ := fun z ↦
    (cellSum v G C R fun C ↦ d.sepWeight C * d.lowerLog (z * d.t) C) -
      D * ((d.t / k) ^ 2 * (Real.log (Z z) - z * (k * S / d.q) - Real.log (Z 0)))
  have hF : ∀ z, 0 ≤ z → HasDerivAt F
      (∑ x, d.B x * cellSum v G C R (fun C ↦ d.sepWeight C * pick x (d.slope z) C) -
        D * ((d.t / k) ^ 2 * ((∑ x, k * d.B x * (Z z / d.q + (d.q - 1) / d.q *
          cellSum v G C R (fieldMark d.q (fun x ↦ z * (k * d.B x)) x))) / Z z -
            k * S / d.q))) z := by
    intro z _
    have h₁ := (hasDerivAt_fieldSum (v := v) (G := G) h.one_le (fun x ↦ k * d.B x) C R z).log
      (hZpos z).ne'
    have h₂ : HasDerivAt (fun z : ℝ ↦ z * (k * S / d.q)) (k * S / d.q) z := by
      simpa using (hasDerivAt_id z).mul_const (k * S / d.q)
    exact (hasDerivAt_lowerSum h C R z).sub
      ((((h₁.sub h₂).sub_const (Real.log (Z 0))).const_mul ((d.t / k) ^ 2)).const_mul D)
  have hF₀ : F 0 = 0 := by
    have : ∀ C, d.lowerLog 0 C = 0 := fun C ↦ by
      refine sum_eq_zero fun K _ ↦ ?_
      simp [h.one_le]
    simp only [F, zero_mul, this, sub_zero, sub_self, mul_zero]
    simp [cellSum, total]
  have hF' := nonneg_of_hasDerivAt hF₀ hF (fun z hz ↦ ?_) zero_le_one
  · simp only [F, one_mul] at hF'
    linarith
  · have hsum : (∑ x, k * d.B x * (Z z / d.q + (d.q - 1) / d.q *
          cellSum v G C R (fieldMark d.q (fun x ↦ z * (k * d.B x)) x))) / Z z - k * S / d.q =
        ∑ x, d.B x * (k * ((d.q - 1) / d.q) *
          (cellSum v G C R (fieldMark d.q (fun x ↦ z * (k * d.B x)) x) / Z z)) := by
      have hne := (hZpos z).ne'
      rw [hS, mul_sum, sum_div, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      field_simp
      ring
    rw [hsum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_nonneg fun x _ ↦ ?_
    rcases (h.B_nonneg x).eq_or_lt with hB | hB
    · simp [← hB]
    have hs := slope_ge h hv hz (hi x hB (z * k) (mul_nonneg hz hk₀.le))
    have e : (fun x ↦ z * k * d.B x) = fun x ↦ z * (k * d.B x) := by
      funext x
      ring
    rw [← hk, e] at hs
    have := mul_le_mul_of_nonneg_left hs hB.le
    change 0 ≤ _ - D * ((d.t / k) ^ 2 * _)
    have e' : D * ((d.t / k) ^ 2 * (d.B x * (k * ((d.q - 1) / d.q) *
        (cellSum v G C R (fieldMark d.q (fun x ↦ z * (k * d.B x)) x) / Z z)))) =
        d.B x * (D * ((d.t / k) ^ 2 * (k * ((d.q - 1) / d.q)) *
          (cellSum v G C R (fieldMark d.q (fun x ↦ z * (k * d.B x)) x) / Z z))) := by
      ring
    rw [e', sub_nonneg]
    exact this

/-- The rooted inequality at `B = 0` for all roots implies the unrooted inequality. -/
theorem holds_of_roots (h : d.Valid) (hroot : d.root = none) (hv : ∀ e, 0 ≤ v e) {C R : Finset E}
    (hr : ∀ s ∈ d.S, (d.atRoot d.S d.H s).Holds v G C R)
    (hi : ∀ i, 0 < d.B i → ∀ r, 0 ≤ r →
      (d.atRoot {i} (fun x ↦ r * d.B x) i).Holds v G C R) : d.Holds v G C R := by
  have hq := h.q_pos
  have ht := h.t_pos
  have n₁ : 0 ≤ cellSum v G C R d.pen := total_nonneg hv fun X _ ↦ h.pen_nonneg _
  have n₂ : 0 ≤ cellSum v G C R d.miss := total_nonneg hv fun X _ ↦ h.miss_nonneg _
  have n₃ : 0 ≤ cellSum v G C R d.plusT := total_nonneg hv fun X _ ↦ h.plusT_nonneg _
  have n₄ : 0 ≤ cellSum v G C R d.minusT := total_nonneg hv fun X _ ↦ h.minusT_nonneg _
  have p₁ : 0 < cellSum v G C R d.plus := total_pos hv fun X _ ↦ h.plus_pos _
  have p₂ : 0 < cellSum v G C R d.minus := total_pos hv fun X _ ↦ h.minus_pos _
  have p₃ : 0 < cellSum v G C R (fieldProd d.q d.H) := fieldSum_pos h hv _
  have h₀ : cellSum v G C R d.pen * cellSum v G C R (fieldProd d.q d.H) ^ (d.t ^ 2) ≤
      cellSum v G C R d.sepWeight * cellSum v G C R d.miss ^ (d.t ^ 2) :=
    pen_mul_le (S := d.S) h hv h.H_nonneg hr
  have hpow : 0 < cellSum v G C R (fieldProd d.q d.H) ^ (d.t ^ 2) := Real.rpow_pos_of_pos p₃ _
  unfold Data.Holds
  -- If the first sum vanishes, there is nothing to prove.
  rcases n₁.eq_or_lt with h₁ | h₁
  · rw [← h₁, zero_mul]
    positivity
  have hprod : 0 < cellSum v G C R d.sepWeight * cellSum v G C R d.miss ^ (d.t ^ 2) :=
    lt_of_lt_of_le (mul_pos h₁ hpow) h₀
  have hD : 0 < cellSum v G C R d.sepWeight :=
    (sepSum_nonneg h hv).lt_of_ne' (left_ne_zero_of_mul hprod.ne')
  have hM : 0 < cellSum v G C R d.miss := by
    refine n₂.lt_of_ne' fun hz ↦ right_ne_zero_of_mul hprod.ne' ?_
    rw [hz, Real.zero_rpow (by positivity)]
  obtain ⟨hlow, p₄, p₅⟩ := lower_bound h hroot hv hD
  have hup := upper_bound (v := v) (G := G) h hroot hv (C := C) (R := R)
  have hmid := le_of_mul_le_mul_left ((colorSum_le h hv hD hi).trans hlow) hD
  have hlog := Real.log_le_log (mul_pos h₁ hpow) h₀
  rw [Real.log_mul h₁.ne' hpow.ne', Real.log_rpow p₃, Real.log_mul hD.ne' (by positivity),
    Real.log_rpow hM] at hlog
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul h₁.ne' (by positivity),
    Real.log_rpow p₁, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow p₄, Real.log_rpow p₅, Real.log_rpow p₂, Real.log_rpow hM]
  have hab : d.a * ((∑ x, d.B x) / d.q) + d.b * ((∑ x, d.B x) / d.q) =
      1 / 5 * (d.t * (∑ x, d.B x) / d.q) := by
    rw [Data.a, Data.b]
    ring
  have ha := d.a_eq
  rw [ha] at hup hab ⊢
  linarith

end StatMech.Separation
