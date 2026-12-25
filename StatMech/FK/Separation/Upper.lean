module

public import StatMech.FK.Separation.Field

/-!
# The effect of the field `B` on the first two sums

Without a root, the ratio of the sums `plus` and `minus` is bounded by the generating function of
the centered colors at a larger field. Hölder's inequality is used once for every cluster and once
for the sum over the edges.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Separation
open Network

/-- The factor by which the field is enlarged. -/
def Data.enlarge {V : Type*} (d : Data V) : ℝ := (2 - d.q) / (10 * d.t) + d.q / 2

section Constants
variable {V : Type*} {d : Data V} (h : d.Valid)
include h

theorem ten_le_enlarge : 10 ≤ d.enlarge := by
  have h₁ : 10 ≤ (2 - d.q) / (10 * d.t) := by
    rw [le_div_iff₀ (by linarith [h.t_pos])]
    linarith [h.t_le]
  unfold Data.enlarge
  linarith [h.one_le]

theorem enlarge_eq : (1 - 5 * d.t) * (d.q - 1) + 10 * d.t * d.enlarge = 1 + 5 * d.t := by
  have := h.t_pos.ne'
  unfold Data.enlarge
  field_simp
  ring

/-- The constant that remains for one vertex. -/
theorem le_mul_enlarge : 100 * (d.q - 1) ≤ d.q * d.enlarge := by
  have ht := h.t_pos
  have h₁ : 100 * (d.q - 1) ≤ d.q * ((2 - d.q) / (10 * d.t)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [h.t_le']
  unfold Data.enlarge
  have := h.q_pos
  nlinarith

end Constants

/-- Hölder's inequality for one cluster, with its two colors. -/
theorem cluster_hoelder {q t k H B : ℝ} (hq : 1 ≤ q) (ht : 0 < t) (ht₁ : 100 * t ≤ 2 - q)
    (hk : 10 ≤ k) (hkt : (1 - 5 * t) * (q - 1) + 10 * t * k = 1 + 5 * t) (hH : 0 ≤ H)
    (hB : 0 ≤ B) :
    (q - 1 + Real.exp (H + B)) * Real.exp (-(B / q)) ≤
      ((Real.exp H + (q - 2) + Real.exp (-B)) * Real.exp (B / q)) ^
          ((1 - 5 * t) / (1 + 5 * t)) *
        (Real.exp H - 1 + q * Real.exp (colorLog q (k * B))) ^
          (10 * t / k ^ 2 / (1 + 5 * t)) *
        (q - 1 + Real.exp H) ^ (10 * t * (1 - 1 / k ^ 2) / (1 + 5 * t)) := by
  have hq₀ : 0 < q := by linarith
  have hk₀ : 0 < k := by linarith
  have ht₂ : 100 * t ≤ 1 := by linarith
  have hN : 0 < 1 + 5 * t := by linarith
  have hk₁ : 0 < 1 - 1 / k ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  set p := (1 - 5 * t) / (1 + 5 * t) with hp
  set r := 10 * t / k ^ 2 / (1 + 5 * t) with hr
  set s := 10 * t * (1 - 1 / k ^ 2) / (1 + 5 * t) with hs
  have hp₀ : 0 < p := div_pos (by linarith) hN
  have hr₀ : 0 < r := by positivity
  have hs₀ : 0 < s := by positivity
  have hprs : p + r + s = 1 := by
    rw [hp, hr, hs]
    field_simp
    ring
  set g := Real.exp H - 1 with hg
  have hg₀ : 0 ≤ g := by have := Real.one_le_exp hH; linarith
  have hH' : Real.exp H = g + 1 := by rw [hg]; ring
  have e₁ : (q - 1 + Real.exp (H + B)) * Real.exp (-(B / q)) =
      g * Real.exp (B - B / q) + q * Real.exp (colorLog q B) := by
    rw [exp_colorLog hq, Real.exp_add, hH', sub_eq_add_neg B, Real.exp_add]
    ring
  have e₂ : (Real.exp H + (q - 2) + Real.exp (-B)) * Real.exp (B / q) =
      g * Real.exp (B / q) + q * Real.exp (colorLog q (-B)) := by
    rw [exp_colorLog hq, hH', neg_div, neg_neg]
    ring
  have e₃ : q - 1 + Real.exp H = g + q := by rw [hH']; ring
  rw [e₁, e₂, e₃]
  have hH := sum_prod_rpow_le (univ : Finset (Fin 2)) (univ : Finset (Fin 3)) (p := ![p, r, s])
    (f := ![![g * Real.exp (B / q), q * Real.exp (colorLog q (-B))],
      ![g, q * Real.exp (colorLog q (k * B))], ![g, q]])
    (fun j _ ↦ by fin_cases j <;> assumption)
    (by simpa only [Fin.sum_univ_three, Matrix.cons_val] using hprs)
    (fun j _ i _ ↦ by
      fin_cases j <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] <;> positivity)
  simp only [Fin.sum_univ_two, Fin.prod_univ_three, Matrix.cons_val] at hH
  refine le_trans (add_le_add ?_ ?_) hH
  · -- The cluster is joined to the ghost.
    have hgp : g ^ p * g ^ r * g ^ s = g := by
      rw [← Real.rpow_add_of_nonneg hg₀ hp₀.le hr₀.le,
        ← Real.rpow_add_of_nonneg hg₀ (by linarith) hs₀.le, hprs, Real.rpow_one]
    rw [Real.mul_rpow hg₀ (Real.exp_nonneg _), ← Real.exp_mul]
    calc g * Real.exp (B - B / q) ≤ g * Real.exp (B / q * p) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hg₀
          have hqp : q - 1 ≤ p := by
            rw [hp, le_div_iff₀ hN]
            nlinarith
          have : B - B / q = B / q * (q - 1) := by field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_left hqp (by positivity)
      _ = (g ^ p * g ^ r * g ^ s) * Real.exp (B / q * p) := by rw [hgp]
      _ = _ := by ring
  · -- The cluster has a free color.
    have hqp : q ^ p * q ^ r * q ^ s = q := by
      rw [← Real.rpow_add hq₀, ← Real.rpow_add hq₀, hprs, Real.rpow_one]
    rw [Real.mul_rpow hq₀.le (Real.exp_nonneg _), Real.mul_rpow hq₀.le (Real.exp_nonneg _),
      ← Real.exp_mul, ← Real.exp_mul]
    have hI : colorLog q B ≤ colorLog q (-B) * p + colorLog q (k * B) * r := by
      have := colorLog_compare hq ht ht₂ (by linarith) hkt hB
      have e : colorLog q (-B) * p + colorLog q (k * B) * r =
          ((1 - 5 * t) * colorLog q (-B) + 10 * t / k ^ 2 * colorLog q (k * B)) /
            (1 + 5 * t) := by
        rw [hp, hr]
        ring
      rw [e, le_div_iff₀ hN]
      linarith
    calc q * Real.exp (colorLog q B) ≤
          q * Real.exp (colorLog q (-B) * p + colorLog q (k * B) * r) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI) hq₀.le
      _ = (q ^ p * q ^ r * q ^ s) *
          (Real.exp (colorLog q (-B) * p) * Real.exp (colorLog q (k * B) * r)) := by
          rw [hqp, Real.exp_add]
      _ = _ := by ring

variable {V E : Type*} {v : E → ℝ}

/-- Hölder's inequality for the sum over the edges. -/
theorem total_hoelder (hv : ∀ e, 0 ≤ v e) {C R : Finset E} {p : Fin 3 → ℝ} (hp : ∀ j, 0 < p j)
    (hp₁ : ∑ j, p j = 1) {F : Finset E → ℝ} {f : Fin 3 → Finset E → ℝ} (hf : ∀ j X, 0 ≤ f j X)
    (hF : ∀ X, F X ≤ ∏ j, f j X ^ p j) :
    total v C R F ≤ ∏ j, total v C R (f j) ^ p j := by
  refine le_trans (sum_le_sum fun A _ ↦ ?_) (sum_prod_rpow_le R.powerset univ
    (fun j _ ↦ hp j) hp₁ (f := fun j A ↦ bondMass v A * f j (C ∪ A))
    fun j _ A _ ↦ mul_nonneg (bondMass_nonneg hv A) (hf j _))
  have hw := bondMass_nonneg hv A
  calc bondMass v A * F (C ∪ A) ≤ bondMass v A * ∏ j, f j (C ∪ A) ^ p j :=
        mul_le_mul_of_nonneg_left (hF _) hw
    _ = ∏ j, (bondMass v A * f j (C ∪ A)) ^ p j := by
        rw [prod_congr rfl fun j _ ↦ Real.mul_rpow hw (hf j _), prod_mul_distrib,
          ← Real.rpow_sum_of_nonneg hw fun j _ ↦ (hp j).le, hp₁, Real.rpow_one]

variable [Fintype V] {G : Network V E} {d : Data V}

/-- The generating function of the centered colors of all clusters, for a multiple of `B`. -/
def Data.colorProd (d : Data V) (r : ℝ) (C : Finset (Finset V)) : ℝ :=
  ∏ K ∈ C, d.q * Real.exp (colorLog d.q (r * d.bSum K))

theorem sum_bSum {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c) :
    ∑ K ∈ C, d.bSum K = ∑ x, d.B x :=
  (hc.sum_eq fun x _ ↦ d.B x).symm

omit [Fintype V] in
theorem colorProd_pos (h : d.Valid) (r : ℝ) (C : Finset (Finset V)) : 0 < d.colorProd r C :=
  prod_pos fun _ _ ↦ mul_pos h.q_pos (Real.exp_pos _)

omit [Fintype V] in
/-- The generating function of a union is at least the product. -/
theorem exp_colorLog_union (h : d.Valid) {r : ℝ} (hr : 0 ≤ r) {K L : Finset V}
    (hKL : Disjoint K L) :
    Real.exp (colorLog d.q (r * d.bSum K)) * Real.exp (colorLog d.q (r * d.bSum L)) ≤
      Real.exp (colorLog d.q (r * d.bSum (K ∪ L))) := by
  have hq := h.q_pos
  have hsum : d.bSum (K ∪ L) = d.bSum K + d.bSum L := sum_union hKL
  have hx := Real.one_le_exp (mul_nonneg hr (h.bSum_nonneg K))
  have hy := Real.one_le_exp (mul_nonneg hr (h.bSum_nonneg L))
  refine le_of_mul_le_mul_left ?_ (mul_pos hq hq)
  calc _ = (d.q * Real.exp (colorLog d.q (r * d.bSum K))) *
        (d.q * Real.exp (colorLog d.q (r * d.bSum L))) := by ring
    _ ≤ d.q * (d.q * Real.exp (colorLog d.q (r * d.bSum (K ∪ L)))) := by
      rw [exp_colorLog h.one_le, exp_colorLog h.one_le, exp_colorLog h.one_le, hsum, mul_add,
        add_div, neg_add, Real.exp_add, Real.exp_add]
      set X := Real.exp (r * d.bSum K)
      set Y := Real.exp (r * d.bSum L)
      have hP := mul_pos (Real.exp_pos (-(r * d.bSum K / d.q)))
        (Real.exp_pos (-(r * d.bSum L / d.q)))
      have key : (d.q - 1 + X) * (d.q - 1 + Y) ≤ d.q * (d.q - 1 + X * Y) := by
        have : 0 ≤ (d.q - 1) * ((X - 1) * (Y - 1)) :=
          mul_nonneg (by linarith [h.one_le]) (mul_nonneg (by linarith) (by linarith))
        nlinarith
      calc _ = (d.q - 1 + X) * (d.q - 1 + Y) * (Real.exp (-(r * d.bSum K / d.q)) *
            Real.exp (-(r * d.bSum L / d.q))) := by ring
        _ ≤ d.q * (d.q - 1 + X * Y) * (Real.exp (-(r * d.bSum K / d.q)) *
            Real.exp (-(r * d.bSum L / d.q))) := mul_le_mul_of_nonneg_right key hP.le
        _ = _ := by ring
    _ = _ := by ring

/-- The upper bound for the effect of `B` on the sums `plus` and `minus`. -/
theorem upper_bound (h : d.Valid) (hroot : d.root = none) (hv : ∀ e, 0 ≤ v e)
    {C R : Finset E} :
    d.a * (Real.log (cellSum v G C R d.plus) - Real.log (cellSum v G C R (fieldProd d.q d.H)) -
        (∑ x, d.B x) / d.q) -
      d.b * (Real.log (cellSum v G C R d.minus) -
        Real.log (cellSum v G C R (fieldProd d.q d.H)) + (∑ x, d.B x) / d.q) ≤
      (d.t / d.enlarge) ^ 2 * (Real.log (cellSum v G C R (d.colorProd d.enlarge)) -
        Real.log (cellSum v G C R fun C ↦ d.q ^ #C)) := by
  have hq := h.q_pos
  have ht := h.t_pos
  have ht₁ := h.t_le_one
  have hk := ten_le_enlarge h
  have hkt := enlarge_eq h
  set k := d.enlarge
  set S := ∑ x, d.B x
  have hk₀ : 0 < k := by linarith
  have hN : 0 < 1 + 5 * d.t := by linarith
  have hk₁ : 0 < 1 - 1 / k ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have hr : ∀ K, ¬ d.rooted K := fun K ⟨s, hs, _⟩ ↦ by simp [hroot] at hs
  let W : Finset (Finset V) → ℝ := fun C ↦
    ∏ K ∈ C, (Real.exp (∑ x ∈ K, d.H x) - 1 + d.q * Real.exp (colorLog d.q (k * d.bSum K)))
  have hWpos : ∀ C, 0 < W C := fun C ↦ prod_pos fun K _ ↦ by
    have := Real.one_le_exp (h.hSum_nonneg K)
    have : 0 ≤ Real.exp (∑ x ∈ K, d.H x) - 1 := sub_nonneg.mpr this
    have := mul_pos hq (Real.exp_pos (colorLog d.q (k * d.bSum K)))
    linarith
  set p := (1 - 5 * d.t) / (1 + 5 * d.t) with hp
  set r := 10 * d.t / k ^ 2 / (1 + 5 * d.t) with hrdef
  set s := 10 * d.t * (1 - 1 / k ^ 2) / (1 + 5 * d.t) with hs
  have hp₀ : 0 < p := div_pos (by linarith) hN
  have hr₀ : 0 < r := by positivity
  have hs₀ : 0 < s := by positivity
  have hprs : p + r + s = 1 := by
    rw [hp, hrdef, hs]
    field_simp
    ring
  -- The product over the clusters.
  have hpoint : ∀ X, d.plus (G.clusters X) * Real.exp (-(S / d.q)) ≤
      (d.minus (G.clusters X) * Real.exp (S / d.q)) ^ p * W (G.clusters X) ^ r *
        fieldProd d.q d.H (G.clusters X) ^ s := by
    intro X
    have hS := sum_bSum (d := d) (G.isCells X)
    have e₁ : d.plus (G.clusters X) * Real.exp (-(S / d.q)) = ∏ K ∈ G.clusters X,
        (d.q - 1 + Real.exp (d.hSum K + d.bSum K)) * Real.exp (-(d.bSum K / d.q)) := by
      rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, ← sum_div, hS]
      congr 1
      exact prod_congr rfl fun K _ ↦ ite_eq_right (hr K)
    have e₂ : d.minus (G.clusters X) * Real.exp (S / d.q) = ∏ K ∈ G.clusters X,
        (Real.exp (d.hSum K) + (d.q - 2) + Real.exp (-d.bSum K)) *
          Real.exp (d.bSum K / d.q) := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← sum_div, hS]
      congr 1
      exact prod_congr rfl fun K _ ↦ ite_eq_right (hr K)
    have n₁ : ∀ K, 0 ≤ (Real.exp (d.hSum K) + (d.q - 2) + Real.exp (-d.bSum K)) *
        Real.exp (d.bSum K / d.q) := fun K ↦ mul_nonneg (by
          have := Real.one_le_exp (h.hSum_nonneg K)
          have := Real.exp_pos (-d.bSum K)
          linarith [h.one_le]) (Real.exp_nonneg _)
    have n₂ : ∀ K, 0 ≤ Real.exp (∑ x ∈ K, d.H x) - 1 +
        d.q * Real.exp (colorLog d.q (k * d.bSum K)) := fun K ↦ add_nonneg
          (sub_nonneg.mpr (Real.one_le_exp (h.hSum_nonneg K))) (by positivity)
    have n₃ : ∀ K : Finset V, 0 ≤ d.q - 1 + Real.exp (∑ x ∈ K, d.H x) := fun K ↦ by
      linarith [h.one_le, Real.exp_pos (∑ x ∈ K, d.H x)]
    rw [e₁, e₂, fieldProd, ← Real.finsetProd_rpow _ _ fun K _ ↦ n₁ K,
      ← Real.finsetProd_rpow _ _ fun K _ ↦ n₂ K, ← Real.finsetProd_rpow _ _ fun K _ ↦ n₃ K,
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun K _ ↦ mul_nonneg (by
      linarith [h.one_le, Real.exp_pos (d.hSum K + d.bSum K)]) (Real.exp_nonneg _)) fun K _ ↦ ?_
    exact cluster_hoelder h.one_le ht h.t_le hk hkt (h.hSum_nonneg K) (h.bSum_nonneg K)
  -- The sum over the edges.
  have hsum := total_hoelder (v := v) hv (C := C) (R := R) (p := ![p, r, s])
    (F := fun X ↦ d.plus (G.clusters X) * Real.exp (-(S / d.q)))
    (f := ![fun X ↦ d.minus (G.clusters X) * Real.exp (S / d.q), fun X ↦ W (G.clusters X),
      fun X ↦ fieldProd d.q d.H (G.clusters X)])
    (fun j ↦ by fin_cases j <;> assumption)
    (by simpa only [Fin.sum_univ_three, Matrix.cons_val] using hprs)
    (fun j X ↦ by
      fin_cases j
      · exact mul_nonneg (h.minus_pos _).le (Real.exp_nonneg _)
      · exact (hWpos _).le
      · exact (fieldProd_pos h.one_le _ _).le)
    (fun X ↦ by simpa only [Fin.prod_univ_three, Matrix.cons_val] using hpoint X)
  simp only [Fin.prod_univ_three, Matrix.cons_val] at hsum
  have c₁ : ∀ (F : Finset (Finset V) → ℝ) (a : ℝ),
      total v C R (fun X ↦ F (G.clusters X) * a) = cellSum v G C R F * a := fun F a ↦ by
    simp only [mul_comm _ a]
    exact total_const_mul a
  rw [c₁, c₁] at hsum
  have z₁ : 0 < cellSum v G C R d.plus := total_pos hv fun X _ ↦ h.plus_pos _
  have z₂ : 0 < cellSum v G C R d.minus := total_pos hv fun X _ ↦ h.minus_pos _
  have z₃ : 0 < cellSum v G C R W := total_pos hv fun X _ ↦ hWpos _
  have z₄ : 0 < cellSum v G C R (fieldProd d.q d.H) := fieldSum_pos h hv _
  have z₅ : 0 < cellSum v G C R (d.colorProd k) := total_pos hv fun X _ ↦ colorProd_pos h k _
  have z₆ : 0 < cellSum v G C R fun C ↦ d.q ^ #C := total_pos hv fun X _ ↦ pow_pos hq _
  have hlog := Real.log_le_log (by positivity) hsum
  change _ ≤ Real.log ((cellSum v G C R d.minus * Real.exp (S / d.q)) ^ p *
    cellSum v G C R W ^ r * cellSum v G C R (fieldProd d.q d.H) ^ s) at hlog
  rw [Real.log_mul z₁.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow z₃, Real.log_rpow z₄,
    Real.log_mul z₂.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hghost := ghost_compare (v := v) (G := G) h.one_le hv (C := C) (R := R) h.H_nonneg
    (J := fun K ↦ Real.exp (colorLog d.q (k * d.bSum K)))
    (by simp [Data.bSum, h.one_le])
    (fun K ↦ Real.one_le_exp (colorLog_nonneg h.one_le
      (mul_nonneg hk₀.le (h.bSum_nonneg K))))
    (fun K L hKL ↦ exp_colorLog_union h hk₀.le hKL)
  have hlog' := Real.log_le_log (mul_pos z₃ z₆) hghost
  change Real.log (cellSum v G C R W * _) ≤
    Real.log (cellSum v G C R (fieldProd d.q d.H) * cellSum v G C R (d.colorProd k)) at hlog'
  rw [Real.log_mul z₃.ne' z₆.ne', Real.log_mul z₄.ne' z₅.ne'] at hlog'
  -- Combine, with `a p = b` and `a r = (t / k)²`.
  have ha := h.a_pos
  have hap : d.a * p = d.b := by
    rw [hp, Data.a, Data.b]
    field_simp
  have har : d.a * r = (d.t / k) ^ 2 := by
    rw [hrdef, Data.a]
    field_simp
  have hs' : s = 1 - p - r := by linarith
  rw [hs'] at hlog
  have m₁ := mul_le_mul_of_nonneg_left hlog ha.le
  have m₂ := mul_le_mul_of_nonneg_left hlog' (mul_nonneg ha.le hr₀.le)
  rw [← hap, ← har]
  linarith

end StatMech.Separation
