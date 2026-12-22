module

public import StatMech.Potts.Cubic.Sparse.Insert
public import StatMech.Potts.Cubic.Shortcut.Contacts
public import StatMech.Potts.Cubic.Critical.Steps
public import StatMech.Potts.Cubic.Energy
public import StatMech.Potts.Cubic.Tilt

/-!
# The probability that a sparse set has one prescribed color

Two exponential moments bound the probability that a set `A` of sites of the periodic cube has the
first color throughout. One tilts by the indicator of `A`. The other inserts independent uniform
colors on `A`. The first is good at strong coupling and the second at weak coupling. Where they
cross, the bound is `exp (-(1 - θ) ^ 2 * #A * log q / g)` up to small errors, with `g` the Green
energy per site of `A` and `θ` the order parameter in a cube. No bound on the coupling is needed.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Sparse

open Shortcut Energy

variable {d N : ℕ} [NeZero N] {q : ℕ} [NeZero q] {β : ℝ}

/-! ### Counting edges by the walk operator -/

theorem card_star_eq (hd : 0 < d) {A : Finset (Torus d N)} {w : Torus d N} (hw : w ∉ A) :
    (#(star (torusNet d N) A w) : ℝ) = 2 * d * avg (ind A) w := by
  have hM : (2 * d : ℝ) ≠ 0 := by positivity
  rw [avg, mul_inv_cancel_left₀ hM, Shortcut.star, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  have h (x : Torus d N) : (((if w ∉ A ∧ ((torusNet d N).src (i, x) = w ∧
      (torusNet d N).dst (i, x) ∈ A ∨ (torusNet d N).dst (i, x) = w ∧
        (torusNet d N).src (i, x) ∈ A) then 1 else 0 : ℕ)) : ℝ) =
      (if x = w then ind A (w + shift N i) else 0) +
        if x = w - shift N i then ind A (w - shift N i) else 0 := by
    simp only [torusNet, ind]
    by_cases h1 : x = w
    · subst h1
      have h2 : x + shift N i ∈ A → x ≠ x - shift N i := by
        intro h h'
        rw [eq_sub_iff_add_eq] at h'
        exact hw (h' ▸ h)
      by_cases h3 : x + shift N i ∈ A
      · simp [hw, h3, h2 h3]
      · by_cases h4 : x = x - shift N i
        · have : x - shift N i ∉ A := h4 ▸ hw
          simp [hw, h3, this]
        · simp [hw, h3, h4]
    · by_cases h2 : x = w - shift N i
      · subst h2
        simp [hw, h1]
      · have h3 : ¬x + shift N i = w := fun h ↦ h2 (eq_sub_iff_add_eq.mpr h)
        simp [h1, h2, h3]
  rw [sum_congr rfl fun x _ ↦ h x, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp

theorem star_of_mem {A : Finset (Torus d N)} {w : Torus d N} (hw : w ∈ A) :
    star (torusNet d N) A w = ∅ := filter_eq_empty_iff.mpr fun _ _ he ↦ he.1 hw

theorem card_inside_eq (hd : 0 < d) (A : Finset (Torus d N)) :
    2 * (#(inside (torusNet d N) A) : ℝ) = 2 * d * dot (ind A) (avg (ind A)) := by
  have hM : (2 * d : ℝ) ≠ 0 := by positivity
  have h1 : (#(inside (torusNet d N) A) : ℝ) =
      ∑ i : Fin d, ∑ x, ind A x * ind A (x + shift N i) := by
    rw [inside, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ ?_
    simp only [torusNet, ind]
    by_cases h1 : x ∈ A <;> by_cases h2 : x + shift N i ∈ A <;> simp [h1, h2]
  have h2 (i : Fin d) : ∑ x, ind A x * ind A (x - shift N i) =
      ∑ x, ind A x * ind A (x + shift N i) := by
    rw [← Equiv.sum_comp (Equiv.addRight (shift N i))]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    exact mul_comm _ _
  have h3 : 2 * d * dot (ind A) (avg (ind A)) =
      ∑ i : Fin d, (∑ x, ind A x * ind A (x + shift N i) +
        ∑ x, ind A x * ind A (x - shift N i)) := by
    simp only [dot, avg, mul_left_comm (ind A _), ← mul_sum]
    rw [mul_inv_cancel_left₀ hM]
    simp only [mul_sum, mul_add, ← sum_add_distrib]
    exact sum_comm
  rw [h3, h1, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [h2]; ring

theorem sum_ind (A : Finset (Torus d N)) : ∑ x, ind A x = #A := by simp [ind]

theorem dot_ind (A : Finset (Torus d N)) (f : Torus d N → ℝ) :
    dot (ind A) f = ∑ x ∈ A, f x := by simp [dot, ind]

omit [NeZero N] in
theorem ind_nonneg (A : Finset (Torus d N)) (x : Torus d N) : 0 ≤ ind A x := by
  unfold ind; split_ifs <;> norm_num

theorem sum_star_eq (hd : 0 < d) (A : Finset (Torus d N)) :
    ∑ w, (#(star (torusNet d N) A w) : ℝ) = 2 * d * (#A - dot (ind A) (avg (ind A))) := by
  rw [← sum_sdiff (subset_univ A), sum_eq_zero (s := A) fun w hw ↦ by rw [star_of_mem hw]; simp,
    add_zero, sum_congr rfl fun w hw ↦ card_star_eq hd (mem_sdiff.mp hw).2, ← mul_sum, dot_ind,
    ← sum_ind A, ← Tilt.sum_avg hd (ind A), ← sum_sdiff (subset_univ A), add_sub_cancel_right]

/-! ### An exponential moment for a Laplacian plus a spread remainder -/

/-- The moment bound of `expect_exp_tilt` for a function given as a Laplacian of any sign plus a
small nonnegative remainder. -/
theorem expect_exp_split {l : ℕ} (hl : 0 < l) (hN : 2 * l ∣ N) (h4 : 4 * l ≤ N) (hd : 0 < d)
    (hβ : 0 < β) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (v c : Torus d N → ℝ)
    (hc : ∀ x, 0 ≤ c x) (hs : ∀ x, (2 * l : ℝ) ^ d * ((1 + δ) / δ * c x) ≤ η) :
    (torusSpin d N q β).expect (fun σ ↦ Real.exp (dot ((v - avg v) + c) (first σ))) ≤
      Real.exp ((1 + δ) * (1 - 1 / q) * dot v (v - avg v) / (2 * (2 * d * β)) +
        mark d q β l * (1 + η) * ∑ x, c x) := by
  have hδ1 : 0 < 1 + δ := by linarith
  have h₁ := expect_exp_drop (q := q) ((even_two_mul l).trans_dvd hN) (by omega) hd hβ
    (fun x ↦ (1 + δ) * v x)
  have h₂ := expect_exp_spread (q := q) hl hN h4 hβ.le hη hη1 (fun x ↦ (1 + δ) / δ * c x)
    (fun x ↦ mul_nonneg (by positivity) (hc x)) hs
  have h := Tilt.expect_exp_convex (torusSpin d N q β) ![1 / (1 + δ), δ / (1 + δ)]
    ![_, _]
    ![fun σ ↦ dot ((fun x ↦ (1 + δ) * v x) - avg fun x ↦ (1 + δ) * v x) (first σ),
      fun σ ↦ dot (fun x ↦ (1 + δ) / δ * c x) (first σ)]
    (Fin.forall_fin_two.mpr ⟨by simp only [Matrix.cons_val_zero]; positivity,
      by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; positivity⟩)
    (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp)
    (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h₃ (σ : Torus d N → Fin q) :
      1 / (1 + δ) * dot ((fun x ↦ (1 + δ) * v x) - avg fun x ↦ (1 + δ) * v x) (first σ) +
        δ / (1 + δ) * dot (fun x ↦ (1 + δ) / δ * c x) (first σ) =
      dot ((v - avg v) + c) (first σ) := by
    simp only [dot, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.sub_apply, Pi.add_apply, Tilt.avg_smul]
    field_simp
  simp only [h₃] at h
  refine h.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  have h₄ : dot (fun x ↦ (1 + δ) * v x) ((fun x ↦ (1 + δ) * v x) - avg fun x ↦ (1 + δ) * v x) =
      (1 + δ) ^ 2 * dot v (v - avg v) := by
    simp only [dot, mul_sum, Pi.sub_apply, Tilt.avg_smul]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [h₄, ← mul_sum]
  have : (d : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### The two bounds -/

/-- Probability that all sites of `A` have the first color. -/
def pinned (q : ℕ) [NeZero q] (β : ℝ) (A : Finset (Torus d N)) : ℝ :=
  (torusSpin d N q β).expect fun σ ↦ if ∀ x ∈ A, σ x = 0 then (1 : ℝ) else 0

variable (A : Finset (Torus d N))

/-- Tilt by a multiple of the indicator of `A`. -/
theorem pinned_mul_le (s : ℝ) : pinned q β A * Real.exp (s * #A) ≤
    (torusSpin d N q β).expect fun σ ↦ Real.exp (dot (fun x ↦ s * ind A x) (first σ)) := by
  rw [pinned, mul_comm, ← smul_eq_mul, ← Weight.expect_smul]
  refine Weight.expect_mono _ fun σ ↦ ?_
  split_ifs with h
  · have : dot (fun x ↦ s * ind A x) (first σ) = s * #A := by
      simp only [dot, mul_assoc, ← mul_sum]
      congr 1
      have := dot_ind A (first σ)
      rw [dot] at this
      rw [this, sum_congr rfl fun x hx ↦ by rw [first, h x hx, ite_eq_left rfl]]
      simp
    rw [this, smul_eq_mul, mul_one]
  · simpa using (Real.exp_pos _).le

/-- Energy of the function whose Laplacian gives the field of the insertion bound. -/
theorem insert_energy_le (hd : 0 < d) (K : ℕ) {t ε : ℝ} (ht : 0 ≤ t)
    (hs : ∀ x, avg^[K + 1] (ind A) x ≤ ε) :
    dot (t • Critical.sweep (K + 1) (ind A) - ind A)
        ((t • Critical.sweep (K + 1) (ind A) - ind A) -
          avg (t • Critical.sweep (K + 1) (ind A) - ind A)) ≤
      t ^ 2 * green K (ind A) - 2 * t * #A + 2 * t * ε * #A + #A -
        dot (ind A) (avg (ind A)) := by
  set u := ind A with hu
  set U := Critical.sweep (K + 1) u with hU
  set g := avg^[K + 1] u with hg
  have hsw : U - avg U = u - g := Critical.sweep_sub (K + 1) u
  have havg : (t • U - u) - avg (t • U - u) = t • (u - g) - (u - avg u) := by
    have h : avg (t • U - u) = t • avg U - avg u := by
      rw [sub_eq_add_neg, Critical.avg_add, Critical.avg_smul, ← neg_one_smul ℝ u,
        Critical.avg_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [h, ← hsw, smul_sub]
    abel
  have hsub (f f' h : Torus d N → ℝ) : dot (f - f') h = dot f h - dot f' h := by
    rw [Critical.dot_comm, Critical.dot_sub, Critical.dot_comm h, Critical.dot_comm h]
  have hsm (f h : Torus d N → ℝ) : dot f (t • h) = t * dot f h := by
    rw [Critical.dot_comm, Critical.dot_smul, Critical.dot_comm]
  have h1 : dot U (u - g) ≤ green K u := by
    rw [Critical.dot_sub, Critical.dot_sweep]
    refine sub_le_self _ (Critical.dot_nonneg (fun x ↦ ?_) fun x ↦
      iterate_nonneg hd _ (ind_nonneg A) x)
    rw [hU, Critical.sweep_apply]
    exact sum_nonneg fun j _ ↦ iterate_nonneg hd _ (ind_nonneg A) x
  have huu : dot u u = #A := by simp [hu, dot, ind]
  have hug : dot u g ≤ ε * #A := by
    rw [hu, dot_ind, mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ ↦ hs x
  have h2 : dot U (u - avg u) = #A - dot u g := by
    rw [Critical.dot_sub, dot_avg hd, ← hsub, hsw, Critical.dot_comm, Critical.dot_sub, huu]
  rw [havg, hsub, Critical.dot_smul, Critical.dot_sub U (t • (u - g)),
    Critical.dot_sub u (t • (u - g)), hsm, hsm, h2, Critical.dot_sub u u g,
    Critical.dot_sub u u (avg u), huu]
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_left hug ht
  linarith

/-- Insert uniform colors on `A`, with the field that cancels the edges leaving `A`. -/
theorem pinned_insert_le {l : ℕ} (hl : 0 < l) (hN : 2 * l ∣ N) (h4 : 4 * l ≤ N) (hd : 0 < d)
    (hβ : 0 < β) {κ ε t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (K : ℕ)
    (hs : ∀ x, avg^[K + 1] (ind A) x ≤ ε)
    (hsmall : (2 * l : ℝ) ^ d * ((1 + κ) / κ * (2 * d * β * ε)) ≤ κ) :
    pinned q β A * ((q : ℝ) ^ #A *
        Real.exp ((2 * d * β * dot (ind A) (avg (ind A)) / 2 + 2 * d * β * t * #A) / q -
          2 * d * β * dot (ind A) (avg (ind A)) / 2)) ≤
      Real.exp ((1 + κ) * (1 - 1 / q) * (2 * d * β) / 2 *
        (t ^ 2 * green K (ind A) - 2 * t * #A + 2 * t * ε * #A + #A -
          dot (ind A) (avg (ind A))) + mark d q β l * (1 + κ) * (2 * d * β * t * #A)) := by
  set u := ind A with hu
  set J : ℝ := 2 * d * β with hJ
  have hJ0 : 0 < J := by positivity
  set i := dot u (avg u) with hi
  set U := Critical.sweep (K + 1) u with hU
  set v : Torus d N → ℝ := J • (t • U - u) with hv
  set c : Torus d N → ℝ := (J * t) • avg^[K + 1] u with hc
  have hg0 (x) : 0 ≤ avg^[K + 1] u x := iterate_nonneg hd _ (ind_nonneg A) x
  have hc0 (x) : 0 ≤ c x := mul_nonneg (mul_nonneg hJ0.le ht) (hg0 x)
  have hN4 : 4 ≤ N := by omega
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  -- the field, on and off `A`
  have hb (x) : ((v - avg v) + c) x = J * (t * u x - (u x - avg u x)) := by
    have h : avg (t • U - u) = t • avg U - avg u := by
      rw [sub_eq_add_neg, Critical.avg_add, Critical.avg_smul, ← neg_one_smul ℝ u,
        Critical.avg_smul, neg_one_smul, ← sub_eq_add_neg]
    have hsw := congrFun (Critical.sweep_sub (K + 1) u) x
    rw [← hU] at hsw
    simp only [hv, hc, Critical.avg_smul, h, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hsw ⊢
    linear_combination J * t * hsw
  have hins := pin_le_tilt (torusNet d N) A (q := q) (β := β) (torus_loopless hN4)
    (fun _ ↦ sub_nonneg.mpr (Real.one_le_exp hβ.le)) ((v - avg v) + c) fun w hw ↦ by
      rw [hb, card_star_eq hd hw, hu, ind, ite_eq_right hw, hJ]
      ring
  have hin : β * #(inside (torusNet d N) A) = J * i / 2 := by
    have := card_inside_eq hd A
    rw [hJ, hi, hu]
    linear_combination β / 2 * this
  have hsumA : ∑ x ∈ A, ((v - avg v) + c) x = J * (t * #A - #A + i) := by
    rw [sum_congr rfl fun x _ ↦ hb x, ← mul_sum, hi, hu, dot_ind]
    congr 1
    have h1 : ∀ x ∈ A, t * ind A x - (ind A x - avg (ind A) x) = (t - 1) + avg (ind A) x := by
      intro x hx
      rw [ind, ite_eq_left hx]
      ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  have hexp : (β * (#(inside (torusNet d N) A) + ∑ w, (#(star (torusNet d N) A w) : ℝ)) +
      ∑ x ∈ A, ((v - avg v) + c) x) / q - β * #(inside (torusNet d N) A) =
      (J * i / 2 + J * t * #A) / q - J * i / 2 := by
    rw [mul_add, hin, hsumA, sum_star_eq hd]
    congr 2
    rw [hJ, hi, hu]
    ring
  rw [hexp] at hins
  have hpot : torusSpin d N q β = (torusNet d N).potts (fun _ ↦ Real.exp β - 1)
      (fun _ ↦ sub_nonneg.mpr (Real.one_le_exp hβ.le)) (Fin q) := by
    unfold torusSpin
    simp only [act_of_nonneg hβ.le]
  rw [pinned, hpot]
  refine hins.trans ?_
  have hfirst (σ : Torus d N → Fin q) : ∑ x, ((v - avg v) + c) x * hit σ x =
      dot ((v - avg v) + c) (first σ) := rfl
  simp only [hfirst]
  rw [← hpot]
  have hspread (x) : (2 * l : ℝ) ^ d * ((1 + κ) / κ * c x) ≤ κ := by
    refine le_trans ?_ hsmall
    have h1 : c x ≤ J * ε := by
      simp only [hc, Pi.smul_apply, smul_eq_mul]
      calc J * t * avg^[K + 1] u x ≤ J * 1 * avg^[K + 1] u x := by
            gcongr
            exact hg0 x
        _ ≤ J * ε := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hs x) hJ0.le
    gcongr
  refine (expect_exp_split (q := q) hl hN h4 hd hβ hκ hκ.le hκ1 v c hc0 hspread).trans
    (Real.exp_le_exp.mpr (add_le_add ?_ (le_of_eq ?_)))
  · have hE := insert_energy_le A hd K ht hs
    have hv2 : dot v (v - avg v) = J ^ 2 * dot (t • U - u) ((t • U - u) - avg (t • U - u)) := by
      rw [hv, Critical.avg_smul, ← smul_sub, Critical.dot_smul, Critical.dot_comm,
        Critical.dot_smul, Critical.dot_comm]
      ring
    have ha : 0 ≤ 1 - 1 / (q : ℝ) := by
      rw [sub_nonneg, div_le_one hq0]
      exact Nat.one_le_cast.mpr (NeZero.pos q)
    rw [← hJ, hv2]
    calc (1 + κ) * (1 - 1 / q) * (J ^ 2 * dot (t • U - u) ((t • U - u) - avg (t • U - u))) /
          (2 * J) = (1 + κ) * (1 - 1 / q) * J / 2 *
            dot (t • U - u) ((t • U - u) - avg (t • U - u)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
  · have hmass (j : ℕ) : ∑ x, avg^[j] u x = #A := by
      induction j with
      | zero => exact sum_ind A
      | succ j ih => rw [Function.iterate_succ_apply', Tilt.sum_avg hd, ih]
    simp only [hc, Pi.smul_apply, smul_eq_mul, ← mul_sum, hmass]

/-- The exponents of the two bounds, before they are combined. -/
theorem exponents_le {J a m θ g t κ ε n i G L : ℝ} (hJ : 0 < J) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hm : m = 1 - a + a * θ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hg : 1 ≤ g) (ht : t * g = 1 - θ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hε : ε ≤ κ) (hn : 0 ≤ n) (hi : 0 ≤ i) (hG : G ≤ g * n) :
    (1 + κ) * a * ((J * t) ^ 2 * G) / (2 * J) + m * (1 + κ) * (J * t * n) - J * t * n ≤
        -(a * J / 2 * (t * (1 - θ))) * n + 4 * κ * J * n ∧
      (1 + κ) * a * J / 2 * (t ^ 2 * G - 2 * t * n + 2 * t * ε * n + n - i) +
          m * (1 + κ) * (J * t * n) - ((J * i / 2 + J * t * n) * (1 - a) - J * i / 2) - n * L ≤
        (-L + a * J / 2 * (1 - t * (1 - θ))) * n + 4 * κ * J * n := by
  have hg0 : 0 < g := by linarith
  have ht0 : 0 ≤ t := by
    refine le_of_mul_le_mul_right ?_ hg0
    rw [zero_mul, ht]
    linarith
  have ht1 : t ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hg0
    rw [ht]
    linarith
  have hc0 : 0 ≤ t * (1 - θ) := mul_nonneg ht0 (by linarith)
  have hc1 : t * (1 - θ) ≤ 1 := by nlinarith
  have hm1 : m ≤ 1 := by rw [hm]; nlinarith
  have hm0 : 0 ≤ m := by rw [hm]; nlinarith
  have hG' : t ^ 2 * G ≤ t * (1 - θ) * n := by
    calc t ^ 2 * G ≤ t ^ 2 * (g * n) := mul_le_mul_of_nonneg_left hG (sq_nonneg t)
      _ = t * (t * g) * n := by ring
      _ = _ := by rw [ht]
  have hJn : 0 ≤ J * n := by positivity
  have hκJ : 0 ≤ κ * (J * n) := by positivity
  have haJ : 0 ≤ (1 + κ) * a * J / 2 := by positivity
  have hmark : m * (1 + κ) * (J * t * n) ≤ m * (J * t * n) + κ * (J * n) := by
    have h1 : m * t ≤ 1 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hκJ
    linarith
  constructor
  · have e : (1 + κ) * a * ((J * t) ^ 2 * G) / (2 * J) = (1 + κ) * a * J / 2 * (t ^ 2 * G) := by
      field_simp
    have h1 := mul_le_mul_of_nonneg_left hG' haJ
    have h2 : a * (t * (1 - θ)) ≤ 1 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hκJ
    rw [e]
    have h4 : m * (J * t * n) - J * t * n = -(a * J * (t * (1 - θ))) * n := by rw [hm]; ring
    linarith
  · have hin : t * ε ≤ κ := by nlinarith
    have hQ : t ^ 2 * G - 2 * t * n + 2 * t * ε * n + n - i ≤
        t * (1 - θ) * n - 2 * t * n + 2 * κ * n + n - i := by
      have := mul_le_mul_of_nonneg_right hin hn
      linarith
    have h1 := mul_le_mul_of_nonneg_left hQ haJ
    have hQ4 : t * (1 - θ) * n - 2 * t * n + 2 * κ * n + n - i ≤ 4 * n := by
      have h5 := mul_le_mul_of_nonneg_right hc1 hn
      have h6 := mul_le_mul_of_nonneg_right hκ1 hn
      have h7 := mul_nonneg ht0 hn
      linarith
    have h2 := mul_le_mul_of_nonneg_left hQ4 (show 0 ≤ κ * a * J / 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right ha1 hκJ
    have h4 : m * (J * t * n) = J * t * n * (1 - a) + a * θ * (J * t * n) := by rw [hm]; ring
    have e : (1 + κ) * a * J / 2 * (t * (1 - θ) * n - 2 * t * n + 2 * κ * n + n - i) =
        κ * a * J / 2 * (t * (1 - θ) * n - 2 * t * n + 2 * κ * n + n - i) +
          (a * J / 2 * (t * (1 - θ) * n - 2 * t * n + n - i) + a * (κ * (J * n))) := by ring
    have e2 : a * J / 2 * (t * (1 - θ) * n - 2 * t * n + n - i) + a * θ * (J * t * n) =
        a * J / 2 * (1 - t * (1 - θ)) * n - a * J * i / 2 := by ring
    linarith

/-- **Pinning bound.** A set `A` whose truncated Green energy is at most `g * #A` has the first
color throughout with probability at most `exp (-(1 - θ) ^ 2 * #A * log q / g)`, up to an error
that vanishes with `κ`. Here `θ` is the wired connection probability in a cube of radius `l`. -/
theorem pinned_le {l : ℕ} (hl : 0 < l) (hN : 2 * l ∣ N) (h4 : 4 * l ≤ N) (hd : 0 < d)
    (hβ : 0 < β) {κ ε g : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hε : ε ≤ κ) (hg : 1 ≤ g) (K : ℕ)
    (hG : green K (ind A) ≤ g * #A) (hs : ∀ x, avg^[K + 1] (ind A) x ≤ ε)
    (hsmall : (2 * l : ℝ) ^ d * ((1 + κ) / κ * (2 * d * β * ε)) ≤ κ)
    (hθ : 0 ≤ wiredArm d q β l) (hθ1 : wiredArm d q β l ≤ 1) :
    pinned q β A ≤ Real.exp ((-((1 - wiredArm d q β l) ^ 2 / g * Real.log q) +
      4 * κ * (2 * d * β)) * #A) := by
  set θ := wiredArm d q β l with hθdef
  set J : ℝ := 2 * d * β with hJ
  have hJ0 : 0 < J := by positivity
  have hg0 : 0 < g := by linarith
  set t := (1 - θ) / g with ht
  have htg : t * g = 1 - θ := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hg0.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hg0]; linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (NeZero.pos q)
  set a : ℝ := 1 - 1 / q with ha
  have ha0 : 0 ≤ a := by rw [ha, sub_nonneg, div_le_one hq0]; exact hq1
  have ha1 : a ≤ 1 := by
    have : 0 ≤ 1 / (q : ℝ) := by positivity
    linarith
  have hm : mark d q β l = 1 - a + a * θ := by rw [mark, ← ha, ← hθdef, ha]; ring
  set i := dot (ind A) (avg (ind A)) with hi
  have hi0 : 0 ≤ i := Critical.dot_nonneg (ind_nonneg A) fun x ↦
    iterate_nonneg hd 1 (ind_nonneg A) x
  have hn : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  obtain ⟨hA, hB⟩ := exponents_le (L := Real.log q) hJ0 ha0 ha1 hm hθ hθ1 hg htg hκ hκ1 hε hn hi0
    hG
  -- the bound at strong coupling
  have h1 : pinned q β A ≤ Real.exp ((-(a * J / 2 * (t * (1 - θ))) + 4 * κ * J) * #A) := by
    have hf (x) : 0 ≤ J * t * ind A x := mul_nonneg (mul_nonneg hJ0.le ht0) (ind_nonneg A x)
    have hsc : avg^[K + 1] (fun x ↦ J * t * ind A x) = (J * t) • avg^[K + 1] (ind A) :=
      Critical.avg_iterate_smul (J * t) (ind A) (K + 1)
    have h := (pinned_mul_le (q := q) (β := β) A (J * t)).trans
      (expect_exp_tilt (q := q) hl hN h4 hd hβ hκ hκ.le hκ1 K _ hf fun x ↦ by
        refine le_trans ?_ hsmall
        rw [hsc]
        have h2 : J * t * avg^[K + 1] (ind A) x ≤ J * ε := by
          calc J * t * avg^[K + 1] (ind A) x ≤ J * 1 * avg^[K + 1] (ind A) x := by
                gcongr
                exact iterate_nonneg hd _ (ind_nonneg A) x
            _ ≤ J * ε := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hs x) hJ0.le
        simp only [Pi.smul_apply, smul_eq_mul]
        gcongr)
    have hgr : green K (fun x ↦ J * t * ind A x) = (J * t) ^ 2 * green K (ind A) :=
      Critical.green_smul K (J * t) (ind A)
    rw [← mul_sum, sum_ind, hgr, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith
  -- the bound at weak coupling
  have h2 : pinned q β A ≤
      Real.exp ((-Real.log q + a * J / 2 * (1 - t * (1 - θ)) + 4 * κ * J) * #A) := by
    have h := pinned_insert_le (q := q) A hl hN h4 hd hβ hκ hκ1 ht0 ht1 K hs hsmall
    rw [show (q : ℝ) ^ #A = Real.exp (#A * Real.log q) by
      rw [Real.exp_nat_mul, Real.exp_log hq0], ← Real.exp_add, ← le_div_iff₀ (Real.exp_pos _),
      ← Real.exp_sub] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have e : (J * i / 2 + J * t * #A) / q = (J * i / 2 + J * t * #A) * (1 - a) := by
      rw [ha]; field_simp; ring
    rw [← hJ, ← hi, e, ← ha]
    linarith
  have hc : t * (1 - θ) = (1 - θ) ^ 2 / g := by rw [ht]; ring
  have hc0 : 0 ≤ t * (1 - θ) := mul_nonneg ht0 (by linarith)
  have hc1 : t * (1 - θ) ≤ 1 := by nlinarith
  rw [← hc]
  rcases le_total (Real.log q) (a * J / 2) with hL | hL
  · refine h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hn))
    have := mul_le_mul_of_nonneg_right hL hc0
    linarith
  · refine h2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hn))
    have := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hc1)
    linarith

end StatMech.Cubic.Sparse
