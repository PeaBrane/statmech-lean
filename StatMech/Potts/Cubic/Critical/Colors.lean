module

public import StatMech.Finite.Product
public import StatMech.Potts.Cubic.Torus

/-!
# Local color counts on the periodic cube

The Gibbs weight is the exponential of the number of matching edges. Changing one color changes
the exponent by the number of neighbors of the new color, and all colors have the same law.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Critical

variable {d N q : ℕ} {β : ℝ}

/-- Indicator that a site has a given color. -/
def ind (c : Fin q) (σ : Torus d N → Fin q) (x : Torus d N) : ℝ := if σ x = c then 1 else 0

/-- Fraction of the neighbors of a site that have a given color. -/
def near (c : Fin q) (σ : Torus d N → Fin q) (x : Torus d N) : ℝ := avg (ind c σ) x

theorem shift_ne_zero (hN : 1 < N) (i : Fin d) : shift N i ≠ 0 := by
  have : Fact (1 < N) := ⟨hN⟩
  intro h
  have := congrFun h i
  simp [shift] at this

theorem near_update (hN : 1 < N) (σ : Torus d N → Fin q) (x : Torus d N) (c b : Fin q) :
    near b (Function.update σ x c) x = near b σ x := by
  unfold near avg ind
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have hs := shift_ne_zero hN i
  rw [Function.update_of_ne (by simpa using hs), Function.update_of_ne (by simpa using hs)]

theorem sum_ind (σ : Torus d N → Fin q) (x : Torus d N) : ∑ c, ind c σ x = 1 := by simp [ind]

theorem sum_near (hd : 0 < d) (σ : Torus d N → Fin q) (x : Torus d N) :
    ∑ c, near c σ x = 1 := by
  have hM : (2 * d : ℝ) ≠ 0 := by positivity
  unfold near avg
  rw [← mul_sum, sum_comm]
  simp_rw [sum_add_distrib, sum_ind]
  rw [inv_mul_eq_one₀ hM]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

variable [NeZero N]

/-- Number of edges whose two ends have the same color. -/
def agree (σ : Torus d N → Fin q) : ℝ :=
  ∑ i : Fin d, ∑ x : Torus d N, if σ x = σ (x + shift N i) then 1 else 0

theorem two_agree (hd : 0 < d) (σ : Torus d N → Fin q) :
    2 * agree σ = 2 * d * ∑ x, near (σ x) σ x := by
  have hM : (2 * d : ℝ) ≠ 0 := by positivity
  unfold near avg
  rw [← mul_sum, mul_inv_cancel_left₀ hM, sum_comm, two_mul, agree]
  simp_rw [sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ ?_
    simp only [ind, eq_comm]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [← (Equiv.subRight (shift N i)).sum_comp]
    refine sum_congr rfl fun x _ ↦ ?_
    simp [ind]

/-- Matching edges that avoid one site. -/
def rest (σ : Torus d N → Fin q) (x : Torus d N) : ℝ :=
  ∑ i : Fin d, ∑ y ∈ (univ.erase x).erase (x - shift N i),
    if σ y = σ (y + shift N i) then 1 else 0

theorem agree_update (hd : 0 < d) (hN : 1 < N) (σ : Torus d N → Fin q) (x : Torus d N)
    (c : Fin q) :
    agree (Function.update σ x c) = 2 * d * near c σ x + rest σ x := by
  have hM : (2 * d : ℝ) ≠ 0 := by positivity
  unfold near avg
  rw [mul_inv_cancel_left₀ hM, rest, agree, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hs := shift_ne_zero hN i
  have h1 : x - shift N i ≠ x := by simpa using hs
  have h2 : x + shift N i ≠ x := by simpa using hs
  rw [← add_sum_erase univ _ (mem_univ x),
    ← add_sum_erase (univ.erase x) _ (mem_erase.mpr ⟨h1, mem_univ _⟩), ← add_assoc]
  congr 1
  · simp [ind, h1, h2, eq_comm]
  · refine sum_congr rfl fun y hy ↦ ?_
    simp only [mem_erase, mem_univ, and_true] at hy
    rw [Function.update_of_ne hy.2, Function.update_of_ne]
    rintro rfl
    exact hy.1 (by simp)

/-- Sum over configurations by first refreshing one site. -/
theorem sum_refresh (x : Torus d N) (H : (Torus d N → Fin q) → ℝ) :
    ∑ σ, ∑ c, H (Function.update σ x c) = q * ∑ σ, H σ := by
  have h := (spareSwap (Fin q) x).sum_comp (fun p : (Torus d N → Fin q) × Fin q ↦ H p.1)
  simp only [Fintype.sum_prod_type] at h
  change (∑ σ : Torus d N → Fin q, ∑ c, H (Function.update σ x c)) = _ at h
  rw [h, mul_sum]
  simp

variable [NeZero q]

theorem mass_eq (hβ : 0 ≤ β) (σ : Torus d N → Fin q) :
    (torusSpin d N q β).mass σ = Real.exp (β * agree σ) := by
  change (torusNet d N).spinMass (fun _ ↦ act β) σ = _
  rw [agree, ← Fintype.sum_prod_type'
    (f := fun (i : Fin d) (x : Torus d N) ↦ if σ x = σ (x + shift N i) then (1 : ℝ) else 0),
    mul_sum, Real.exp_sum, Network.spinMass]
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases h : σ e.2 = σ (e.2 + shift N e.1)
  · have h' : σ ((torusNet d N).src e) = σ ((torusNet d N).dst e) := h
    rw [ite_eq_left h, ite_eq_left h', act_of_nonneg hβ, mul_one, sub_add_cancel]
  · have h' : ¬σ ((torusNet d N).src e) = σ ((torusNet d N).dst e) := h
    rw [ite_eq_right h, ite_eq_right h']
    simp

/-- A bound for the tilted color average bounds the probability-weighted local match. -/
theorem expect_near_le (hd : 0 < d) (hN : 1 < N) (hβ : 0 ≤ β) (x : Torus d N)
    (G : (Torus d N → Fin q) → ℝ) (hG : ∀ σ c, G (Function.update σ x c) = G σ)
    (h : ∀ σ, ∑ c, Real.exp (2 * d * β * near c σ x) * near c σ x ≤
      (∑ c, Real.exp (2 * d * β * near c σ x)) * G σ) :
    (torusSpin d N q β).expect (fun σ ↦ near (σ x) σ x) ≤ (torusSpin d N q β).expect G := by
  unfold Weight.expect
  simp only [smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Weight.total_pos _).le)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  refine le_of_mul_le_mul_left ?_ hq
  rw [← sum_refresh x, ← sum_refresh x]
  refine sum_le_sum fun σ _ ↦ ?_
  have hm (c : Fin q) : (torusSpin d N q β).mass (Function.update σ x c) =
      Real.exp (β * rest σ x) * Real.exp (2 * d * β * near c σ x) := by
    rw [mass_eq hβ, agree_update hd hN, ← Real.exp_add]
    congr 1
    ring
  simp only [hm, near_update hN, Function.update_self, hG, mul_assoc, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simpa only [mul_assoc, sum_mul] using h σ

/-- The law is unchanged when the colors are permuted. -/
theorem expect_recolor (e : Equiv.Perm (Fin q)) (hβ : 0 ≤ β) (F : (Torus d N → Fin q) → ℝ) :
    (torusSpin d N q β).expect (fun σ ↦ F (e ∘ σ)) = (torusSpin d N q β).expect F := by
  unfold Weight.expect
  congr 1
  rw [← (Equiv.arrowCongr (Equiv.refl (Torus d N)) e).sum_comp
    (fun σ ↦ (torusSpin d N q β).mass σ • F σ)]
  refine sum_congr rfl fun σ _ ↦ ?_
  have h : (Equiv.arrowCongr (Equiv.refl (Torus d N)) e) σ = e ∘ σ := rfl
  rw [h, mass_eq hβ, mass_eq hβ]
  simp [agree]

theorem expect_ind (hβ : 0 ≤ β) (c : Fin q) (F : (Torus d N → ℝ) → ℝ) :
    (torusSpin d N q β).expect (fun σ ↦ F (ind c σ)) =
      (torusSpin d N q β).expect (fun σ ↦ F (first σ)) := by
  rw [← expect_recolor (Equiv.swap 0 c) hβ (fun σ ↦ F (first σ))]
  congr 1
  funext σ
  congr 1
  funext x
  have h : Equiv.swap 0 c (σ x) = 0 ↔ σ x = c := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  by_cases hx : σ x = c
  · simp [ind, first, hx]
  · simp [ind, first, hx, h]

theorem expect_first (hβ : 0 ≤ β) (x : Torus d N) :
    (torusSpin d N q β).expect (fun σ ↦ first σ x) = 1 / q := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h : ∑ c : Fin q, (torusSpin d N q β).expect (fun σ ↦ ind c σ x) = 1 := by
    simp only [Weight.expect_prob]
    rw [sum_comm]
    simp only [← mul_sum, sum_ind, mul_one, Weight.sum_prob]
  simp only [expect_ind hβ _ (fun f ↦ f x)] at h
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [eq_div_iff hq, mul_comm]
  exact h

end StatMech.Cubic.Critical
