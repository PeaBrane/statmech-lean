module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import StatMech.Riesz.Kernel

@[expose] public section

/-!
# Joint convexity of the perturbed edge energy

For an edge whose shorter arc has length `ρ(s) = s` or `ρ(s) = L - s`, consider

  `F(t, s) = β g(s) + θ t s + (t² / 2) (θ² ρ(s)^{2-a} / (β a (1 - a)) + δ)`.

Since `g'' ≥ a (1 - a) ρ^{a-2}`, the Hessian of `F` is positive semidefinite at `t = 0`, with slack
`δ β g''` in the determinant. Hence `F` is jointly convex for `|t| < ε`, with `ε` depending only on a
bound for `|θ|`. This is the per-edge input to the Prékopa route to Brascamp–Lieb.
-/

namespace Peapods.NegativeRiesz

noncomputable section

open Set

/-- A function on a convex subset of `ℝ²` is convex if it is convex along every segment. -/
theorem convexOn_of_segments {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) {F : ℝ × ℝ → ℝ}
    (h : ∀ p ∈ U, ∀ q ∈ U, ConvexOn ℝ (Icc 0 1)
      fun l : ℝ ↦ F (p.1 + l * (q.1 - p.1), p.2 + l * (q.2 - p.2))) :
    ConvexOn ℝ U F := by
  refine ⟨hU, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  have hc := (h x hx y hy).2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hα hβ hαβ
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_mul, add_zero, one_mul] at hc
  have e1 : (x.1 + β * (y.1 - x.1), x.2 + β * (y.2 - x.2)) = α • x + β • y := by
    have : α = 1 - β := by linarith
    subst this
    ext <;> simp <;> ring
  have e2 : (x.1 + (y.1 - x.1), x.2 + (y.2 - x.2)) = y := by ext <;> simp
  have e3 : (x.1, x.2) = x := rfl
  rw [e1, e2, e3] at hc
  simpa only [smul_eq_mul] using hc

variable {a L β θ b δ κ1 κ0 : ℝ}

/-- The explicit part of the perturbed edge energy. -/
def edgeMain (a L β θ b δ κ1 κ0 : ℝ) (p : ℝ × ℝ) : ℝ :=
  β * (-(p.2 ^ a) - (L - p.2) ^ a) + θ * p.1 * p.2 +
    p.1 ^ 2 / 2 * (b * (κ1 * p.2 + κ0) ^ (2 - a) + δ)

/-- Positive semidefinite binary quadratic forms are nonnegative. -/
private theorem quad_nonneg {P Q A τ σ : ℝ} (hP : 0 < P) (hQ : Q ^ 2 ≤ P * A) :
    0 ≤ τ ^ 2 * P + 2 * τ * σ * Q + σ ^ 2 * A := by
  have h : 0 ≤ P * (τ ^ 2 * P + 2 * τ * σ * Q + σ ^ 2 * A) := by
    have : P * (τ ^ 2 * P + 2 * τ * σ * Q + σ ^ 2 * A) =
        (P * τ + Q * σ) ^ 2 + (P * A - Q ^ 2) * σ ^ 2 := by ring
    rw [this]
    have := sq_nonneg (P * τ + Q * σ)
    have := mul_nonneg (sub_nonneg.2 hQ) (sq_nonneg σ)
    linarith
  exact (mul_nonneg_iff_of_pos_left hP).1 h

/-- Pointwise nonnegativity of the second derivative along a segment. -/
private theorem edge_second_nonneg {a L β θ b δ ε s p t τ σ κ1 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) (hb : 0 ≤ b) (hbθ : b * (β * a * (1 - a)) = θ ^ 2) (hδ : 0 < δ) (hε : 0 < ε)
    (hεδ : 2 * |θ| * ε * (b * (2 - a) * L ^ (1 - a)) + ε ^ 2 * (b * (2 - a) * L ^ (1 - a)) ^ 2 ≤
      δ * (β * a * (1 - a)) * L ^ (a - 2))
    (hs : 0 < s) (hs' : s < L) (hp0 : 0 < p) (hpL : p ≤ L) (hpe : p = s ∨ p = L - s)
    (hκabs : |κ1| = 1) (ht : |t| ≤ ε) :
    0 ≤ τ ^ 2 * (b * p ^ (2 - a) + δ) + 2 * τ * σ * (θ + t * (b * (2 - a) * κ1 * p ^ (1 - a))) +
      σ ^ 2 * (β * a * (1 - a) * (s ^ (a - 2) + (L - s) ^ (a - 2))) +
      σ ^ 2 * (t ^ 2 / 2 * (b * (2 - a) * (1 - a) * p ^ (-a))) := by
  have hc : 0 < β * a * (1 - a) := mul_pos (mul_pos hβ ha0) (by linarith)
  have h2a : (0 : ℝ) ≤ 2 - a := by linarith
  have h1a : (0 : ℝ) ≤ 1 - a := by linarith
  have hLs : 0 < L - s := sub_pos.2 hs'
  have hE : 0 ≤ σ ^ 2 * (t ^ 2 / 2 * (b * (2 - a) * (1 - a) * p ^ (-a))) :=
    mul_nonneg (sq_nonneg σ) (mul_nonneg (div_nonneg (sq_nonneg t) zero_le_two)
      (mul_nonneg (mul_nonneg (mul_nonneg hb h2a) h1a) (Real.rpow_nonneg hp0.le _)))
  have hp2 : 0 ≤ p ^ (2 - a) := Real.rpow_nonneg hp0.le _
  have hPv : 0 < b * p ^ (2 - a) + δ := add_pos_of_nonneg_of_pos (mul_nonneg hb hp2) hδ
  have hS1 : 0 ≤ s ^ (a - 2) := Real.rpow_nonneg hs.le _
  have hS2 : 0 ≤ (L - s) ^ (a - 2) := Real.rpow_nonneg hLs.le _
  have hρ : p ^ (a - 2) ≤ s ^ (a - 2) + (L - s) ^ (a - 2) := by
    rcases hpe with h | h <;> rw [h] <;> linarith
  have hLa : L ^ (a - 2) ≤ s ^ (a - 2) + (L - s) ^ (a - 2) := by
    have := Real.rpow_le_rpow_of_nonpos hs hs'.le (by linarith : a - 2 ≤ 0)
    linarith
  have hpow : p ^ (2 - a) * p ^ (a - 2) = 1 := by
    rw [← Real.rpow_add hp0]; norm_num
  set c := β * a * (1 - a) with hcdef
  set Sm := s ^ (a - 2) + (L - s) ^ (a - 2) with hSmdef
  have hPA : θ ^ 2 + δ * c * L ^ (a - 2) ≤ (b * p ^ (2 - a) + δ) * (c * Sm) := by
    have h1 : θ ^ 2 ≤ b * p ^ (2 - a) * (c * Sm) := by
      have := mul_le_mul_of_nonneg_left hρ (mul_nonneg (mul_nonneg hb hp2) hc.le)
      calc θ ^ 2 = b * c * (p ^ (2 - a) * p ^ (a - 2)) := by rw [hpow, mul_one, ← hbθ]
        _ = b * p ^ (2 - a) * c * p ^ (a - 2) := by ring
        _ ≤ b * p ^ (2 - a) * c * Sm := this
        _ = b * p ^ (2 - a) * (c * Sm) := by ring
    have h2 : δ * c * L ^ (a - 2) ≤ δ * (c * Sm) := by
      have := mul_le_mul_of_nonneg_left hLa (mul_nonneg hδ.le hc.le)
      calc δ * c * L ^ (a - 2) ≤ δ * c * Sm := this
        _ = δ * (c * Sm) := by ring
    have : (b * p ^ (2 - a) + δ) * (c * Sm) = b * p ^ (2 - a) * (c * Sm) + δ * (c * Sm) := by ring
    linarith
  set K := b * (2 - a) * L ^ (1 - a) with hKdef
  have hK : |b * (2 - a) * κ1 * p ^ (1 - a)| ≤ K := by
    have hPa : p ^ (1 - a) ≤ L ^ (1 - a) := Real.rpow_le_rpow hp0.le hpL h1a
    rw [abs_mul, abs_mul, hκabs, mul_one, abs_of_nonneg (Real.rpow_nonneg hp0.le _),
      abs_of_nonneg (mul_nonneg hb h2a)]
    exact mul_le_mul_of_nonneg_left hPa (mul_nonneg hb h2a)
  set u := t * (b * (2 - a) * κ1 * p ^ (1 - a)) with hudef
  have hu : |u| ≤ ε * K := by
    rw [hudef, abs_mul]
    exact mul_le_mul ht hK (abs_nonneg _) hε.le
  have hθu : θ * u ≤ |θ| * (ε * K) := by
    calc θ * u ≤ |θ * u| := le_abs_self _
      _ = |θ| * |u| := abs_mul θ u
      _ ≤ |θ| * (ε * K) := mul_le_mul_of_nonneg_left hu (abs_nonneg θ)
  have hu2 : u ^ 2 ≤ (ε * K) ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hQ : (θ + u) ^ 2 ≤ (b * p ^ (2 - a) + δ) * (c * Sm) := by
    have : (θ + u) ^ 2 = θ ^ 2 + 2 * (θ * u) + u ^ 2 := by ring
    have : (ε * K) ^ 2 = ε ^ 2 * K ^ 2 := by ring
    nlinarith
  have := quad_nonneg (τ := τ) (σ := σ) hPv hQ
  linarith

theorem convexOn_edgeMain (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β)
    (hκ : (κ1 = 1 ∧ κ0 = 0) ∨ (κ1 = -1 ∧ κ0 = L)) (hb : 0 ≤ b)
    (hbθ : b * (β * a * (1 - a)) = θ ^ 2) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hεδ : 2 * |θ| * ε * (b * (2 - a) * L ^ (1 - a)) + ε ^ 2 * (b * (2 - a) * L ^ (1 - a)) ^ 2 ≤
      δ * (β * a * (1 - a)) * L ^ (a - 2)) :
    ConvexOn ℝ (Ioo (-ε) ε ×ˢ Ioo 0 L) (edgeMain a L β θ b δ κ1 κ0) := by
  have hU : Convex ℝ (Ioo (-ε) ε ×ˢ Ioo 0 L) := (convex_Ioo _ _).prod (convex_Ioo _ _)
  refine convexOn_of_segments hU fun p hp q hq ↦ ?_
  set τ := q.1 - p.1
  set σ := q.2 - p.2
  set T : ℝ → ℝ := fun l ↦ p.1 + l * τ with hTdef
  set S : ℝ → ℝ := fun l ↦ p.2 + l * σ with hSdef
  set P : ℝ → ℝ := fun l ↦ κ1 * S l + κ0 with hPdef
  -- The segment stays in the open rectangle.
  have hseg : ∀ l ∈ Icc (0 : ℝ) 1, T l ∈ Ioo (-ε) ε ∧ S l ∈ Ioo 0 L := by
    intro l hl
    have hm := hU hp hq (sub_nonneg.2 hl.2) hl.1 (by ring)
    have e : (1 - l) • p + l • q = (T l, S l) := by
      ext <;> simp [T, S, τ, σ] <;> ring
    rw [e] at hm
    exact ⟨hm.1, hm.2⟩
  have hSpos : ∀ l ∈ Icc (0 : ℝ) 1, 0 < S l := fun l hl ↦ (hseg l hl).2.1
  have hSlt : ∀ l ∈ Icc (0 : ℝ) 1, S l < L := fun l hl ↦ (hseg l hl).2.2
  have hPeq : ∀ l, P l = S l ∨ P l = L - S l := by
    intro l
    rcases hκ with ⟨h1, h0⟩ | ⟨h1, h0⟩
    · left; simp [P, h1, h0]
    · right; simp [P, h1, h0]; ring
  have hPpos : ∀ l ∈ Icc (0 : ℝ) 1, 0 < P l := by
    intro l hl
    rcases hPeq l with h | h <;> rw [h]
    · exact hSpos l hl
    · linarith [hSlt l hl]
  have hPle : ∀ l ∈ Icc (0 : ℝ) 1, P l ≤ L := by
    intro l hl
    rcases hPeq l with h | h <;> rw [h]
    · exact (hSlt l hl).le
    · linarith [hSpos l hl]
  -- Derivatives along the segment.
  have hT : ∀ l, HasDerivAt T τ l := fun l ↦ (hasDerivAt_mul_const τ).const_add p.1
  have hS : ∀ l, HasDerivAt S σ l := fun l ↦ (hasDerivAt_mul_const σ).const_add p.2
  have hP : ∀ l, HasDerivAt P (κ1 * σ) l := fun l ↦ ((hS l).const_mul κ1).add_const κ0
  have hLS : ∀ l, HasDerivAt (fun l ↦ L - S l) (-σ) l := fun l ↦ (hS l).const_sub L
  set φ : ℝ → ℝ := fun l ↦ β * (-(S l ^ a) - (L - S l) ^ a) + θ * T l * S l +
    T l ^ 2 / 2 * (b * P l ^ (2 - a) + δ) with hφdef
  set φ' : ℝ → ℝ := fun l ↦ β * (-(σ * a * S l ^ (a - 1)) - -σ * a * (L - S l) ^ (a - 1)) +
    θ * (τ * S l + T l * σ) + (2 * T l * τ / 2 * (b * P l ^ (2 - a) + δ) +
      T l ^ 2 / 2 * (b * (κ1 * σ * (2 - a) * P l ^ (2 - a - 1)))) with hφ'def
  set φ'' : ℝ → ℝ := fun l ↦
    β * (-(σ * a * (σ * (a - 1) * S l ^ (a - 1 - 1))) - -σ * a * (-σ * (a - 1) *
      (L - S l) ^ (a - 1 - 1))) + θ * (τ * σ + τ * σ) +
      (2 * τ * τ / 2 * (b * P l ^ (2 - a) + δ) +
        2 * T l * τ / 2 * (b * (κ1 * σ * (2 - a) * P l ^ (2 - a - 1))) +
        (2 * T l * τ / 2 * (b * (κ1 * σ * (2 - a) * P l ^ (2 - a - 1))) +
          T l ^ 2 / 2 * (b * (κ1 * σ * (2 - a) * (κ1 * σ * (2 - a - 1) *
            P l ^ (2 - a - 1 - 1)))))) with hφ''def
  have hφ : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' l) l := by
    intro l hl
    have h1 := (hS l).rpow_const (p := a) (Or.inl (hSpos l hl).ne')
    have h2 := (hLS l).rpow_const (p := a) (Or.inl (by linarith [hSlt l hl]))
    have h3 := (hP l).rpow_const (p := 2 - a) (Or.inl (hPpos l hl).ne')
    have h := ((h1.neg.sub h2).const_mul β).add (((hT l).const_mul θ).mul (hS l)) |>.add
      ((((hT l).pow 2).div_const 2).mul ((h3.const_mul b).add_const δ))
    convert h using 1
    simp only [φ', Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  have hφ' : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' l) l := by
    intro l hl
    have h1 := (hS l).rpow_const (p := a - 1) (Or.inl (hSpos l hl).ne')
    have h2 := (hLS l).rpow_const (p := a - 1) (Or.inl (by linarith [hSlt l hl]))
    have h3 := (hP l).rpow_const (p := 2 - a) (Or.inl (hPpos l hl).ne')
    have h4 := (hP l).rpow_const (p := 2 - a - 1) (Or.inl (hPpos l hl).ne')
    have h := (((h1.const_mul (σ * a)).neg.sub (h2.const_mul (-σ * a))).const_mul β).add
      (((hS l).const_mul τ).add ((hT l).mul_const σ) |>.const_mul θ) |>.add
      (((((hT l).const_mul 2).mul_const τ).div_const 2).mul ((h3.const_mul b).add_const δ) |>.add
        ((((hT l).pow 2).div_const 2).mul ((h4.const_mul (κ1 * σ * (2 - a))).const_mul b)))
    convert h using 1
    simp only [φ'', Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) (f' := φ') (f'' := φ'') ?_ ?_ ?_ ?_
  · exact fun l hl ↦ (hφ l hl).continuousAt.continuousWithinAt
  · intro l hl
    rw [interior_Icc] at hl
    exact (hφ l (Ioo_subset_Icc_self hl)).hasDerivWithinAt
  · intro l hl
    rw [interior_Icc] at hl
    exact (hφ' l (Ioo_subset_Icc_self hl)).hasDerivWithinAt
  · intro l hl
    rw [interior_Icc] at hl
    have hl' := Ioo_subset_Icc_self hl
    have hs := hSpos l hl'
    have hs' := hSlt l hl'
    have hp0 := hPpos l hl'
    have hpL := hPle l hl'
    have ht := (hseg l hl').1
    -- Rewrite `φ''` as a quadratic form in `(τ, σ)` plus a nonnegative remainder.
    have hκ2 : κ1 * κ1 = 1 := by rcases hκ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num
    have hid : φ'' l = τ ^ 2 * (b * P l ^ (2 - a) + δ) +
        2 * τ * σ * (θ + T l * (b * (2 - a) * κ1 * P l ^ (1 - a))) +
        σ ^ 2 * (β * a * (1 - a) * (S l ^ (a - 2) + (L - S l) ^ (a - 2))) +
        σ ^ 2 * (T l ^ 2 / 2 * (b * (2 - a) * (1 - a) * P l ^ (-a))) := by
      rw [hφ''def]
      simp only []
      rw [show (2 : ℝ) - a - 1 - 1 = -a by ring, show (2 : ℝ) - a - 1 = 1 - a by ring,
        show a - 1 - 1 = a - 2 by ring]
      linear_combination (T l ^ 2 / 2 * b * (2 - a) * (1 - a) * σ ^ 2 * P l ^ (-a)) * hκ2
    rw [hid]
    have hκabs : |κ1| = 1 := by rcases hκ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num
    have hTabs : |T l| ≤ ε := by rw [abs_le]; exact ⟨ht.1.le, ht.2.le⟩
    exact edge_second_nonneg ha0 ha1 hβ hb hbθ hδ hε hεδ hs hs' hp0 hpL (hPeq l) hκabs hTabs

/-- The perturbed edge energy `F(t, s)` is jointly convex on `(-ε, ε) × (0, L)`. -/
theorem convexOn_edge (ha0 : 0 < a) (ha1 : a < 1) (hL : 0 < L) (hβ : 0 < β)
    (hκ : (κ1 = 1 ∧ κ0 = 0) ∨ (κ1 = -1 ∧ κ0 = L)) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hεδ : 2 * |θ| * ε * (θ ^ 2 / (β * a * (1 - a)) * (2 - a) * L ^ (1 - a)) +
      ε ^ 2 * (θ ^ 2 / (β * a * (1 - a)) * (2 - a) * L ^ (1 - a)) ^ 2 ≤
      δ * (β * a * (1 - a)) * L ^ (a - 2)) :
    ConvexOn ℝ (Ioo (-ε) ε ×ˢ Ioo 0 L) fun p : ℝ × ℝ ↦
      β * kernel a L p.2 + θ * p.1 * p.2 +
        p.1 ^ 2 / 2 * (θ ^ 2 / (β * a * (1 - a)) * (κ1 * p.2 + κ0) ^ (2 - a) + δ) := by
  have hc : 0 < β * a * (1 - a) := mul_pos (mul_pos hβ ha0) (by linarith)
  have hU : Convex ℝ (Ioo (-ε) ε ×ˢ Ioo 0 L) := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hmain := convexOn_edgeMain (b := θ ^ 2 / (β * a * (1 - a))) (θ := θ) ha0 ha1 hβ hκ
    (div_nonneg (sq_nonneg θ) hc.le) (div_mul_cancel₀ _ hc.ne') hδ hε hεδ
  have hrest : ConvexOn ℝ (Ioo (-ε) ε ×ˢ Ioo 0 L) fun p : ℝ × ℝ ↦ β • kernelRest a L p.2 :=
    ((((convexOn_kernelRest ha0.le ha1.le hL).subset Ioo_subset_Icc_self (convex_Ioo 0 L)).comp_linearMap
      (LinearMap.snd ℝ ℝ ℝ)).subset (fun _ hp ↦ And.right hp) hU).smul hβ.le
  refine (hmain.add hrest).congr fun p _ ↦ ?_
  simp only [Pi.add_apply, edgeMain, kernelRest, smul_eq_mul]
  ring

end

end Peapods.NegativeRiesz
