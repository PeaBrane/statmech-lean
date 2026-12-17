module

public import StatMech.Riesz.Cycle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
# A cheap unit flow in the long-range cycle network

On `ℤ/N` give the edge `{j, k}` the conductance `d_N(j, k)^{a-2}`, where `d_N` is the cyclic
distance. The circulant Laplacian is diagonalized by the characters of `ℤ/N`; the potential of the
dipole `δ_i - δ_0` is written in this basis, and its current is a unit flow from `0` to `i` whose
energy is bounded uniformly in `N` (manuscript Lemma `lem:network`).
-/

namespace Peapods.NegativeRiesz

noncomputable section

open Finset

namespace Network

variable {N : ℕ} [NeZero N] {a : ℝ}

local notation "e" => (ZMod.stdAddChar (N := N))

/-! ### Characters -/

theorem re_char_neg (x : ZMod N) : (e (-x)).re = (e x).re := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.conj_re]

theorem im_char_neg (x : ZMod N) : (e (-x)).im = -(e x).im := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.conj_im]

theorem re_char_add (x y : ZMod N) :
    (e (x + y)).re = (e x).re * (e y).re - (e x).im * (e y).im := by
  rw [AddChar.map_add_eq_mul, Complex.mul_re]

theorem re_char_le_one (x : ZMod N) : (e x).re ≤ 1 := by
  calc (e x).re ≤ ‖e x‖ := Complex.re_le_norm _
    _ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem neg_one_le_re_char (x : ZMod N) : -1 ≤ (e x).re := by
  have h1 : ‖e x‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have h2 := Complex.abs_re_le_norm (e x)
  rw [h1] at h2
  linarith [neg_abs_le (e x).re]

theorem re_char_natCast (n : ℕ) : (e (n : ZMod N)).re = Real.cos (2 * Real.pi * n / N) := by
  have h := ZMod.stdAddChar_coe (N := N) (n : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (N : ℂ) =
      ((2 * Real.pi * n / N : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Orthogonality: `∑_m Re e(m t) = N [t = 0]`. -/
theorem sum_re_char (t : ZMod N) :
    ∑ m : ZMod N, (e (m * t)).re = if t = 0 then (N : ℝ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := (e)) t (ZMod.isPrimitive_stdAddChar N)
  have h' := congrArg Complex.re h
  rw [Complex.re_sum] at h'
  rw [h']
  split_ifs <;> simp [ZMod.card]

/-! ### Conductances -/

/-- Cyclic distance of `g` from `0` in `ℤ/N`. -/
def cd (g : ZMod N) : ℕ := min g.val (N - g.val)

theorem cd_neg (g : ZMod N) : cd (-g) = cd g := by
  unfold cd
  rw [ZMod.neg_val]
  split_ifs with h
  · subst h; simp
  · have := ZMod.val_lt g
    omega

/-- Conductance `w(g) = cd(g)^{a-2}` off the diagonal. -/
def cond (a : ℝ) (g : ZMod N) : ℝ := if g = 0 then 0 else (cd g : ℝ) ^ (a - 2)

theorem cond_neg (g : ZMod N) : cond a (-g) = cond a g := by
  simp only [cond, neg_eq_zero, cd_neg]

omit [NeZero N] in
theorem cond_nonneg (g : ZMod N) : 0 ≤ cond a g := by
  unfold cond
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem sum_cond_im (m : ZMod N) : ∑ g : ZMod N, cond a g * (e (m * g)).im = 0 := by
  have h : ∑ g : ZMod N, cond a g * (e (m * g)).im =
      ∑ g : ZMod N, cond a (-g) * (e (m * -g)).im :=
    (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun g ↦ by simp).symm
  simp only [cond_neg, mul_neg, im_char_neg, mul_neg, Finset.sum_neg_distrib] at h
  linarith

/-! ### The circulant Laplacian and its eigenfunctions -/

/-- Eigenvalue `λ_m = ∑_g w(g) (1 - Re e(m g))`. -/
def eig (a : ℝ) (m : ZMod N) : ℝ := ∑ g : ZMod N, cond a g * (1 - (e (m * g)).re)

/-- The Laplacian `(L f)(j) = ∑_k w(j - k) (f j - f k)`. -/
def lap (a : ℝ) (f : ZMod N → ℝ) (j : ZMod N) : ℝ := ∑ k : ZMod N, cond a (j - k) * (f j - f k)

/-- The cosine eigenfunction `j ↦ Re e(m (j - s))`. -/
def wave (m s j : ZMod N) : ℝ := (e (m * (j - s))).re

theorem lap_wave (m s j : ZMod N) : lap a (wave m s) j = eig a m * wave m s j := by
  unfold lap
  rw [← Fintype.sum_equiv (Equiv.subLeft j) (fun g ↦ cond a g * (wave m s j - wave m s (j - g)))
    _ fun g ↦ by simp]
  have hw : ∀ g, wave m s (j - g) =
      wave m s j * (e (m * g)).re + (e (m * (j - s))).im * (e (m * g)).im := by
    intro g
    rw [wave, wave, show m * (j - g - s) = m * (j - s) + -(m * g) by ring, re_char_add,
      re_char_neg, im_char_neg]
    ring
  simp only [hw]
  have hsplit : ∀ g, cond a g * (wave m s j - (wave m s j * (e (m * g)).re +
      (e (m * (j - s))).im * (e (m * g)).im)) =
      wave m s j * (cond a g * (1 - (e (m * g)).re)) -
        (e (m * (j - s))).im * (cond a g * (e (m * g)).im) := fun g ↦ by ring
  simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_cond_im, mul_zero, sub_zero]
  rw [eig, mul_comm]

/-- The real potential of the dipole `δ_i - δ_0`. -/
def pot (a : ℝ) (i j : ZMod N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ m ∈ univ.erase (0 : ZMod N), (wave m i j - wave m 0 j) / eig a m

theorem lap_linear (f g : ZMod N → ℝ) (c : ℝ) (j : ZMod N) :
    lap a (fun k ↦ c * (f k - g k)) j = c * (lap a f j - lap a g j) := by
  unfold lap
  beta_reduce
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem lap_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod N → ℝ) (j : ZMod N) :
    lap a (fun k ↦ ∑ t ∈ s, f t k) j = ∑ t ∈ s, lap a (f t) j := by
  unfold lap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

/-- The potential solves `L v = δ_i - δ_0` when all nonzero eigenvalues are nonzero. -/
theorem lap_pot (heig : ∀ m : ZMod N, m ≠ 0 → eig a m ≠ 0) (i j : ZMod N) :
    lap a (pot a i) j = (if j = i then 1 else 0) - (if j = 0 then 1 else 0) := by
  have hsmul : ∀ (c : ℝ) (f : ZMod N → ℝ), lap a (fun k ↦ c * f k) j = c * lap a f j := by
    intro c f
    unfold lap
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  unfold pot
  rw [hsmul, lap_sum]
  have hterm : ∀ m ∈ univ.erase (0 : ZMod N),
      lap a (fun k ↦ (wave m i k - wave m 0 k) / eig a m) j = wave m i j - wave m 0 j := by
    intro m hm
    have hm0 := heig m (Finset.ne_of_mem_erase hm)
    have : (fun k ↦ (wave m i k - wave m 0 k) / eig a m) =
        fun k ↦ (eig a m)⁻¹ * (wave m i k - wave m 0 k) := by
      funext k; rw [div_eq_inv_mul]
    rw [this, lap_linear, lap_wave, lap_wave]
    field_simp
  rw [Finset.sum_congr rfl hterm]
  -- Add back the vanishing `m = 0` term and use orthogonality.
  have h0 : wave (0 : ZMod N) i j - wave 0 0 j = 0 := by simp [wave]
  have hfull : ∑ m ∈ univ.erase (0 : ZMod N), (wave m i j - wave m 0 j) =
      ∑ m : ZMod N, (wave m i j - wave m 0 j) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod N)), h0, add_zero]
  rw [hfull, Finset.sum_sub_distrib]
  simp only [wave, sub_zero]
  rw [sum_re_char, sum_re_char]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [sub_eq_zero]
  split_ifs <;> field_simp <;> ring

/-! ### Elementary estimates -/

/-- `1 - cos x ≥ 2 x² / π²` on `[0, π]` (Jordan's inequality). -/
theorem one_sub_cos_ge {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi) :
    2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := by
  have hπ := Real.pi_pos
  have h1 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cos_sq'] at h
    linarith
  have h2 := Real.mul_le_sin (x := x / 2) (by linarith) (by linarith)
  have h3 : x / Real.pi ≤ Real.sin (x / 2) := by
    calc x / Real.pi = 2 / Real.pi * (x / 2) := by field_simp
      _ ≤ _ := h2
  have h4 : 0 ≤ x / Real.pi := div_nonneg hx0 hπ.le
  have h5 : (x / Real.pi) ^ 2 ≤ Real.sin (x / 2) ^ 2 := pow_le_pow_left₀ h4 h3 2
  rw [h1]
  have : 2 * x ^ 2 / Real.pi ^ 2 = 2 * (x / Real.pi) ^ 2 := by field_simp
  rw [this]
  linarith

/-- `(a + 1) ∑_{r=1}^{R} r^a ≥ R^{a+1}`. -/
theorem sum_rpow_ge (ha : 0 ≤ a) (R : ℕ) :
    (R : ℝ) ^ (a + 1) ≤ (a + 1) * ∑ s ∈ range R, ((s : ℝ) + 1) ^ a := by
  have hterm : ∀ s ∈ range R, ((s : ℝ) + 1) ^ (a + 1) - (s : ℝ) ^ (a + 1) ≤
      (a + 1) * ((s : ℝ) + 1) ^ a := by
    intro s _
    set t : ℝ := (s : ℝ) + 1
    have ht : 1 ≤ t := by simp [t]
    have ht0 : 0 < t := by linarith
    have hs1 : -1 ≤ -1 / t := by
      rw [neg_div, neg_le_neg_iff, div_le_one ht0]; exact ht
    have hnn : 0 ≤ 1 + -1 / t := by linarith
    have hb := one_add_mul_self_le_rpow_one_add hs1 (p := a + 1) (by linarith)
    have hmul : t ^ (a + 1) * (1 + -1 / t) ^ (a + 1) = (s : ℝ) ^ (a + 1) := by
      rw [← Real.mul_rpow ht0.le hnn]
      congr 1
      simp only [t]
      field_simp
      ring
    have hta : t ^ (a + 1) = t ^ a * t := Real.rpow_add_one ht0.ne' a
    have := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0.le (a + 1))
    rw [hmul] at this
    have e1 : t ^ (a + 1) * (1 + (a + 1) * (-1 / t)) = t ^ (a + 1) - (a + 1) * t ^ a := by
      rw [hta]; field_simp; ring
    linarith
  have htel := Finset.sum_le_sum hterm
  have hsub : ∑ s ∈ range R, (((s : ℝ) + 1) ^ (a + 1) - (s : ℝ) ^ (a + 1)) =
      (R : ℝ) ^ (a + 1) := by
    have := Finset.sum_range_sub (fun s : ℕ ↦ (s : ℝ) ^ (a + 1)) R
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this
    rw [this, Real.zero_rpow (by linarith), sub_zero]
  rw [hsub, ← Finset.mul_sum] at htel
  exact htel

/-- `a ∑_{r=1}^{M} r^{a-1} ≤ M^a`. -/
theorem sum_rpow_le (ha0 : 0 < a) (ha1 : a ≤ 1) (M : ℕ) :
    a * ∑ s ∈ range M, ((s : ℝ) + 1) ^ (a - 1) ≤ (M : ℝ) ^ a := by
  have hterm : ∀ s ∈ range M, a * ((s : ℝ) + 1) ^ (a - 1) ≤
      ((s : ℝ) + 1) ^ a - (s : ℝ) ^ a := by
    intro s _
    set t : ℝ := (s : ℝ) + 1
    have ht : 1 ≤ t := by simp [t]
    have ht0 : 0 < t := by linarith
    have hs1 : -1 ≤ -1 / t := by
      rw [neg_div, neg_le_neg_iff, div_le_one ht0]; exact ht
    have hnn : 0 ≤ 1 + -1 / t := by linarith
    have hb := rpow_one_add_le_one_add_mul_self hs1 ha0.le ha1
    have hmul : t ^ a * (1 + -1 / t) ^ a = (s : ℝ) ^ a := by
      rw [← Real.mul_rpow ht0.le hnn]
      congr 1
      simp only [t]
      field_simp
      ring
    have hta : t ^ a = t ^ (a - 1) * t := by
      rw [← Real.rpow_add_one ht0.ne']; ring_nf
    have := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0.le a)
    rw [hmul] at this
    have e1 : t ^ a * (1 + a * (-1 / t)) = t ^ a - a * t ^ (a - 1) := by
      rw [hta]; field_simp; ring
    linarith
  have htel := Finset.sum_le_sum hterm
  have hsub : ∑ s ∈ range M, (((s : ℝ) + 1) ^ a - (s : ℝ) ^ a) = (M : ℝ) ^ a := by
    have := Finset.sum_range_sub (fun s : ℕ ↦ (s : ℝ) ^ a) M
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this
    rw [this, Real.zero_rpow ha0.ne', sub_zero]
  rw [hsub, ← Finset.mul_sum] at htel
  exact htel

/-! ### Eigenvalue bounds -/

theorem cd_pos {m : ZMod N} (hm : m ≠ 0) : 1 ≤ cd m := by
  have h1 := ZMod.val_lt m
  have h2 := (ZMod.val_ne_zero m).2 hm
  unfold cd
  omega

theorem two_cd_le (m : ZMod N) : 2 * cd m ≤ N := by
  have := ZMod.val_lt m
  unfold cd
  omega

/-- `Re e(m r) = cos(2π cd(m) r / N)` for natural `r`. -/
theorem re_char_mul_natCast (m : ZMod N) (r : ℕ) :
    (e (m * (r : ZMod N))).re = Real.cos (2 * Real.pi * (cd m : ℝ) * r / N) := by
  have hm' : m = ((m.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val m).symm
  conv_lhs => rw [hm', ← Nat.cast_mul, re_char_natCast]
  have hv := ZMod.val_lt m
  unfold cd
  rcases le_total m.val (N - m.val) with h | h
  · rw [min_eq_left h]
    push_cast
    ring_nf
  · rw [min_eq_right h]
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    rw [← Real.cos_nat_mul_two_pi_sub _ r]
    congr 1
    rw [Nat.cast_sub hv.le]
    push_cast
    field_simp

/-- For `m ≠ 0`, `λ_m ≥ (cd(m) / N)^{1-a} / 4`. -/
theorem eig_ge (ha0 : 0 < a) (ha1 : a < 1) {m : ZMod N} (hm : m ≠ 0) :
    ((cd m : ℝ) / N) ^ (1 - a) / 4 ≤ eig a m := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hc1 : 1 ≤ cd m := cd_pos hm
  have hc2 : 2 * cd m ≤ N := two_cd_le m
  set c := cd m with hc
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc1
  have hy1 : 1 ≤ (N : ℝ) / (2 * c) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hc2
  set R := ⌊(N : ℝ) / (2 * c)⌋₊ with hR
  have hRle : (R : ℝ) ≤ N / (2 * c) := Nat.floor_le (by positivity)
  have hR0 : 0 < R := Nat.floor_pos.2 hy1
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have hc1' : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hlt : ∀ s ∈ range R, 2 * (c : ℝ) * ((s : ℝ) + 1) ≤ N := by
    intro s hs
    have hsR : ((s : ℝ) + 1) ≤ R := by exact_mod_cast Finset.mem_range.1 hs
    have := hsR.trans hRle
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hltN : ∀ s ∈ range R, 2 * (s + 1) ≤ N := by
    intro s hs
    have h := hlt s hs
    have h2 : (2 : ℝ) * ((s : ℝ) + 1) ≤ N := by nlinarith
    exact_mod_cast h2
  have hRge : (N : ℝ) / (4 * c) ≤ R := by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) / (2 * c))
    have : (N : ℝ) / (4 * c) = (N / (2 * c)) / 2 := by field_simp; ring
    rw [this]
    linarith
  -- Each term `r = s + 1 ≤ R` contributes at least `8 (c/N)² r^a`.
  have hterm : ∀ s ∈ range R, 8 * ((c : ℝ) / N) ^ 2 * ((s : ℝ) + 1) ^ a ≤
      cond a ((s + 1 : ℕ) : ZMod N) * (1 - (e (m * ((s + 1 : ℕ) : ZMod N))).re) := by
    intro s hs
    have hr2 := hlt s hs
    have hr2' := hltN s hs
    have hrN : s + 1 < N := by omega
    have hval : ((s + 1 : ℕ) : ZMod N).val = s + 1 := ZMod.val_natCast_of_lt hrN
    have hcd : cd ((s + 1 : ℕ) : ZMod N) = s + 1 := by
      simp only [cd, hval]; omega
    have hne : ((s + 1 : ℕ) : ZMod N) ≠ 0 := by
      rw [← ZMod.val_ne_zero, hval]; omega
    have hcond : cond a ((s + 1 : ℕ) : ZMod N) = ((s : ℝ) + 1) ^ (a - 2) := by
      rw [cond, ite_eq_right hne, hcd]; push_cast; rfl
    rw [hcond, re_char_mul_natCast, ← hc]
    set x := 2 * Real.pi * (c : ℝ) * ((s + 1 : ℕ) : ℝ) / N with hx
    have hπ := Real.pi_pos
    have hx0 : 0 ≤ x := by positivity
    have hxπ : x ≤ Real.pi := by
      rw [hx, div_le_iff₀ hNpos]
      push_cast
      nlinarith
    have h1c := one_sub_cos_ge hx0 hxπ
    have hsx : 2 * x ^ 2 / Real.pi ^ 2 = 8 * ((c : ℝ) / N) ^ 2 * ((s : ℝ) + 1) ^ 2 := by
      rw [hx]; push_cast; field_simp; ring
    rw [hsx] at h1c
    have hst : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hpow : ((s : ℝ) + 1) ^ (a - 2) * ((s : ℝ) + 1) ^ 2 = ((s : ℝ) + 1) ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hst]; norm_num
    calc 8 * ((c : ℝ) / N) ^ 2 * ((s : ℝ) + 1) ^ a
        = ((s : ℝ) + 1) ^ (a - 2) * (8 * ((c : ℝ) / N) ^ 2 * ((s : ℝ) + 1) ^ 2) := by
          rw [← hpow]; ring
      _ ≤ ((s : ℝ) + 1) ^ (a - 2) * (1 - Real.cos x) :=
          mul_le_mul_of_nonneg_left h1c (Real.rpow_nonneg hst.le _)
  have hinj : Set.InjOn (fun s : ℕ ↦ ((s + 1 : ℕ) : ZMod N)) (range R : Set ℕ) := by
    intro s hs t ht hst
    have hs' : s + 1 < N := by have := hltN s (Finset.mem_coe.1 hs); omega
    have ht' : t + 1 < N := by have := hltN t (Finset.mem_coe.1 ht); omega
    have := congrArg ZMod.val hst
    simp only at this
    rw [ZMod.val_natCast_of_lt hs', ZMod.val_natCast_of_lt ht'] at this
    omega
  have hsum : ∑ s ∈ range R, 8 * ((c : ℝ) / N) ^ 2 * ((s : ℝ) + 1) ^ a ≤ eig a m := by
    calc _ ≤ ∑ s ∈ range R,
          cond a ((s + 1 : ℕ) : ZMod N) * (1 - (e (m * ((s + 1 : ℕ) : ZMod N))).re) :=
          Finset.sum_le_sum hterm
      _ = ∑ g ∈ (range R).image (fun s : ℕ ↦ ((s + 1 : ℕ) : ZMod N)),
          cond a g * (1 - (e (m * g)).re) :=
          (Finset.sum_image (f := fun g ↦ cond a g * (1 - (e (m * g)).re)) hinj).symm
      _ ≤ eig a m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun g _ _ ↦ mul_nonneg (cond_nonneg g) (sub_nonneg.2 (re_char_le_one _))
  rw [← Finset.mul_sum] at hsum
  -- Combine with `(a+1) ∑ r^a ≥ R^{a+1} ≥ (N/(4c))^{a+1}`.
  set X : ℝ := (c : ℝ) / N with hX
  have hXpos : 0 < X := by positivity
  have hpowR := sum_rpow_ge ha0.le R
  have hRpow : ((4 * X)⁻¹) ^ (a + 1) ≤ (R : ℝ) ^ (a + 1) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    have : (4 * X)⁻¹ = (N : ℝ) / (4 * c) := by rw [hX]; field_simp
    rw [this]; exact hRge
  have hinv : ((4 * X)⁻¹) ^ (a + 1) = (4 : ℝ) ^ (-(a + 1)) * X ^ (-(a + 1)) := by
    rw [Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) hXpos.le,
      Real.rpow_neg (by norm_num), Real.rpow_neg hXpos.le, mul_inv]
  have hX2 : X ^ 2 * X ^ (-(a + 1)) = X ^ (1 - a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hXpos]; norm_num; ring_nf
  have h4 : (4 : ℝ) ^ (-(2 : ℝ)) ≤ (4 : ℝ) ^ (-(a + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h16 : (4 : ℝ) ^ (-(2 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have hXa : 0 < X ^ (1 - a) := Real.rpow_pos_of_pos hXpos _
  have hS : 0 ≤ ∑ s ∈ range R, ((s : ℝ) + 1) ^ a :=
    Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (by positivity) a
  have key : X ^ (1 - a) / 4 ≤ 8 * X ^ 2 * ∑ s ∈ range R, ((s : ℝ) + 1) ^ a := by
    have hlow : (4 : ℝ) ^ (-(a + 1)) * X ^ (-(a + 1)) ≤
        (a + 1) * ∑ s ∈ range R, ((s : ℝ) + 1) ^ a := by
      rw [← hinv]; exact hRpow.trans hpowR
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 8 * X ^ 2)
    have : 8 * X ^ 2 * ((4 : ℝ) ^ (-(a + 1)) * X ^ (-(a + 1))) =
        8 * (4 : ℝ) ^ (-(a + 1)) * X ^ (1 - a) := by rw [← hX2]; ring
    rw [this] at hmul
    have h4' : (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (-(a + 1)) := h16 ▸ h4
    nlinarith
  linarith

theorem eig_pos (ha0 : 0 < a) (ha1 : a < 1) {m : ZMod N} (hm : m ≠ 0) : 0 < eig a m := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hc : (0 : ℝ) < cd m := by exact_mod_cast cd_pos hm
  exact lt_of_lt_of_le (by positivity) (eig_ge ha0 ha1 hm)

/-- Reindexing the nonzero residues by their representatives `1, …, N - 1`. -/
theorem sum_erase_zero_val (F : ℕ → ℝ) :
    ∑ m ∈ univ.erase (0 : ZMod N), F m.val = ∑ s ∈ range (N - 1), F (s + 1) := by
  refine Finset.sum_nbij' (fun m ↦ m.val - 1) (fun s ↦ ((s + 1 : ℕ) : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have h1 := ZMod.val_lt m
    have h2 := (ZMod.val_ne_zero m).2 (Finset.ne_of_mem_erase hm)
    simp only [Finset.mem_range]
    omega
  · intro s hs
    have hs' : s + 1 < N := by have := Finset.mem_range.1 hs; omega
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    rw [← ZMod.val_ne_zero, ZMod.val_natCast_of_lt hs']
    omega
  · intro m hm
    have h2 := (ZMod.val_ne_zero m).2 (Finset.ne_of_mem_erase hm)
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
  · intro s hs
    have hs' : s + 1 < N := by have := Finset.mem_range.1 hs; omega
    rw [ZMod.val_natCast_of_lt hs']
    omega
  · intro m hm
    have h2 := (ZMod.val_ne_zero m).2 (Finset.ne_of_mem_erase hm)
    rw [Nat.sub_add_cancel (by omega)]

/-- `N⁻¹ ∑_{m ≠ 0} λ_m⁻¹ ≤ 8 / a`. -/
theorem sum_inv_eig_le (ha0 : 0 < a) (ha1 : a < 1) :
    (N : ℝ)⁻¹ * ∑ m ∈ univ.erase (0 : ZMod N), (eig a m)⁻¹ ≤ 8 / a := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  -- Step 1: `λ_m⁻¹ ≤ 4 (cd/N)^{a-1} ≤ 4 ((val/N)^{a-1} + ((-m).val/N)^{a-1})`.
  have hstep : ∀ m ∈ univ.erase (0 : ZMod N), (eig a m)⁻¹ ≤
      4 * (((m.val : ℝ) / N) ^ (a - 1) + (((-m).val : ℝ) / N) ^ (a - 1)) := by
    intro m hm
    have hm0 := Finset.ne_of_mem_erase hm
    have hc : (0 : ℝ) < cd m := by exact_mod_cast cd_pos hm0
    have hcN : (0 : ℝ) < (cd m : ℝ) / N := by positivity
    have h1 : (eig a m)⁻¹ ≤ 4 * ((cd m : ℝ) / N) ^ (a - 1) := by
      have hge := eig_ge ha0 ha1 hm0
      have hpos : 0 < ((cd m : ℝ) / N) ^ (1 - a) / 4 := by positivity
      calc (eig a m)⁻¹ ≤ (((cd m : ℝ) / N) ^ (1 - a) / 4)⁻¹ := inv_anti₀ hpos hge
        _ = 4 * ((cd m : ℝ) / N) ^ (a - 1) := by
          rw [show a - 1 = -(1 - a) by ring, Real.rpow_neg hcN.le]; field_simp
    have hval : 0 < m.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero m).2 hm0)
    have hneg : (-m).val = N - m.val := by rw [ZMod.neg_val, ite_eq_right hm0]
    have hvlt := ZMod.val_lt m
    have hA : (0 : ℝ) ≤ ((m.val : ℝ) / N) ^ (a - 1) := Real.rpow_nonneg (by positivity) _
    have hB : (0 : ℝ) ≤ (((-m).val : ℝ) / N) ^ (a - 1) := Real.rpow_nonneg (by positivity) _
    have h2 : ((cd m : ℝ) / N) ^ (a - 1) ≤
        ((m.val : ℝ) / N) ^ (a - 1) + (((-m).val : ℝ) / N) ^ (a - 1) := by
      unfold cd
      rcases le_total m.val (N - m.val) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h, ← hneg]; linarith
    linarith
  -- Step 2: the two sums agree after `m ↦ -m`.
  have hnegsum : ∑ m ∈ univ.erase (0 : ZMod N), (((-m).val : ℝ) / N) ^ (a - 1) =
      ∑ m ∈ univ.erase (0 : ZMod N), ((m.val : ℝ) / N) ^ (a - 1) := by
    refine Finset.sum_nbij' (fun m ↦ -m) (fun m ↦ -m) ?_ ?_ ?_ ?_ ?_ <;> simp
  -- Step 3: `∑_{m ≠ 0} (val/N)^{a-1} ≤ N / a`.
  have hvalsum : ∑ m ∈ univ.erase (0 : ZMod N), ((m.val : ℝ) / N) ^ (a - 1) ≤ N / a := by
    rw [sum_erase_zero_val (fun n ↦ ((n : ℝ) / N) ^ (a - 1))]
    have hsplit : ∀ s ∈ range (N - 1), (((s + 1 : ℕ) : ℝ) / N) ^ (a - 1) =
        (N : ℝ) ^ (1 - a) * ((s : ℝ) + 1) ^ (a - 1) := by
      intro s _
      push_cast
      rw [Real.div_rpow (by positivity) hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le,
        neg_sub, mul_comm]
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
    have hle := sum_rpow_le ha0 ha1.le (N - 1)
    have hM : ((N - 1 : ℕ) : ℝ) ^ a ≤ (N : ℝ) ^ a :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) ha0.le
    have hS : ∑ s ∈ range (N - 1), ((s : ℝ) + 1) ^ (a - 1) ≤ (N : ℝ) ^ a / a := by
      rw [le_div_iff₀ ha0]; linarith
    calc (N : ℝ) ^ (1 - a) * ∑ s ∈ range (N - 1), ((s : ℝ) + 1) ^ (a - 1)
        ≤ (N : ℝ) ^ (1 - a) * ((N : ℝ) ^ a / a) :=
          mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hNpos.le _)
      _ = N / a := by
          rw [mul_div_assoc', ← Real.rpow_add hNpos]; norm_num
  calc (N : ℝ)⁻¹ * ∑ m ∈ univ.erase (0 : ZMod N), (eig a m)⁻¹
      ≤ (N : ℝ)⁻¹ * ∑ m ∈ univ.erase (0 : ZMod N),
          4 * (((m.val : ℝ) / N) ^ (a - 1) + (((-m).val : ℝ) / N) ^ (a - 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by positivity)
    _ = (N : ℝ)⁻¹ * (8 * ∑ m ∈ univ.erase (0 : ZMod N), ((m.val : ℝ) / N) ^ (a - 1)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hnegsum]; ring
    _ ≤ (N : ℝ)⁻¹ * (8 * (N / a)) := by gcongr
    _ = 8 / a := by field_simp

/-- The energy `v_i - v_0` of the dipole potential is at most `32 / a`. -/
theorem pot_sub_le (ha0 : 0 < a) (ha1 : a < 1) (i : ZMod N) :
    pot a i i - pot a i 0 ≤ 32 / a := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hdiff : pot a i i - pot a i 0 = (N : ℝ)⁻¹ * ∑ m ∈ univ.erase (0 : ZMod N),
      ((wave m i i - wave m 0 i) - (wave m i 0 - wave m 0 0)) / eig a m := by
    unfold pot
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hbound : ∀ m ∈ univ.erase (0 : ZMod N),
      ((wave m i i - wave m 0 i) - (wave m i 0 - wave m 0 0)) / eig a m ≤ 4 * (eig a m)⁻¹ := by
    intro m hm
    have hpos := eig_pos ha0 ha1 (Finset.ne_of_mem_erase hm)
    have h1 := re_char_le_one (m * (i - i))
    have h2 := neg_one_le_re_char (m * (i - 0))
    have h3 := neg_one_le_re_char (m * (0 - i))
    have h4 := re_char_le_one (m * ((0 : ZMod N) - 0))
    rw [div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpos.le) |>.trans_eq (mul_comm _ _)
    simp only [wave]
    linarith
  rw [hdiff]
  calc (N : ℝ)⁻¹ * ∑ m ∈ univ.erase (0 : ZMod N),
        ((wave m i i - wave m 0 i) - (wave m i 0 - wave m 0 0)) / eig a m
      ≤ (N : ℝ)⁻¹ * ∑ m ∈ univ.erase (0 : ZMod N), 4 * (eig a m)⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)
    _ = 4 * ((N : ℝ)⁻¹ * ∑ m ∈ univ.erase (0 : ZMod N), (eig a m)⁻¹) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 4 * (8 / a) := by gcongr; exact sum_inv_eig_le ha0 ha1
    _ = 32 / a := by ring

/-! ### Flows on the labels `0, …, N - 1` -/

/-- A sum over `ℤ/N` is a sum over the representatives `0, …, N - 1`. -/
theorem sum_zmod_eq_sum_range (F : ZMod N → ℝ) : ∑ g : ZMod N, F g = ∑ k ∈ range N, F k := by
  refine Finset.sum_nbij' (fun g ↦ g.val) (fun k ↦ (k : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro g _; exact Finset.mem_range.2 (ZMod.val_lt g)
  · intro k _; exact Finset.mem_univ _
  · intro g _; exact ZMod.natCast_zmod_val g
  · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)
  · intro g _; rw [ZMod.natCast_zmod_val]

omit [NeZero N] in
/-- A symmetric sum over ordered pairs with zero diagonal is twice the sum over `k < j`. -/
theorem sum_pairs_eq_two_mul (F : ℕ → ℕ → ℝ) (hsym : ∀ k j, F k j = F j k)
    (hdiag : ∀ j, F j j = 0) (n : ℕ) :
    ∑ j ∈ range n, ∑ k ∈ range n, F k j = 2 * ∑ j ∈ range n, ∑ k ∈ range j, F k j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j ↦ ∑ k ∈ range (n + 1), F k j),
      Finset.sum_range_succ (fun j ↦ ∑ k ∈ range j, F k j)]
    have h1 : ∑ j ∈ range n, ∑ k ∈ range (n + 1), F k j =
        ∑ j ∈ range n, ∑ k ∈ range n, F k j + ∑ j ∈ range n, F n j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_range_succ _ _
    have h2 : ∑ j ∈ range n, F n j = ∑ k ∈ range n, F k n :=
      Finset.sum_congr rfl fun j _ ↦ hsym n j
    rw [h1, ih, Finset.sum_range_succ (fun k ↦ F k n), hdiag, h2]
    ring

/-- Conductance between labels `k` and `j`. -/
def condN (a : ℝ) (N : ℕ) [NeZero N] (k j : ℕ) : ℝ := cond a ((j : ZMod N) - (k : ZMod N))

/-- The dipole potential at label `j`. -/
def potN (a : ℝ) (N : ℕ) [NeZero N] (i j : ℕ) : ℝ := pot a (i : ZMod N) (j : ZMod N)

/-- The current of the dipole potential along the edge `{k, j}`. -/
def flow (a : ℝ) (N : ℕ) [NeZero N] (i k j : ℕ) : ℝ :=
  condN a N k j * (potN a N i j - potN a N i k)

theorem condN_symm (k j : ℕ) : condN a N k j = condN a N j k := by
  unfold condN
  rw [← neg_sub, cond_neg]

theorem condN_self (j : ℕ) : condN a N j j = 0 := by simp [condN, cond]

/-- The labeled potential solves the Laplace equation for the dipole `δ_i - δ_0`. -/
theorem lapN (ha0 : 0 < a) (ha1 : a < 1) {i : ℕ} (hi : i < N) {j : ℕ} (hj : j < N) :
    ∑ k ∈ range N, condN a N k j * (potN a N i j - potN a N i k) =
      (if j = i then 1 else 0) - (if j = 0 then 1 else 0) := by
  have h := lap_pot (fun m hm ↦ (eig_pos ha0 ha1 hm).ne') (i : ZMod N) (j : ZMod N)
  unfold lap at h
  rw [sum_zmod_eq_sum_range] at h
  have hji : ((j : ZMod N) = (i : ZMod N)) ↔ j = i := by
    constructor
    · intro h'
      have := congrArg ZMod.val h'
      rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hi] at this
    · rintro rfl; rfl
  have hj0 : ((j : ZMod N) = 0) ↔ j = 0 := by
    constructor
    · intro h'
      have := congrArg ZMod.val h'
      rwa [ZMod.val_natCast_of_lt hj, ZMod.val_zero] at this
    · rintro rfl; simp
  simp only [condN, potN]
  rw [h]
  simp only [hji, hj0]

/-- The current is a unit flow from `0` to `i`: `∑_{k<j} θ_{kj} (x_j - x_k) = x_i - x_0`. -/
theorem flow_sum (ha0 : 0 < a) (ha1 : a < 1) {i : ℕ} (hi : i < N) (x : ℕ → ℝ) :
    ∑ j ∈ range N, ∑ k ∈ range j, flow a N i k j * (x j - x k) = x i - x 0 := by
  set F : ℕ → ℕ → ℝ := fun k j ↦ flow a N i k j * (x j - x k) with hF
  have hsym : ∀ k j, F k j = F j k := by
    intro k j; simp only [F, flow, condN_symm k j]; ring
  have hdiag : ∀ j, F j j = 0 := by intro j; simp [F, flow]
  have h2 := sum_pairs_eq_two_mul F hsym hdiag N
  set L : ℕ → ℝ := fun j ↦ ∑ k ∈ range N, condN a N k j * (potN a N i j - potN a N i k)
  have hA : ∑ j ∈ range N, ∑ k ∈ range N, F k j = ∑ j ∈ range N, x j * L j -
      ∑ j ∈ range N, ∑ k ∈ range N, condN a N k j * (potN a N i j - potN a N i k) * x k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [L]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [F, flow]
    ring
  have hB : ∑ j ∈ range N, ∑ k ∈ range N, condN a N k j * (potN a N i j - potN a N i k) * x k =
      -∑ j ∈ range N, x j * L j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [L]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [condN_symm]
    ring
  have hL : ∑ j ∈ range N, x j * L j = x i - x 0 := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [show L j = _ from lapN ha0 ha1 hi (Finset.mem_range.1 hj)]]
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_range, hi, ite_true, show 0 < N from lt_of_le_of_lt (Nat.zero_le i) hi]
  rw [hA, hB, hL] at h2
  linarith

/-- The flow energy `∑_{k<j} θ_{kj}² d_N(k,j)^{2-a}` equals `v_i - v_0`. -/
theorem flow_energy (ha0 : 0 < a) (ha1 : a < 1) {i : ℕ} (hi : i < N) :
    ∑ j ∈ range N, ∑ k ∈ range j,
      flow a N i k j ^ 2 * ((min (j - k) (N - (j - k)) : ℕ) : ℝ) ^ (2 - a) =
      potN a N i i - potN a N i 0 := by
  rw [← flow_sum ha0 ha1 hi (potN a N i)]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hj' := Finset.mem_range.1 hj
  have hk' := Finset.mem_range.1 hk
  have hcast : ((j : ZMod N) - k) = ((j - k : ℕ) : ZMod N) := by rw [Nat.cast_sub hk'.le]
  have hval : ((j - k : ℕ) : ZMod N).val = j - k := ZMod.val_natCast_of_lt (by omega)
  have hne : ((j - k : ℕ) : ZMod N) ≠ 0 := by rw [← ZMod.val_ne_zero, hval]; omega
  have hcd : cd ((j - k : ℕ) : ZMod N) = min (j - k) (N - (j - k)) := by simp only [cd, hval]
  set d : ℝ := ((min (j - k) (N - (j - k)) : ℕ) : ℝ) with hd
  have hdpos : 0 < d := by
    rw [hd]; exact_mod_cast (show 0 < min (j - k) (N - (j - k)) by omega)
  have hc : condN a N k j = d ^ (a - 2) := by
    simp only [condN, hcast, cond, hne, hcd, hd, ite_false]
  have hdd : d ^ (a - 2) * d ^ (2 - a) = 1 := by
    rw [← Real.rpow_add hdpos]; norm_num
  simp only [flow, hc]
  calc (d ^ (a - 2) * (potN a N i j - potN a N i k)) ^ 2 * d ^ (2 - a)
      = d ^ (a - 2) * (potN a N i j - potN a N i k) * (potN a N i j - potN a N i k) *
          (d ^ (a - 2) * d ^ (2 - a)) := by ring
    _ = _ := by rw [hdd, mul_one]

end Network

/-- The unit flow of `Network`, with its explicit energy bound `32 / a`. -/
theorem exists_unit_flow_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 2 ≤ N) {i : ℕ}
    (hi : i < N) :
    ∃ θ : ℕ → ℕ → ℝ,
      (∀ x : ℕ → ℝ,
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, θ k j * (x j - x k) = x i - x 0) ∧
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j,
        θ k j ^ 2 * (arcLen N k j : ℝ) ^ (2 - a) ≤ 32 / a := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨Network.flow a N i, Network.flow_sum ha0 ha1 hi, ?_⟩
  simp only [arcLen]
  rw [Network.flow_energy ha0 ha1 hi]
  simpa [Network.potN] using Network.pot_sub_le ha0 ha1 (i : ZMod N)

/-- **Network bound** (`lem:network`). There is `D_a < ∞` such that, for every `N ≥ 2` and label
`i < N`, some unit flow `θ` from `0` to `i` on the complete graph of labels has energy
`∑_{k<j} θ_{kj}² d_N(k, j)^{2-a} ≤ D_a`. -/
theorem exists_unit_flow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 2 ≤ N → ∀ i < N, ∃ θ : ℕ → ℕ → ℝ,
      (∀ x : ℕ → ℝ, ∑ j ∈ range N, ∑ k ∈ range j, θ k j * (x j - x k) = x i - x 0) ∧
      ∑ j ∈ range N, ∑ k ∈ range j,
        θ k j ^ 2 * (arcLen N k j : ℝ) ^ (2 - a) ≤ D := by
  exact ⟨32 / a, by positivity, fun _ hN _ hi ↦ exists_unit_flow_le ha0 ha1 hN hi⟩

end

end Peapods.NegativeRiesz
