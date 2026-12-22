module

public import StatMech.CFT.VacuumRings
public import StatMech.Potts.PairFusion
import Mathlib.Tactic.FinCases

/-!
# Two equal spins fuse to the opposite spin

Uniform open circuits in square shells fix the first charged coefficient of the
four-spin function on the collision ray. Compare the close pair with one spin at the
origin, against two distant spins and against one. Exchanging the distant spins changes
the product of the two correlations by a factor close to one. The two mixed terms are
three-point functions. The scales are separated first, then the box grows, the mesh is
refined, and the pair contracts.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState

namespace SpinRay
open SquareBox SpinExhaustion Increasing PairFusion Reveal

variable {δ ρ : ℝ} {N : ℕ}

/-- At a fine mesh a fixed ratio of rescaled radii holds in all large boxes. -/
theorem eventually_discs (N J : ℕ) (hρ : 0 < ρ) {p q : ℕ} {x : Fin p → ℂ} {y : Fin q → ℂ}
    (hx : ∀ i, ‖x i‖ < ρ) (hy : ∀ i, 4^(J+1) * ρ < ‖y i‖) :
    ∀ᶠ k in atTop, ∃ n : ℕ, N ≤ n ∧ ∀ᶠ r in atTop, 4^J * n ≤ r ∧
      (∀ i, site k r (x i) ∈ disc n r) ∧
      ∀ i, site k r (y i) ∉ disc ((4^J * n : ℕ) : ℝ) r := by
  have hs (t : ℂ) := (squareSnap_tendsto t).norm
  have hK : Tendsto (fun k : ℕ ↦ ρ * (k + 1 : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hρ
  filter_upwards [eventually_all.mpr fun i ↦ (hs (x i)).eventually (gt_mem_nhds (hx i)),
    eventually_all.mpr fun i ↦ (hs (y i)).eventually (lt_mem_nhds (hy i)),
    hK.eventually_ge_atTop (N : ℝ), hK.eventually_ge_atTop 1] with k kx ky kN k1
  have hk : 0 < (k + 1 : ℝ) := by positivity
  let n := ⌈ρ * (k + 1 : ℝ)⌉₊
  have hn : ρ * (k + 1 : ℝ) ≤ n := Nat.le_ceil _
  have hn' : (n : ℝ) ≤ 2 * (ρ * (k + 1 : ℝ)) := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans k1)
    linarith
  refine ⟨n, by exact_mod_cast kN.trans hn, ?_⟩
  filter_upwards [eventually_ge_atTop (4^J * n),
    eventually_all.mpr fun i ↦ eventually_mem (cell k (x i)),
    eventually_all.mpr fun i ↦ eventually_mem (cell k (y i))] with r hr bx hby
  refine ⟨hr, fun i ↦ (VacuumRings.site_disc (bx i) _).mpr (lt_of_lt_of_le ?_ hn),
    fun i h ↦ ((VacuumRings.site_disc (hby i) _).mp h).not_ge ?_⟩
  · rw [mul_comm ρ]
    exact mul_lt_mul_of_pos_left (kx i) hk
  have h₁ := mul_le_mul_of_nonneg_left hn' (show (0 : ℝ) ≤ 4^J by positivity)
  have h₂ := mul_lt_mul_of_pos_left (ky i) hk
  have h₃ : 0 < (4 : ℝ)^J * (ρ * (k + 1 : ℝ)) := by positivity
  push_cast
  rw [pow_succ (4 : ℝ) J] at h₂
  linarith

theorem factors_tendsto (hd : 0 < δ) (hd1 : δ ≤ 1) :
    Tendsto (ringLower δ) atTop (𝓝 1) ∧ Tendsto (ringUpper δ) atTop (𝓝 1) ∧
      ∀ᶠ j in atTop, (1-δ)^j * ringCost δ^2 ≤ 1 := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hd1) (sub_lt_self 1 hd)
  have hc := hp.mul_const (ringCost δ^2)
  rw [zero_mul] at hc
  refine ⟨?_, ?_, (hc.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ h.le⟩
  · have h := (hc.const_sub 1).mul ((hp.const_sub 1).pow 3)
    rw [sub_zero, one_pow, mul_one] at h
    exact h
  have h := hc.const_add 1
  rw [add_zero] at h
  exact h

section Events
variable (M : SpinMesh) {a b c d e f : ℂ}

theorem balanced_four : M.balanced (fourWord 0) ![c,d,a,b] = fun A ↦
    (M.linked a c A ∧ M.linked b d A) ∨ (M.linked a d A ∧ M.linked b c A) := by
  have hs (x y : ℂ) (A : Finset M.E) : M.linked x y A ↔ M.linked y x A := eq_comm
  refine (M.four ![c,d,a,b]).trans (funext fun A ↦ propext ?_)
  exact or_congr (and_congr (hs c a A) (hs d b A))
    ((and_congr (hs c b A) (hs d a A)).trans and_comm)

theorem balanced_near : M.balanced (fun _ ↦ true) ![a,b,f] =
    fun A ↦ M.linked a f A ∧ M.linked b f A := by
  refine (M.triple true ![a,b,f]).trans (funext fun A ↦ propext ?_)
  exact ⟨fun h ↦ ⟨h.2, Eq.trans (Eq.symm h.1) h.2⟩, fun h ↦ ⟨Eq.trans h.1 (Eq.symm h.2), h.1⟩⟩

end Events

section Moments
open Classical in
/-- Each neutral moment is a probability under the lattice law times the field factors. -/
private theorem moments (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (k r : ℕ) (a b c d e f : ℂ) :
    (((mesh t ht k r).moment 4 (fourWord 0) ![c,d,a,b]).re =
      t k ^ 4 * event (squareFK r) (fun A ↦
        ((net r).Linked A (site k r a) (site k r c) ∧ (net r).Linked A (site k r b) (site k r d)) ∨
          ((net r).Linked A (site k r a) (site k r d) ∧
            (net r).Linked A (site k r b) (site k r c)))) ∧
    (((mesh t ht k r).moment 2 ![true,false] ![e,f]).re =
      t k ^ 2 * event (squareFK r) (fun A ↦ (net r).Linked A (site k r e) (site k r f))) ∧
    (((mesh t ht k r).moment 3 (fun _ ↦ true) ![a,b,f]).re =
      t k ^ 3 * event (squareFK r) (fun A ↦
        (net r).Linked A (site k r a) (site k r f) ∧
          (net r).Linked A (site k r b) (site k r f))) ∧
    (((mesh t ht k r).moment 3 (fun _ ↦ true) ![e,c,d]).re =
      t k ^ 3 * event (squareFK r) (fun A ↦
        (net r).Linked A (site k r e) (site k r c) ∧
          (net r).Linked A (site k r e) (site k r d))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SpinMesh.moment_eq, Complex.ofReal_re, balanced_four]
    rfl
  · rw [SpinMesh.moment_eq, Complex.ofReal_re, SpinMesh.pair _ ![true,false] ![e,f] (by decide)]
    rfl
  · rw [SpinMesh.moment_eq, Complex.ofReal_re, balanced_near]
    rfl
  rw [SpinMesh.moment_eq, Complex.ofReal_re, SpinMesh.triple _ true ![e,c,d]]
  rfl

private theorem combine {s q q' p₁ p₂ p₃ p₄ : ℝ} (hs : 0 ≤ s)
    (h : q * (p₁ * p₂) ≤ q' * (p₃ * p₄)) (i i' l l' : ℕ) (hi : i + i' = 6) (hl : l + l' = 6) :
    q * ((s ^ i * p₁) * (s ^ i' * p₂)) ≤ q' * ((s ^ l * p₃) * (s ^ l' * p₄)) := by
  have g := mul_le_mul_of_nonneg_left h (pow_nonneg hs 6)
  calc
    _ = s ^ (i + i') * (q * (p₁ * p₂)) := by ring
    _ ≤ s ^ (l + l') * (q' * (p₃ * p₄)) := by rw [hi, hl]; exact g
    _ = _ := by ring

end Moments

/-- The finite exchange at fixed mesh in all large boxes, in terms of spin moments. The
close spins are at `a`, `b` and `e`, the distant ones at `c`, `d` and `f`. -/
theorem finite_exchange (h : ∀ᶠ m in atTop, FreeRings δ N m) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (j : ℕ) (hj : (1-δ)^j * ringCost δ^2 ≤ 1) (hρ : 0 < ρ) {a b c d e f : ℂ}
    (hx : ∀ i, ‖![a,b,e] i‖ < ρ) (hy : ∀ i, 4^(j+3) * ρ < ‖![c,d,f] i‖)
    (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) :
    ∀ᶠ k in atTop, ∀ᶠ r in atTop,
      ringLower δ j * (((mesh t ht k r).moment 4 (fourWord 0) ![c,d,a,b]).re *
          ((mesh t ht k r).moment 2 ![true,false] ![e,f]).re) ≤
        ringUpper δ j * (((mesh t ht k r).moment 3 (fun _ ↦ true) ![a,b,f]).re *
          ((mesh t ht k r).moment 3 (fun _ ↦ true) ![e,c,d]).re) ∧
      ringLower δ j * (((mesh t ht k r).moment 3 (fun _ ↦ true) ![a,b,f]).re *
          ((mesh t ht k r).moment 3 (fun _ ↦ true) ![e,c,d]).re) ≤
        ringUpper δ j * (((mesh t ht k r).moment 4 (fourWord 0) ![c,d,a,b]).re *
          ((mesh t ht k r).moment 2 ![true,false] ![e,f]).re) := by
  filter_upwards [eventually_discs (max N 12) (j+2) hρ hx hy] with k ⟨n, hn, hr⟩
  filter_upwards [h, hr] with r hf ⟨hm, hin, hout⟩
  obtain ⟨m₁, m₂⟩ := hf.pair_exchange (j := j) (a := site k r a) (b := site k r b)
    (c := site k r c) (d := site k r d) (e := site k r e) (f := site k r f)
    hd hd1 hj ((le_max_left _ _).trans hn)
    ((le_max_right _ _).trans hn) hm (hin 0) (hin 1) (hin 2) (hout 0) (hout 1) (hout 2)
  obtain ⟨v₄, v₂, v₃, v₃'⟩ := moments t ht k r a b c d e f
  rw [v₄, v₂, v₃, v₃']
  exact ⟨combine (ht k).le m₁ 4 2 3 3 rfl rfl, combine (ht k).le m₂ 3 3 4 2 rfl rfl⟩

/-- The limits keep the exchange. The pair and triple functions are explicit. -/
theorem exchange (A : ArmInput) (h : ∀ᶠ m in atTop, FreeRings δ N m) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (j : ℕ) (hj : (1-δ)^j * ringCost δ^2 ≤ 1) (hρ : 0 < ρ) {a b c d e f : ℂ}
    (hx : ∀ i, ‖![a,b,e] i‖ < ρ) (hy : ∀ i, 4^(j+3) * ρ < ‖![c,d,f] i‖)
    (h₄ : Function.Injective ![c,d,a,b]) (h₂ : Function.Injective ![e,f])
    (h₃ : Function.Injective ![a,b,f]) (h₃' : Function.Injective ![e,c,d]) :
    ringLower δ j * ((A.F 4 (fourWord 0) ![c,d,a,b]).re * ‖e - f‖ ^ ((-4 : ℝ) / 15)) ≤
        ringUpper δ j * ((A.K * threeFactor ![a,b,f]) * (A.K * threeFactor ![e,c,d])) ∧
      ringLower δ j * ((A.K * threeFactor ![a,b,f]) * (A.K * threeFactor ![e,c,d])) ≤
        ringUpper δ j * ((A.F 4 (fourWord 0) ![c,d,a,b]).re * ‖e - f‖ ^ ((-4 : ℝ) / 15)) := by
  have L := A.paper_limit
  have re {f : ℕ → ℂ} {b : ℂ} (hf : Tendsto f atTop (𝓝 b)) :
      Tendsto (fun i ↦ (f i).re) atTop (𝓝 b.re) := (Complex.continuous_re.tendsto _).comp hf
  have l₄ := (re (L.mesh (fourWord 0) _ h₄)).mul (re (L.mesh ![true,false] _ h₂))
  have l₃ := (re (L.mesh (fun _ ↦ true) _ h₃)).mul (re (L.mesh (fun _ ↦ true) _ h₃'))
  rw [A.base.two _ _ h₂] at l₄
  rw [A.triple _ h₃, A.triple _ h₃', Complex.ofReal_re, Complex.ofReal_re] at l₃
  have fin := finite_exchange h hd hd1 j hj hρ hx hy A.paperScale A.paperScale_pos
  have vol := (L.volume (fourWord 0) _ h₄).and ((L.volume ![true,false] _ h₂).and
    ((L.volume (fun _ ↦ true) _ h₃).and (L.volume (fun _ ↦ true) _ h₃')))
  have r₁ := le_of_tendsto_of_tendsto (l₄.const_mul (ringLower δ j))
    (l₃.const_mul (ringUpper δ j)) ((fin.and vol).mono fun k ⟨hk, v₄, v₂, v₃, v₃'⟩ ↦
      le_of_tendsto_of_tendsto (((re v₄).mul (re v₂)).const_mul _)
        (((re v₃).mul (re v₃')).const_mul _) (hk.mono fun _ h ↦ h.1))
  have r₂ := le_of_tendsto_of_tendsto (l₃.const_mul (ringLower δ j))
    (l₄.const_mul (ringUpper δ j)) ((fin.and vol).mono fun k ⟨hk, v₄, v₂, v₃, v₃'⟩ ↦
      le_of_tendsto_of_tendsto (((re v₃).mul (re v₃')).const_mul _)
        (((re v₄).mul (re v₂)).const_mul _) (hk.mono fun _ h ↦ h.2))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.true_eq_false, ↓reduceIte,
    Complex.ofReal_re] at r₁ r₂
  exact ⟨r₁, r₂⟩

/-- Move the collision point 2 of the slice to the origin. -/
theorem slice_value (A : ArmInput) {u : ℂ} (h₀ : u ≠ 0) (h₁ : u ≠ 1) (h₂ : u ≠ 2) :
    Function.Injective ![-2,-1,-u,u/(1-u)] ∧
      A.F 4 (fourWord 0) (fourSlice u) = A.F 4 (fourWord 0) ![-2,-1,-u,u/(1-u)] := by
  let q : Fin 4 → ℂ := ![-2,-1,-u,u/(1-u)]
  let m : Mobius := ⟨1, 2, 0, 1, by simp⟩
  have hd : 1 - u ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hm : m.apply ∘ q = fourSlice u := by
    funext i
    fin_cases i <;> simp [m, q, Mobius.apply, Mobius.denom, fourSlice]
    · norm_num
    · ring
    field_simp
    ring
  have hq : Function.Injective q :=
    Function.Injective.of_comp (f := m.apply) (hm ▸ fourSlice_injective h₀ h₁ h₂)
  have hc := A.covariant (fourWord 0) q hq m (fun i ↦ by simp [m, Mobius.denom])
  have hj (i : Fin 4) : m.jac (q i) = 1 := by simp [m, Mobius.jac, Mobius.denom]
  simp only [hj, Real.one_rpow, Finset.prod_const_one, Complex.ofReal_one, one_mul] at hc
  exact ⟨hq, by rw [← hc, hm]⟩

/-- The common factor of the slice, which tends to 2. -/
def shape (u : ℂ) : ℝ := ‖2 - u‖ / ‖1 - u‖

/-- The product of the two three-point functions along the slice. -/
def split (K : ℝ) (u : ℂ) : ℝ :=
  (K * threeFactor ![-u,u/(1-u),1]) * (K * threeFactor ![0,-2,-1])

/-- For a fixed number of shells the slice agrees with the split product near zero. -/
theorem slice_exchange (A : ArmInput) (h : ∀ᶠ m in atTop, FreeRings δ N m) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (j : ℕ) (hj : (1-δ)^j * ringCost δ^2 ≤ 1) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      ringLower δ j * (A.F 4 (fourWord 0) (fourSlice u)).re ≤ ringUpper δ j * split A.K u ∧
        ringLower δ j * split A.K u ≤ ringUpper δ j * (A.F 4 (fourWord 0) (fourSlice u)).re := by
  let ρ : ℝ := (2 * 4^(j+3))⁻¹
  have hρ : 0 < ρ := by positivity
  have hs : 4^(j+3) * ρ = 1 / 2 := by simp only [ρ]; field_simp
  have small : ∀ᶠ u in 𝓝 (0 : ℂ), u ≠ 1 ∧ u ≠ 2 ∧ ‖-u‖ < ρ ∧ ‖u / (1 - u)‖ < ρ ∧
      ‖-u‖ < 1 ∧ ‖u / (1 - u)‖ < 1 := by
    have c₁ : ContinuousAt (fun u : ℂ ↦ ‖-u‖) 0 := by fun_prop
    have c₂ : ContinuousAt (fun u : ℂ ↦ ‖u / (1 - u)‖) 0 := by fun_prop (disch := norm_num)
    exact (eventually_ne_nhds zero_ne_one).and ((eventually_ne_nhds (by norm_num)).and
      ((c₁.eventually_lt_const (by simpa using hρ)).and
        ((c₂.eventually_lt_const (by simpa using hρ)).and
          ((c₁.eventually_lt_const (by simp)).and (c₂.eventually_lt_const (by simp))))))
  filter_upwards [self_mem_nhdsWithin, small.filter_mono nhdsWithin_le_nhds]
    with u h₀ ⟨h₁, h₂, ha, hb, ha', hb'⟩
  obtain ⟨hi, hF⟩ := slice_value A h₀ h₁ h₂
  have hab : -u ≠ u / (1 - u) := hi.ne (show (2 : Fin 4) ≠ 3 by decide)
  have ne {z : ℂ} (hz : ‖z‖ < 1) : z ≠ 1 := by rintro rfl; simp at hz
  have hx : ∀ i, ‖![-u, u/(1-u), 0] i‖ < ρ := by
    intro i; fin_cases i
    exacts [ha, hb, by simpa using hρ]
  have hy : ∀ i, 4^(j+3) * ρ < ‖![-2, -1, (1 : ℂ)] i‖ := by
    rw [hs]
    intro i; fin_cases i <;> norm_num
  have h₃ : Function.Injective ![-u, u/(1-u), 1] := by
    intro i k; fin_cases i <;> fin_cases k <;>
      simp [hab, hab.symm, ne ha', ne hb', (ne ha').symm, (ne hb').symm]
  have h₃' : Function.Injective ![0, -2, (-1 : ℂ)] := by
    intro i k; fin_cases i <;> fin_cases k <;> norm_num
  have e := exchange A h hd hd1 j hj hρ hx hy hi
    (Matrix.injective_pair_iff_ne.mpr zero_ne_one) h₃ h₃'
  rw [← hF, show ‖(0 : ℂ) - 1‖ = 1 by simp, Real.one_rpow, mul_one] at e
  exact e

/-- The split product along the slice, with its power of the distance removed. -/
def regular (u : ℂ) : ℝ :=
  (shape u * ‖-u - 1‖ * ‖u / (1 - u) - 1‖) ^ ((-2 : ℝ) / 15) * 2 ^ ((-2 : ℝ) / 15) /
    shape u ^ ((-4 : ℝ) / 15)

theorem regular_tendsto : Tendsto regular (𝓝 0) (𝓝 1) := by
  have h₁ : ContinuousAt shape 0 := by
    unfold shape
    fun_prop (disch := norm_num)
  have h₂ : shape 0 = 2 := by norm_num [shape]
  have h₃ : ContinuousAt (fun u : ℂ ↦ shape u * ‖-u - 1‖ * ‖u / (1 - u) - 1‖) 0 := by
    refine (h₁.mul (by fun_prop)).mul ?_
    fun_prop (disch := norm_num)
  have hc : ContinuousAt regular 0 := by
    refine ((h₃.rpow_const (Or.inl ?_)).mul_const _).div (h₁.rpow_const (Or.inl ?_)) ?_
    · norm_num [h₂]
    · norm_num [h₂]
    rw [h₂]
    positivity
  have hv : regular 0 = 1 := by
    have h : (2 : ℝ) ^ ((-2 : ℝ) / 15) * 2 ^ ((-2 : ℝ) / 15) = 2 ^ ((-4 : ℝ) / 15) := by
      rw [← Real.rpow_add two_pos]
      norm_num
    have hu : shape 0 * ‖-(0 : ℂ) - 1‖ * ‖(0 : ℂ) / (1 - 0) - 1‖ = 2 := by norm_num [h₂]
    rw [regular, hu, h₂, h]
    exact div_self (by positivity)
  simpa [ContinuousAt, hv] using hc

theorem factor_slice {u : ℂ} (h₁ : u ≠ 1) :
    FourCharts.primary.factor (fourSlice u) = ↑(shape u ^ ((-4 : ℝ) / 15)) := by
  have hd : 1 - u ≠ 0 := sub_ne_zero.mpr h₁.symm
  have h : ‖(0 - (2 - u)) * (1 - (2 - u) / (1 - u))‖ = shape u := by
    rw [show 1 - (2 - u) / (1 - u) = -(1 - u)⁻¹ by field_simp; ring, norm_mul, norm_neg,
      norm_inv, zero_sub, norm_neg, shape, div_eq_mul_inv]
  change (↑(‖(0 - (2 - u)) * (1 - (2 - u) / (1 - u))‖ ^ ((-4 : ℝ) / 15)) : ℂ) = _
  rw [h]

/-- On the root cover the pole of the split product is of order two. -/
theorem split_root (K : ℝ) {t : ℝ} (ht : 0 < t) (h₁ : (t : ℂ)^15 ≠ 1) :
    t^2 * (split K ((t : ℂ)^15) / shape ((t : ℂ)^15) ^ ((-4 : ℝ) / 15)) =
      K^2 * regular ((t : ℂ)^15) := by
  set u := (t : ℂ)^15 with hu
  have hd : 1 - u ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hn : ‖u‖ = t^15 := by rw [hu, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hs : 0 ≤ shape u := by unfold shape; positivity
  have hab : ‖-u - u / (1 - u)‖ = ‖u‖ * shape u := by
    rw [show -u - u / (1 - u) = -(u * ((2 - u) / (1 - u))) by field_simp; ring, norm_neg,
      norm_mul, norm_div, shape]
  have f₁ : threeFactor ![-u,u/(1-u),1] =
      ‖u‖ ^ ((-2 : ℝ) / 15) *
        (shape u * ‖-u - 1‖ * ‖u / (1 - u) - 1‖) ^ ((-2 : ℝ) / 15) := by
    change (‖-u - u / (1 - u)‖ * ‖-u - 1‖ * ‖u / (1 - u) - 1‖) ^ ((-2 : ℝ) / 15) = _
    rw [hab, ← Real.mul_rpow (norm_nonneg _) (by positivity)]
    congr 1
    ring
  have f₂ : threeFactor ![0,-2,-1] = 2 ^ ((-2 : ℝ) / 15) := by
    change (‖(0 : ℂ) - -2‖ * ‖(0 : ℂ) - -1‖ * ‖(-2 : ℂ) - -1‖) ^ ((-2 : ℝ) / 15) = _
    norm_num
  have hp : t^2 * ‖u‖ ^ ((-2 : ℝ) / 15) = 1 := by
    rw [hn, ← Real.rpow_natCast_mul ht.le, ← Real.rpow_natCast, ← Real.rpow_add ht]
    norm_num
  rw [split, f₁, f₂, regular]
  linear_combination (K^2 * ((shape u * ‖-u - 1‖ * ‖u / (1 - u) - 1‖) ^ ((-2 : ℝ) / 15) *
    2 ^ ((-2 : ℝ) / 15) / shape u ^ ((-4 : ℝ) / 15))) * hp

/-- A function squeezed by another up to factors close to one has the same limit. -/
theorem tendsto_of_factors {ι : Type*} {l : Filter ι} {x y : ι → ℝ} {p q : ℕ → ℝ} {B : ℝ}
    (hp : Tendsto p atTop (𝓝 1)) (hq : Tendsto q atTop (𝓝 1)) (hy : Tendsto y l (𝓝 B))
    (h : ∀ᶠ j in atTop, ∀ᶠ i in l, p j * x i ≤ q j * y i ∧ p j * y i ≤ q j * x i) :
    Tendsto x l (𝓝 B) := by
  have hpq : Tendsto (fun j ↦ p j / q j * B) atTop (𝓝 B) := by
    simpa using (hp.div hq one_ne_zero).mul_const B
  have hqp : Tendsto (fun j ↦ q j / p j * B) atTop (𝓝 B) := by
    simpa using (hq.div hp one_ne_zero).mul_const B
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨j, hj, hc, hq₀⟩ :=
      ((hpq.eventually (lt_mem_nhds hb)).and (h.and (hq.eventually (lt_mem_nhds one_pos)))).exists
    filter_upwards [hc, (hy.const_mul (p j / q j)).eventually (lt_mem_nhds hj)] with i hi hb
    refine hb.trans_le ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hq₀, mul_comm (x i)]
    exact hi.2
  obtain ⟨j, hj, hc, hp₀⟩ :=
    ((hqp.eventually (gt_mem_nhds hb)).and (h.and (hp.eventually (lt_mem_nhds one_pos)))).exists
  filter_upwards [hc, (hy.const_mul (q j / p j)).eventually (gt_mem_nhds hj)] with i hi hb
  refine lt_of_le_of_lt ?_ hb
  rw [div_mul_eq_mul_div, le_div_iff₀ hp₀, mul_comm (x i)]
  exact hi.1

end SpinRay

open SpinRay SquareBox Increasing in
/-- Uniform rings fix the first charged coefficient on the collision ray. Two equal spins
fuse to the opposite spin with the three-point constant. -/
theorem SquareBox.ArmInput.spinRay_of_rings (A : ArmInput) (h : UniformRings) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 2 * fourReduced A.F 0 ((t : ℂ) ^ 15)) (𝓝[>] 0)
      (𝓝 ((A.K : ℂ) ^ 2)) := by
  obtain ⟨N, δ, hδ, hr⟩ := h
  let d := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hr' : ∀ᶠ m in atTop, FreeRings d N m :=
    hr.mono fun _ hf n hn hm ↦ (min_le_left _ _).trans (hf n hn hm)
  have root : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 15) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 0).pow 15).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
  have ne (z : ℂ) (hz : (0 : ℂ) ≠ z) : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ)^15 ≠ z :=
    root.eventually ((eventually_ne_nhds hz).filter_mono nhdsWithin_le_nhds)
  let x (t : ℝ) : ℝ := t^2 * ((A.F 4 (fourWord 0) (fourSlice ((t : ℂ)^15))).re /
    shape ((t : ℂ)^15) ^ ((-4 : ℝ) / 15))
  let y (t : ℝ) : ℝ := t^2 * (split A.K ((t : ℂ)^15) / shape ((t : ℂ)^15) ^ ((-4 : ℝ) / 15))
  have hy : Tendsto y (𝓝[>] 0) (𝓝 (A.K^2)) := by
    have h := ((regular_tendsto.mono_left nhdsWithin_le_nhds).comp root).const_mul (A.K^2)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ne 1 zero_ne_one] with t ht h₁
    exact (split_root A.K ht h₁).symm
  obtain ⟨hp, hq, hj⟩ := factors_tendsto hd hd1
  have hx : Tendsto x (𝓝[>] 0) (𝓝 (A.K^2)) := by
    refine tendsto_of_factors hp hq hy (hj.mono fun j hj ↦ ?_)
    filter_upwards [root.eventually (slice_exchange A hr' hd hd1 j hj)] with t ht
    have hs : 0 ≤ t^2 / shape ((t : ℂ)^15) ^ ((-4 : ℝ) / 15) :=
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by unfold shape; positivity) _)
    have g₁ := mul_le_mul_of_nonneg_left ht.1 hs
    have g₂ := mul_le_mul_of_nonneg_left ht.2 hs
    exact ⟨(le_of_eq (by simp only [x]; ring)).trans (g₁.trans (le_of_eq (by simp only [y]; ring))),
      (le_of_eq (by simp only [y]; ring)).trans (g₂.trans (le_of_eq (by simp only [x]; ring)))⟩
  obtain ⟨M, hM⟩ := A.finite
  have hc := (Complex.continuous_ofReal.tendsto (A.K^2)).comp hx
  rw [Complex.ofReal_pow] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ne 1 zero_ne_one, ne 2 (by norm_num)] with t ht h₁ h₂
  have hi := fourSlice_injective (pow_ne_zero 15 (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))) h₁ h₂
  have hreal := hM.real (fourWord 0) hi
  rw [Function.comp_apply, fourReduced, factor_slice h₁]
  simp only [x, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
  rw [hreal]

end StatMech.ThreeState
