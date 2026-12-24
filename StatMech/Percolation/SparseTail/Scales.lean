module

public import StatMech.Percolation.PowersOfTwo.ScaleSelection
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The choice of the scale

Let `g` be nondecreasing with `g i ≥ c √i` and `g (i + 1) ≤ g i + A` for large `i`. For a large `r`
let `r'` be the next index with `g r' ≥ g r + B log r'`. The size `lowerSize r` is about `exp (g r)`
divided by a power of `r`, and `upperSize r` is `r^8 exp (g r)`. The cluster sizes between them lie
below `lowerSize r'`. So the probabilities `ρ r` that the size of the cluster of `0` lies in these
ranges, along the sequence `r, r', …`, have a sum of at most `1`.

On the other hand, `log (log (log (g r'))) - log (log (log (g r)))` is at most a constant times
`1 / (√r digits r)`, where `digits r` is of order `log (log r)`. These differences have an infinite
sum. So `ρ r ≤ κ / (√r digits r)` for arbitrarily large `r`, for every `κ > 0`.

* `TailScales.exists_next`: the next index.
* `TailScales.exists_potential_le`: the differences of `log (log (log g))`.
* `TailScales.frequently_scale`: the choice of the scale.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange
namespace StatMech.Excess.TailScales

variable {g : ℕ → ℝ} {c A B κ : ℝ} {r r' : ℕ} {K : ℕ → ℝ≥0}

/-! ### Logarithms -/

theorem eventually_log_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε * x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hε, eventually_ge_atTop 0] with x h hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg hx] at h
  exact (le_abs_self _).trans h

theorem tendsto_sqrt_natCast : Tendsto (fun r : ℕ ↦ √(r : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_log_le_sqrt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, Real.log r ≤ ε * √r := by
  filter_upwards [tendsto_sqrt_natCast.eventually (eventually_log_le (half_pos hε))] with r h
  rw [Real.log_sqrt (Nat.cast_nonneg r)] at h
  linarith

theorem log_sub_log_le {u u' : ℝ} (hu : 0 < u) (h : u ≤ u') :
    Real.log u' - Real.log u ≤ (u' - u) / u := by
  have hu' : 0 < u' := hu.trans_le h
  rw [← Real.log_div hu'.ne' hu.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp

/-! ### The number of short digits -/

/-- The number of short digits. It is of order `log (log r)`. -/
def digits (r : ℕ) : ℕ := 4 * (Nat.log 2 (Nat.log 2 r) + 1)

theorem digits_pos (r : ℕ) : 0 < digits r := by
  unfold digits
  omega

theorem log_le_two_pow (hr : 2 ≤ r) : Real.log r ≤ 2 ^ (Nat.log 2 (Nat.log 2 r) + 1) := by
  have h₁ := Nat.lt_pow_succ_log_self one_lt_two r
  have h₂ := Nat.lt_pow_succ_log_self one_lt_two (Nat.log 2 r)
  have h₃ : (r : ℝ) ≤ 2 ^ (Nat.log 2 r + 1) := by exact_mod_cast h₁.le
  have h₄ : ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 2 ^ (Nat.log 2 (Nat.log 2 r) + 1) := by
    exact_mod_cast h₂
  have h₅ := Real.log_le_log (Nat.cast_pos.mpr (by omega)) h₃
  rw [Real.log_pow] at h₅
  have h₆ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h₇ := mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 r + 1))
  linarith

theorem sq_log_le (hr : 2 ≤ r) : Real.log r ^ 2 ≤ (2 : ℝ) ^ ((digits r : ℝ) / 2) := by
  have h₁ : (digits r : ℝ) / 2 = ((2 * (Nat.log 2 (Nat.log 2 r) + 1) : ℕ) : ℝ) := by
    unfold digits
    push_cast
    ring
  rw [h₁, Real.rpow_natCast, mul_comm 2, pow_mul]
  exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r)))
    (log_le_two_pow hr) 2

theorem sq_log_le_two_pow (hr : 2 ≤ r) : Real.log r ^ 2 ≤ (2 : ℝ) ^ digits r := by
  refine (sq_log_le hr).trans ?_
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  linarith [Nat.cast_nonneg (α := ℝ) (digits r)]

theorem tendsto_log_natCast : Tendsto (fun r : ℕ ↦ Real.log r) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_digits_le : ∀ᶠ r : ℕ in atTop, (digits r : ℝ) ≤ 20 * Real.log (Real.log r) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_log_natCast).eventually_ge_atTop 1,
    tendsto_log_natCast.eventually_ge_atTop 1, eventually_ge_atTop 2] with r h₁ h₂ hr
  have h₁ : 1 ≤ Real.log (Real.log r) := h₁
  set a := Nat.log 2 r with ha
  have ha₀ : 0 < a := Nat.log_pos one_lt_two hr
  have h₃ : (2 : ℝ) ^ a ≤ r := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h₄ : (2 : ℝ) ^ Nat.log 2 a ≤ a := by exact_mod_cast Nat.pow_log_le_self 2 ha₀.ne'
  have h₅ := Real.log_le_log (by positivity) h₃
  have h₆ := Real.log_le_log (by positivity) h₄
  rw [Real.log_pow] at h₅ h₆
  have h₇ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₈ := mul_le_mul_of_nonneg_left h₇ (Nat.cast_nonneg (α := ℝ) a)
  have h₉ := mul_le_mul_of_nonneg_left h₇ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 a))
  have h₁₀ : Real.log a ≤ Real.log (2 * Real.log r) :=
    Real.log_le_log (Nat.cast_pos.mpr ha₀) (by linarith)
  rw [Real.log_mul two_ne_zero (by linarith)] at h₁₀
  unfold digits
  push_cast
  linarith [Real.log_two_lt_d9]

theorem eventually_digits_le_log : ∀ᶠ r : ℕ in atTop, (digits r : ℝ) ≤ Real.log r := by
  filter_upwards [eventually_digits_le, tendsto_log_natCast.eventually
    (eventually_log_le (by norm_num : (0 : ℝ) < 1 / 20))] with r h₁ h₂
  linarith

/-! ### The next index -/

/-- `r'` is the next index at which `g` is larger by `B log r'`. -/
structure Next (g : ℕ → ℝ) (A B : ℝ) (r r' : ℕ) : Prop where
  lt : r < r'
  lower : g r + B * Real.log r' ≤ g r'
  upper : g r' ≤ g r + B * Real.log r' + A

theorem tendsto_of_sqrt_le (hc : 0 < c) (hb : ∀ᶠ i : ℕ in atTop, c * √i ≤ g i) :
    Tendsto g atTop atTop :=
  tendsto_atTop_mono' _ hb (tendsto_sqrt_natCast.const_mul_atTop hc)

theorem exists_next (hc : 0 < c) (hB : 0 ≤ B) (hb : ∀ᶠ i : ℕ in atTop, c * √i ≤ g i)
    (hs : ∀ᶠ i : ℕ in atTop, g (i + 1) ≤ g i + A) :
    ∀ᶠ r : ℕ in atTop, ∃ r', Next g A B r r' := by
  filter_upwards [eventually_forall_ge_atTop.mpr hs, eventually_ge_atTop 1] with r hs hr
  have hex : ∃ r', r < r' ∧ g r + B * Real.log r' ≤ g r' := by
    obtain ⟨r', h₁, h₂, h₃, h₄⟩ := (hb.and ((eventually_gt_atTop r).and
      ((eventually_log_le_sqrt (show 0 < c / (2 * (B + 1)) by positivity)).and
        (tendsto_sqrt_natCast.eventually_ge_atTop (2 * g r / c))))).exists
    refine ⟨r', h₂, ?_⟩
    have h₅ : B * Real.log r' ≤ c / 2 * √r' := by
      calc B * Real.log r' ≤ B * (c / (2 * (B + 1)) * √r') := mul_le_mul_of_nonneg_left h₃ hB
        _ = B / (B + 1) * (c / 2 * √r') := by field_simp
        _ ≤ 1 * (c / 2 * √r') := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by linarith)]
            linarith
        _ = _ := one_mul _
    rw [div_le_iff₀ hc] at h₄
    linarith
  classical
  set r' := Nat.find hex with hr'
  obtain ⟨h₁, h₂⟩ := Nat.find_spec hex
  refine ⟨r', h₁, h₂, ?_⟩
  have h₃ := hs (r' - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h₃
  have hlog : 0 ≤ Real.log (r' : ℝ) := Real.log_natCast_nonneg r'
  rcases Nat.lt_or_ge r (r' - 1) with h | h
  · have h₄ := Nat.find_min hex (m := r' - 1) (by omega)
    rw [not_and, not_le] at h₄
    have h₅ := h₄ h
    have h₆ : Real.log ((r' - 1 : ℕ) : ℝ) ≤ Real.log r' :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le _ _))
    have h₇ := mul_le_mul_of_nonneg_left h₆ hB
    linarith
  · have h₄ : r' - 1 = r := by omega
    rw [h₄] at h₃
    have := mul_nonneg hB hlog
    linarith

/-! ### The potential -/

/-- The potential. -/
def potential (y : ℝ) : ℝ := Real.log (Real.log (Real.log y))

theorem potential_sub_le {y y' : ℝ} (h₁ : 1 ≤ y) (h₂ : 1 ≤ Real.log y)
    (h₃ : 1 ≤ Real.log (Real.log y)) (h : y ≤ y') :
    potential y' - potential y ≤ (y' - y) / (y * Real.log y * Real.log (Real.log y)) := by
  have h₄ : Real.log y ≤ Real.log y' := Real.log_le_log (by linarith) h
  have h₅ : Real.log (Real.log y) ≤ Real.log (Real.log y') := Real.log_le_log (by linarith) h₄
  have h₆ := log_sub_log_le (by linarith) h
  have h₇ := log_sub_log_le (by linarith) h₄
  refine (log_sub_log_le (by linarith) h₅).trans ?_
  rw [← div_div, ← div_div]
  refine div_le_div_of_nonneg_right (h₇.trans ?_) (by linarith)
  exact div_le_div_of_nonneg_right h₆ (by linarith)

/-- `log r` is at most a constant times `log (g r)`. -/
theorem log_le_of_sqrt_le {y : ℝ} (hc : 0 < c) (hr : 0 < r) (h : c * √r ≤ y)
    (hy : -(2 * Real.log c) ≤ Real.log y) : Real.log r ≤ 3 * Real.log y := by
  have hr₀ : (0 : ℝ) < √r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have h₁ := Real.log_le_log (by positivity) h
  rw [Real.log_mul hc.ne' hr₀.ne', Real.log_sqrt (Nat.cast_nonneg r)] at h₁
  linarith

/-- **The differences of the potential.** -/
theorem exists_potential_le (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : Monotone g)
    (hb : ∀ᶠ i : ℕ in atTop, c * √i ≤ g i) : ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ᶠ r : ℕ in atTop,
      ∀ r', Next g A B r r' →
        c₃ * (potential (g r') - potential (g r)) ≤ 1 / (√r * digits r) := by
  have hlim := tendsto_of_sqrt_le hc hb
  have hlog := Real.tendsto_log_atTop
  refine ⟨c / (60 * (6 * B + A + 1)), by positivity, ?_⟩
  have hev : ∀ᶠ y : ℝ in atTop, 3 * B * Real.log y + A ≤ y / 2 := by
    filter_upwards [eventually_log_le (show 0 < 1 / (4 * (3 * B + 1)) by positivity),
      eventually_ge_atTop (4 * A), eventually_ge_atTop 0] with y h₁ h₂ h₃
    have h₄ : 3 * B * Real.log y ≤ y / 4 := by
      calc 3 * B * Real.log y ≤ 3 * B * (1 / (4 * (3 * B + 1)) * y) :=
            mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = 3 * B / (3 * B + 1) * (y / 4) := by field_simp
        _ ≤ 1 * (y / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by linarith)]
            linarith
        _ = _ := one_mul _
    linarith
  filter_upwards [hlim.eventually (eventually_forall_ge_atTop.mpr hev),
    eventually_forall_ge_atTop.mpr hb, eventually_digits_le, eventually_gt_atTop 0,
    hlim.eventually_ge_atTop 1, (hlog.comp hlim).eventually_ge_atTop 1,
    (hlog.comp hlim).eventually_ge_atTop (-(2 * Real.log c)),
    (hlog.comp (hlog.comp hlim)).eventually_ge_atTop 1,
    tendsto_log_natCast.eventually_gt_atTop 0] with r h₁ h₂ h₃ hr hy₁ hy₂ hy₃ hy₄ hlr r' h
  have hy₂ : 1 ≤ Real.log (g r) := hy₂
  have hy₃ : -(2 * Real.log c) ≤ Real.log (g r) := hy₃
  have hy₄ : 1 ≤ Real.log (Real.log (g r)) := hy₄
  set y := g r
  set y' := g r'
  have hyy : y ≤ y' := hg h.lt.le
  have hlyy : Real.log y ≤ Real.log y' := Real.log_le_log (by linarith) hyy
  have h₄ := log_le_of_sqrt_le hc (hr.trans h.lt) (h₂ r' h.lt.le) (hy₃.trans hlyy)
  have h₅ := log_le_of_sqrt_le hc hr (h₂ r le_rfl) hy₃
  have h₆ := h₁ y' hyy
  have h₇ := mul_le_mul_of_nonneg_left h₄ hB
  have h₈ : y' ≤ 2 * y := by linarith [h.upper]
  have h₉ : Real.log y' ≤ 2 * Real.log y := by
    have := Real.log_le_log (by linarith) h₈
    rw [Real.log_mul two_ne_zero (by linarith)] at this
    linarith [Real.log_two_lt_d9]
  have h₁₀ : y' - y ≤ (6 * B + A + 1) * Real.log y := by
    have h₁₁ := mul_le_mul_of_nonneg_left h₉ hB
    have h₁₂ := mul_le_mul_of_nonneg_left hy₂ hA
    linarith [h.upper]
  have h₁₁ : (digits r : ℝ) ≤ 60 * Real.log (Real.log y) := by
    have := Real.log_le_log hlr h₅
    rw [Real.log_mul three_ne_zero (by linarith)] at this
    have h₁₂ : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (x := 3) (by norm_num)
      linarith
    linarith
  have hd : (0 : ℝ) < digits r := Nat.cast_pos.mpr (digits_pos r)
  have hr₀ : (0 : ℝ) < √r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have h₁₂ : potential y' - potential y ≤ (6 * B + A + 1) / (y * Real.log (Real.log y)) := by
    refine (potential_sub_le hy₁ hy₂ hy₄ hyy).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right h₁₀ (by positivity : 0 ≤ y * Real.log (Real.log y))
    linarith
  refine (mul_le_mul_of_nonneg_left h₁₂ (by positivity)).trans ?_
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁₃ : c * √r * digits r ≤ y * (60 * Real.log (Real.log y)) :=
    mul_le_mul (h₂ r le_rfl) h₁₁ hd.le (by linarith)
  have h₁₄ := mul_le_mul_of_nonneg_left h₁₃ (by positivity : 0 ≤ 6 * B + A + 1)
  linarith

/-! ### The choice -/

theorem eventually_two_mul_digits_le : ∀ᶠ r : ℕ in atTop, 2 * digits r ≤ r := by
  filter_upwards [eventually_digits_le_log, tendsto_natCast_atTop_atTop.eventually
    (eventually_log_le (by norm_num : (0 : ℝ) < 1 / 2))] with r h₁ h₂
  have : 2 * (digits r : ℝ) ≤ r := by linarith
  exact_mod_cast this

theorem tendsto_sub_digits : Tendsto (fun r ↦ r - digits r) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ by
    filter_upwards [eventually_two_mul_digits_le, eventually_ge_atTop (2 * b)] with r h₁ h₂
    omega

theorem le_add_of_step {i₁ : ℕ} (hs : ∀ i ≥ i₁, g (i + 1) ≤ g i + A) {i : ℕ} (hi : i₁ ≤ i) (t : ℕ) :
    g (i + t) ≤ g i + t * A := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := hs (i + t) (by omega)
    push_cast
    rw [← add_assoc]
    linarith

/-- The smaller cluster size. -/
def lowerSize (g : ℕ → ℝ) (A : ℝ) (r : ℕ) : ℕ :=
  ⌈Real.exp (g (r - digits r) - (A + 1) * Real.log r)⌉₊

/-- The larger cluster size. -/
def upperSize (g : ℕ → ℝ) (r : ℕ) : ℕ := ⌈Real.exp (g r + 8 * Real.log r)⌉₊

theorem lowerSize_le_upperSize (hA : 0 ≤ A) (hg : Monotone g) (r : ℕ) :
    lowerSize g A r ≤ upperSize g r := by
  refine Nat.ceil_mono (Real.exp_le_exp.mpr ?_)
  have h₁ := hg (Nat.sub_le r (digits r))
  have h₂ := mul_nonneg (by linarith : 0 ≤ A + 9) (Real.log_natCast_nonneg r)
  linarith

/-- The ranges of cluster sizes along the sequence of indices do not overlap. -/
theorem eventually_upperSize_le_lowerSize (hA : 0 ≤ A) (hB : 2 * A + 9 ≤ B)
    (hs : ∀ᶠ i : ℕ in atTop, g (i + 1) ≤ g i + A) :
    ∀ᶠ r : ℕ in atTop, ∀ r', Next g A B r r' → upperSize g r ≤ lowerSize g A r' := by
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_forall_ge_atTop.mpr (tendsto_sub_digits.eventually_ge_atTop i₁),
    eventually_forall_ge_atTop.mpr eventually_two_mul_digits_le,
    eventually_forall_ge_atTop.mpr eventually_digits_le_log, eventually_gt_atTop 0]
    with r h₁ h₂ h₃ hr r' h
  refine Nat.ceil_mono (Real.exp_le_exp.mpr ?_)
  have h₄ := le_add_of_step hi₁ (h₁ r' h.lt.le) (digits r')
  have h₅ := h₂ r' h.lt.le
  rw [Nat.sub_add_cancel (by omega)] at h₄
  have h₆ := mul_le_mul_of_nonneg_right (h₃ r' h.lt.le) hA
  have h₇ : Real.log r ≤ Real.log r' :=
    Real.log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr h.lt.le)
  have h₈ := mul_le_mul_of_nonneg_right hB (Real.log_natCast_nonneg r')
  linarith [h.lower]

/-- The cluster of `0` has at least `a` points. -/
def AtLeast (a : ℕ) : Set (Config 1) := {ω | (a : ℕ∞) ≤ (cluster ω (point 0)).encard}

theorem atLeast_anti {a b : ℕ} (h : a ≤ b) : AtLeast b ⊆ AtLeast a := fun ω hω ↦ by
  have hω : (b : ℕ∞) ≤ (cluster ω (point 0)).encard := hω
  exact (Nat.cast_le.mpr h).trans hω

theorem defective_subset (R a b : ℕ) : Defective R a b 0 ⊆ AtLeast a \ AtLeast b :=
  fun _ hω ↦ ⟨ScaleSelection.le_encard_of_rich hω.1, not_le.mpr hω.2⟩

/-- **The choice of the scale.** -/
theorem frequently_scale (K : ℕ → ℝ≥0) (hc : 0 < c) (hA : 0 ≤ A) (hB : 2 * A + 9 ≤ B)
    (hg : Monotone g) (hb : ∀ᶠ i : ℕ in atTop, c * √i ≤ g i)
    (hs : ∀ᶠ i : ℕ in atTop, g (i + 1) ≤ g i + A) (hκ : 0 < κ) :
    ∃ᶠ r : ℕ in atTop, ∃ r', Next g A B r r' ∧
      (lineLaw K).real (AtLeast (lowerSize g A r) \ AtLeast (upperSize g r)) ≤
        κ / (√r * digits r) := by
  intro hno
  have hB₀ : 0 ≤ B := by linarith
  obtain ⟨c₃, hc₃, hpot⟩ := exists_potential_le hc hA hB₀ hg hb
  let Q (r : ℕ) : ℝ := (lineLaw K).real (AtLeast (lowerSize g A r))
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (hno.and (hpot.and
    ((exists_next hc hB₀ hb hs).and (eventually_upperSize_le_lowerSize hA hB hs))))
  have hstep (r : ℕ) (hr : r₀ ≤ r) : ∃ r' > r, Q r' + κ * c₃ * potential (g r') ≤
      Q r + κ * c₃ * potential (g r) := by
    obtain ⟨h₁, h₂, ⟨r', h⟩, h₃⟩ := hr₀ r hr
    refine ⟨r', h.lt, ?_⟩
    have h₄ : κ / (√r * digits r) <
        (lineLaw K).real (AtLeast (lowerSize g A r) \ AtLeast (upperSize g r)) := by
      by_contra hle
      exact h₁ ⟨r', h, not_lt.mp hle⟩
    rw [measureReal_sdiff (atLeast_anti (lowerSize_le_upperSize hA hg r))
      (OneDistance.measurableSet_le_encard _ _)] at h₄
    have h₅ : Q r' ≤ (lineLaw K).real (AtLeast (upperSize g r)) :=
      measureReal_mono (atLeast_anti (h₃ r' h))
    have h₆ := mul_le_mul_of_nonneg_left (h₂ r' h) hκ.le
    rw [mul_one_div] at h₆
    simp only [Q] at h₅ ⊢
    linarith
  have hseq (n : ℕ) : ∃ r ≥ r₀, n ≤ r ∧ Q r + κ * c₃ * potential (g r) ≤
      Q r₀ + κ * c₃ * potential (g r₀) := by
    induction n with
    | zero => exact ⟨r₀, le_rfl, Nat.zero_le _, le_rfl⟩
    | succ n ih =>
      obtain ⟨r, h₁, h₂, h₃⟩ := ih
      obtain ⟨r', h₄, h₅⟩ := hstep r h₁
      exact ⟨r', by omega, by omega, h₅.trans h₃⟩
  have hlim : Tendsto (fun r ↦ potential (g r)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_of_sqrt_le hc hb)))
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop
    ((Q r₀ + κ * c₃ * potential (g r₀)) / (κ * c₃)))
  obtain ⟨r, -, h₁, h₂⟩ := hseq n
  have h₃ := hn r h₁
  rw [div_lt_iff₀ (by positivity)] at h₃
  have h₄ : 0 ≤ Q r := measureReal_nonneg
  linarith

end StatMech.Excess.TailScales
