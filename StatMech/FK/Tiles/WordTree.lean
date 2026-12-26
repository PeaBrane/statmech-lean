module

public import StatMech.FK.Tiles.WordStep
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Finite purification by reflecting words

A deterministic version of the frequency argument in the finite reflection templates lemma.
For one distinguished label, bound the expected number of minority cells under ordinary
half-weights. A logarithmic length penalty controls very long words. For the other words,
the potential drop pays for a fixed positive decrease in the allowed error per cell.
-/

@[expose] public section
noncomputable section
open Real
namespace StatMech.Tiles.Fold

/-- Number of cells in the smaller class. -/
def minority (w : List Bool) : ℝ :=
  min (w.count true : ℝ) ((w.length : ℝ) - w.count true)

/-- A finite tree of actual word folds, indexed by its expected terminal minority count. -/
inductive Tree : List Bool → ℝ → Prop
  | stop (w : List Bool) : Tree w (minority w)
  | split {w : List Bool} {j : ℕ} {x y : ℝ} (hj : 0 < j) (hj' : j < w.length)
      (hl : Tree (left w j) x) (hr : Tree (right w j) y) :
      Tree w ((x + y) / 2)

private theorem potential_lower (w : List Bool) {a b : ℝ} (ha : 0 ≤ a) :
    b * (w.length * log w.length) ≤ potential a b w := by
  have h : (w.count true : ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
  have := sub_nonneg.mpr h
  exact le_add_of_nonneg_left (mul_nonneg ha (by positivity))

private theorem minority_le (w : List Bool) : minority w ≤ w.length :=
  (min_le_left _ _).trans (by exact_mod_cast List.count_le_length)

private theorem fold_length {w : List Bool} {j : ℕ} (h : j < w.length) :
    ((left w j).length : ℝ) + (right w j).length = 2 * w.length := by
  simp only [left, right, List.length_reverse, List.length_append,
    List.length_take_of_le h.le, List.length_drop, Nat.cast_add, Nat.cast_sub h.le]
  ring

private theorem finite_horizon {a b η R ξ : ℝ} (ha : 0 < a) (hb : 0 < b) (hη : 0 < η)
    (hs : 32 * b ≤ a * η ^ 2) (hR : 0 < R) (hlog : 1 ≤ b * log R)
    (hξ : 0 < ξ) (hstep : 8 * ξ * R ^ 2 ≤ a * η ^ 2) (t : ℕ) (w : List Bool) :
    ∃ x, Tree w x ∧ x ≤ potential a b w + (η + max (1 - t * ξ) 0) * w.length := by
  have hpot (u : List Bool) : 0 ≤ potential a b u :=
    (mul_nonneg hb.le (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))).trans
      (potential_lower u ha.le)
  induction t generalizing w with
  | zero =>
    refine ⟨_, .stop w, (minority_le w).trans ?_⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_left zero_le_one]
    linarith [hpot w, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) w.length)]
  | succ t ih =>
    let m := (w.length : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hm' : 0 ≤ (η + max (1 - ((t + 1 : ℕ) : ℝ) * ξ) 0) * m :=
      mul_nonneg (add_nonneg hη.le (le_max_right _ _)) hm
    by_cases hbig : R ≤ m
    · have hlog' := hlog.trans (mul_le_mul_of_nonneg_left (log_le_log hR hbig) hb.le)
      refine ⟨_, .stop w, (minority_le w).trans (le_add_of_le_of_nonneg ?_ hm')⟩
      apply le_trans _ (potential_lower w ha.le)
      simpa [m, mul_left_comm, mul_assoc, mul_comm] using mul_le_mul_of_nonneg_right hlog' hm
    by_cases hsmall : minority w ≤ η * m
    · refine ⟨_, .stop w, hsmall.trans (le_add_of_nonneg_of_le (hpot w) ?_)⟩
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (le_max_right _ _)) hm
    have ht := lt_of_not_ge hsmall
    unfold minority at ht
    obtain ⟨hj₁, hj₂⟩ := lt_min_iff.mp ht
    obtain ⟨j, hj, hj', h⟩ := potential_step ha hb.le hη hs hj₁ hj₂
    have hmpos : 0 < m := by unfold m; exact_mod_cast hj.trans hj'
    have hdrop : ξ * m ≤ a * η ^ 2 / (8 * m) := by
      rw [le_div_iff₀ (by positivity)]
      apply le_trans _ hstep
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm (le_of_not_ge hbig) 2) hξ.le]
    obtain ⟨x, hx, hx'⟩ := ih (left w j)
    obtain ⟨y, hy, hy'⟩ := ih (right w j)
    let d := η + max (1 - t * ξ) 0
    let d' := η + max (1 - ((t + 1 : ℕ) : ℝ) * ξ) 0
    have hd : d ≤ d' + ξ := by
      dsimp only [d, d']
      push_cast
      rw [add_assoc]
      apply add_le_add_right
      apply max_le
      · linarith [le_max_left (1 - (t + 1 : ℝ) * ξ) 0]
      · exact add_nonneg (le_max_right _ _) hξ.le
    refine ⟨_, .split hj hj' hx hy, ?_⟩
    have hh := congrArg (fun u : ℝ ↦ d * u) (fold_length hj')
    change x ≤ _ + d * _ at hx'
    change y ≤ _ + d * _ at hy'
    change _ ≤ _ + d' * m
    dsimp only [m] at *
    linarith only [hx', hy', hh, h, hdrop, mul_le_mul_of_nonneg_right hd hm]

private theorem potential_upper (w : List Bool) {a b : ℝ} (ha : 0 < a)
    (hb : b * log w.length ≤ a) : potential a b w ≤ 2 * a * w.length := by
  let m : ℝ := w.length
  let c : ℝ := w.count true
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hcm : c ≤ m := by unfold c m; exact_mod_cast List.count_le_length
  have h : c * (m - c) / m ≤ m := by
    rcases hm.eq_or_lt with hz | hz
    · simp [← hz]
    rw [div_le_iff₀ hz]
    exact mul_le_mul hcm (by linarith) (by linarith) hm
  change a * (c * (m - c) / m) + b * (m * log m) ≤ 2 * a * m
  change b * log m ≤ a at hb
  linarith [mul_le_mul_of_nonneg_left h ha.le, mul_le_mul_of_nonneg_right hb hm]

/-- The expected minority count can be made arbitrarily small at finite depth. -/
theorem purify (w : List Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, Tree w x ∧ x ≤ ε * w.length := by
  let a := ε / 3
  have ha : 0 < a := by unfold a; positivity
  let b := min (a * a ^ 2 / 32) (a / (log w.length + 1))
  have hlog := log_natCast_nonneg w.length
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hs : 32 * b ≤ a * a ^ 2 := by linarith [show b ≤ a * a ^ 2 / 32 from min_le_left _ _]
  have hb' : b * log w.length ≤ a := by
    have := (le_div_iff₀ (show 0 < log w.length + 1 by positivity)).mp
      (show b ≤ a / (log w.length + 1) from min_le_right _ _)
    linarith
  let R := exp (1 / b)
  have hR : 0 < R := exp_pos _
  have he : 1 ≤ b * log R := by simp [R, log_exp, hb.ne']
  let ξ := a * a ^ 2 / (8 * R ^ 2)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hstep : 8 * ξ * R ^ 2 ≤ a * a ^ 2 := by unfold ξ; field_simp; exact le_rfl
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / ξ)
  have ht' := (div_lt_iff₀ hξ).mp ht
  obtain ⟨x, hx, hx'⟩ := finite_horizon ha hb ha hs hR he hξ hstep t w
  rw [max_eq_right (sub_nonpos.mpr ht'.le), add_zero] at hx'
  refine ⟨x, hx, hx'.trans ?_⟩
  have := potential_upper w ha hb'
  unfold a at *
  linarith

end StatMech.Tiles.Fold
