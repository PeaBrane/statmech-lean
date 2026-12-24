module

public import StatMech.FK.Tiles.Secants
public import StatMech.FK.Tiles.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The turning number of a strand

A strand of quarter turns in the plane, followed through the sides of the tiles. The total turning
of a simple closed strand is one full turn, and the turning of a simple arc with both ends on a
line is fixed by the ends. The proof is the argument of H. Hopf with the secants of the curve.

* `Walk`: a strand in the plane.
* `Walk.turning_closed`: a simple closed strand, and the crossings of the ray to the east of one of
  its sides.
* `Walk.turning_arc`: a simple arc whose ends are on a line.
-/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tiles

/-! ### Strands in the plane -/

/-- The side by which a strand leaves a tile, for a turn to the right or to the left. -/
def ex (b : Bool) (d : Fin 4) : Fin 4 := if b then d + 1 else d + 3

def quarter (b : Bool) : ℤ := if b then -1 else 1

/-- A strand in the plane: it enters the tile `A j` by the side `d j` and turns to the right if
`b j` is true. -/
def Walk (A : ℕ → ℤ × ℤ) (d : ℕ → Fin 4) (b : ℕ → Bool) : Prop :=
  ∀ j, A (j + 1) = A j + dir (ex (b j) (d j)) ∧ d (j + 1) = ex (b j) (d j) + 2

/-- The middle of a side, with all lengths doubled. -/
def mid (t : ℤ × ℤ) (d : Fin 4) : ℤ × ℤ := (2 * t.1 + (dir d).1, 2 * t.2 + (dir d).2)

theorem dir_add_two : ∀ d : Fin 4, dir (d + 2) = -dir d := by decide

theorem mid_add_dir (t : ℤ × ℤ) (d : Fin 4) : mid (t + dir d) (d + 2) = mid t d := by
  simp only [mid, dir_add_two, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  exact Prod.ext (by ring) (by ring)

/-- The step from the middle of a side to the middle of the next one. -/
def chord (b : Bool) (d : Fin 4) : ℤ × ℤ := dir (ex b d) - dir d

private theorem chord_facts : ∀ (b : Bool) (d : Fin 4), nsq (chord b d) = 2 ∧ chord b d ≠ 0 ∧
    (chord b d).2 ≠ 0 := by decide

private theorem chord_next : ∀ (b b' : Bool) (d : Fin 4), chord b' (ex b d + 2) =
    if b = b' then (if b then ((chord b d).2, -(chord b d).1) else (-(chord b d).2, (chord b d).1))
      else chord b d := by decide

theorem ang_chord (b b' : Bool) (d : Fin 4) :
    ang (chord b d) (chord b' (ex b d + 2)) = (quarter b + quarter b' : ℤ) * (π / 4) := by
  have h0 := (chord_facts b d).2.1
  rw [chord_next]
  cases b <;> cases b' <;> simp [quarter, ang_left, ang_right, ang_self, h0] <;> ring

namespace Walk

variable {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool}

theorem mid_succ (h : Walk A d b) (j : ℕ) :
    mid (A (j + 1)) (d (j + 1)) = mid (A j) (ex (b j) (d j)) := by
  rw [(h j).1, (h j).2, mid_add_dir]

theorem mid_sub (h : Walk A d b) (j : ℕ) :
    mid (A (j + 1)) (d (j + 1)) - mid (A j) (d j) = chord (b j) (d j) := by
  rw [h.mid_succ]
  simp only [mid, chord]
  exact Prod.ext (by simp) (by simp)

/-- The turning of the first `n` steps, in quarter turns. -/
def _root_.StatMech.Tiles.turning (b : ℕ → Bool) (n : ℕ) : ℤ := ∑ j ∈ range n, quarter (b j)

/-- The side `j` is on the ray to the east of `p`. -/
def _root_.StatMech.Tiles.OnRay (p q : ℤ × ℤ) : Prop := q.2 = p.2 ∧ p.1 < q.1

instance (p q : ℤ × ℤ) : Decidable (OnRay p q) := inferInstanceAs (Decidable (_ ∧ _))

private theorem side_facts : ∀ (b : Bool) (d : Fin 4), ((dir d).2 = 0 ∨ (dir d).2 = 1 ∨
    (dir d).2 = -1) ∧ ((dir d).2 ≠ 0 → (dir (ex b d)).2 = 0) ∧
      ((dir (ex b d)).2 ≠ 0 → (dir d).2 = 0) := by decide

private theorem vertical_of_odd {t : ℤ × ℤ} {d : Fin 4} (h : Odd (mid t d).2) :
    (dir d).2 = 1 ∨ (dir d).2 = -1 := by
  rcases (side_facts true d).1 with h' | h'
  · rw [mid, h', add_zero] at h
    exact absurd h (by simp)
  · exact h'

/-- The angles seen from `p`, for a part of a strand, and the crossings of the ray to the east. -/
theorem sum_ang_eq (h : Walk A d b) {p : ℤ × ℤ} (hp : Odd p.2) {i j : ℕ} (hij : i ≤ j)
    (hd : ∀ k, i ≤ k → k < j →
      0 < dot (mid (A k) (d k) - p) (mid (A (k + 1)) (d (k + 1)) - p)) :
    ∑ k ∈ Ico i j, ang (mid (A k) (d k) - p) (mid (A (k + 1)) (d (k + 1)) - p) =
      heading (mid (A j) (d j) - p) - heading (mid (A i) (d i) - p) + 2 * π * (
        ((∑ k ∈ Ico i j, if OnRay p (mid (A k) (d k)) then -(dir (d k)).2 else 0 : ℤ) : ℝ) +
        (if OnRay p (mid (A i) (d i)) ∧ 0 < (dir (d i)).2 then 1 else 0) -
        if OnRay p (mid (A j) (d j)) ∧ 0 < (dir (d j)).2 then 1 else 0) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have ih := ih fun k h₁ h₂ ↦ hd k h₁ (by omega)
    have hc := h.mid_sub j
    have hc₂ : (mid (A (j + 1)) (d (j + 1))).2 - (mid (A j) (d j)).2 =
        (dir (ex (b j) (d j))).2 - (dir (d j)).2 := by
      have := congrArg Prod.snd hc
      simpa [chord] using this
    obtain ⟨f₁, f₂, f₃⟩ := side_facts (b j) (d j)
    have g₁ := (side_facts true (ex (b j) (d j))).1
    have hd' : (dir (d (j + 1))).2 = -(dir (ex (b j) (d j))).2 := by
      rw [(h j).2, dir_add_two]; rfl
    rw [sum_Ico_succ_top hj, sum_Ico_succ_top hj, ih, ang_eq_heading (hd j hj (by omega))]
    · have e₁ : ((if (mid (A j) (d j) - p).2 = 0 ∧ 0 < (mid (A j) (d j) - p).1 ∧
          0 < (mid (A (j + 1)) (d (j + 1)) - p).2 then 1 else 0 : ℤ)) =
          (if OnRay p (mid (A j) (d j)) then -(dir (d j)).2 else 0) +
            if OnRay p (mid (A j) (d j)) ∧ 0 < (dir (d j)).2 then 1 else 0 := by
        by_cases o : OnRay p (mid (A j) (d j))
        · have v := vertical_of_odd (t := A j) (d := d j) (by rw [o.1]; exact hp)
          have o₁ := o.1
          have o₂ := o.2
          simp only [o, Prod.fst_sub, Prod.snd_sub, true_and, ite_true]
          rcases v with v | v <;> rw [v] at hc₂ f₂ ⊢ <;> have := f₂ (by norm_num) <;>
            split_ifs <;> omega
        · simp only [o, false_and, ite_false, add_zero]
          rw [ite_eq_right]
          rintro ⟨q₁, q₂, -⟩
          simp only [Prod.fst_sub, Prod.snd_sub] at q₁ q₂
          exact o ⟨by omega, by omega⟩
      have e₂ : ((if (mid (A (j + 1)) (d (j + 1)) - p).2 = 0 ∧
          0 < (mid (A (j + 1)) (d (j + 1)) - p).1 ∧
          0 < (mid (A j) (d j) - p).2 then 1 else 0 : ℤ)) =
            if OnRay p (mid (A (j + 1)) (d (j + 1))) ∧ 0 < (dir (d (j + 1))).2 then 1 else 0 := by
        by_cases o : OnRay p (mid (A (j + 1)) (d (j + 1)))
        · have v := vertical_of_odd (t := A (j + 1)) (d := d (j + 1)) (by rw [o.1]; exact hp)
          have o₁ := o.1
          have o₂ := o.2
          simp only [o, Prod.fst_sub, Prod.snd_sub, true_and]
          rw [hd'] at v ⊢
          rcases v with v | v <;> have := f₃ (by omega) <;> split_ifs <;> omega
        · simp only [o, false_and, ite_false]
          rw [ite_eq_right]
          rintro ⟨q₁, q₂, -⟩
          simp only [Prod.fst_sub, Prod.snd_sub] at q₁ q₂
          exact o ⟨by omega, by omega⟩
      have e₁' := congrArg (Int.cast : ℤ → ℝ) e₁
      have e₂' := congrArg (Int.cast : ℤ → ℝ) e₂
      push_cast at e₁' e₂' ⊢
      rw [e₁', e₂']
      ring
    · simp only [Prod.snd_sub]
      rw [abs_le]
      constructor <;> omega

/-- Sides are simple: no two of the sides `0, …, n` agree, except perhaps the first and the last. -/
def _root_.StatMech.Tiles.SimpleSides (A : ℕ → ℤ × ℤ) (d : ℕ → Fin 4) (n : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ n → (i ≠ 0 ∨ j ≠ n) → mid (A i) (d i) ≠ mid (A j) (d j)

private theorem odd_mid (t : ℤ × ℤ) (d : Fin 4) : Odd ((mid t d).1 + (mid t d).2) := by
  have : ∀ d : Fin 4, Odd ((dir d).1 + (dir d).2) := by decide
  obtain ⟨x, hx⟩ := this d
  exact ⟨t.1 + t.2 + x, by simp only [mid]; linarith⟩

theorem two_le_nsq {t t' : ℤ × ℤ} {d d' : Fin 4} (h : mid t d ≠ mid t' d') :
    2 ≤ nsq (mid t' d' - mid t d) := by
  obtain ⟨x, hx⟩ := odd_mid t d
  obtain ⟨y, hy⟩ := odd_mid t' d'
  set z := mid t' d' - mid t d with hz
  have hs : z.1 + z.2 = 2 * (y - x) := by simp only [hz, Prod.fst_sub, Prod.snd_sub]; linarith
  have hz0 : z ≠ 0 := fun e ↦ h (sub_eq_zero.1 e).symm
  unfold nsq dot
  by_contra hc
  have h₁ : z.1 ≤ 1 ∧ -1 ≤ z.1 := by
    constructor <;> nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
  have h₂ : z.2 ≤ 1 ∧ -1 ≤ z.2 := by
    constructor <;> nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
  have h₃ : z.1 = 0 ∨ z.1 = 1 ∨ z.1 = -1 := by omega
  have h₄ : z.2 = 0 ∨ z.2 = 1 ∨ z.2 = -1 := by omega
  rcases h₃ with h₃ | h₃ | h₃ <;> rcases h₄ with h₄ | h₄ | h₄ <;> rw [h₃, h₄] at hc hs <;>
    first
      | exact hz0 (Prod.ext h₃ h₄)
      | omega

private theorem nsq_step (h : Walk A d b) (j : ℕ) :
    nsq (mid (A (j + 1)) (d (j + 1)) - mid (A j) (d j)) = 2 := by
  rw [h.mid_sub]; exact (chord_facts _ _).1

private theorem sum_quarter (b : ℕ → Bool) (m : ℕ) :
    ∑ i ∈ range m, (quarter (b i) + quarter (b (i + 1))) =
      2 * turning b (m + 1) - quarter (b 0) - quarter (b m) := by
  induction m with
  | zero => simp [turning]; ring
  | succ m ih =>
    rw [sum_range_succ, ih, turning, turning, sum_range_succ _ (m + 1)]
    ring

private theorem heading_chord : ∀ (b : Bool) (d : Fin 4), (dir d).2 ≠ 0 →
    heading (chord b d) = ((dir d).2 * (π / 2) + quarter b * (π / 4) : ℝ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := heading_diag
  intro b d hd
  have e : ∀ (b : Bool) (d : Fin 4), (dir d).2 ≠ 0 →
      chord b d = (quarter b * (dir d).2, -(dir d).2) ∧ ((dir d).2 = 1 ∨ (dir d).2 = -1) := by
    decide
  obtain ⟨e₁, e₂⟩ := e b d hd
  rw [e₁]
  rcases e₂ with e₂ | e₂ <;> cases b <;> simp [e₂, quarter, h₁, h₂, h₃, h₄] <;> ring

private theorem heading_neg_chord : ∀ (b : Bool) (d : Fin 4), (dir (ex b d)).2 ≠ 0 →
    heading (-chord b d) = ((dir (ex b d)).2 * (π / 2) - quarter b * (π / 4) : ℝ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := heading_diag
  intro b d hd
  have e : ∀ (b : Bool) (d : Fin 4), (dir (ex b d)).2 ≠ 0 →
      -chord b d = (-(quarter b * (dir (ex b d)).2), -(dir (ex b d)).2) ∧
        ((dir (ex b d)).2 = 1 ∨ (dir (ex b d)).2 = -1) := by
    decide
  obtain ⟨e₁, e₂⟩ := e b d hd
  rw [e₁]
  rcases e₂ with e₂ | e₂ <;> cases b <;> simp [e₂, quarter, h₁, h₂, h₃, h₄] <;> ring

/-- **The turning of a simple closed strand**, from one of its horizontal sides: `h = ±1` is the
direction in which the strand crosses this side, and the sum counts the crossings of the ray to the
east. -/
theorem turning_closed (h : Walk A d b) {n : ℕ} (hn : 3 ≤ n) (hA : A n = A 0) (hd : d n = d 0)
    (hs : SimpleSides A d n) (hv : (dir (d 0)).2 ≠ 0) :
    turning b n = -4 * (dir (d 0)).2 + 8 * ∑ k ∈ range n,
      if OnRay (mid (A 0) (d 0)) (mid (A k) (d k)) then -(dir (d k)).2 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set Q : ℕ → ℤ × ℤ := fun j ↦ mid (A j) (d j) with hQ
  have hc : Q (m + 2) = Q 0 := by simp only [hQ, hA, hd]
  have hdist : ∀ i j, i < j → j ≤ m + 2 → (i ≠ 0 ∨ j ≠ m + 2) → 2 ≤ nsq (Q j - Q i) :=
    fun i j h₁ h₂ h₃ ↦ two_le_nsq (hs i j h₁ h₂ h₃)
  have key := sum_ang_closed (Q := Q) (m := m) (by omega) (fun k _ ↦ h.nsq_step k) hc hdist
  have hstep : ∀ j, Q (j + 1) - Q j = chord (b j) (d j) := h.mid_sub
  have hL : ∑ i ∈ range (m + 1), ang (Q (i + 1) - Q i) (Q (i + 2) - Q (i + 1)) =
      (2 * turning b (m + 2) - quarter (b 0) - quarter (b (m + 1)) : ℤ) * (π / 4) := by
    rw [← sum_quarter, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hstep, hstep (i + 1), (h i).2, ang_chord]
  have hlast : ang (Q (m + 2) - Q (m + 1)) (Q 1 - Q 0) =
      (quarter (b (m + 1)) + quarter (b 0) : ℤ) * (π / 4) := by
    rw [hstep (m + 1), hstep 0, ← hd, (h (m + 1)).2, ang_chord]
  have hodd : Odd (Q 0).2 := by
    have : ∀ d : Fin 4, (dir d).2 ≠ 0 → Odd (dir d).2 := by decide
    obtain ⟨x, hx⟩ := this _ hv
    exact ⟨(A 0).2 + x, by simp only [hQ, mid]; linarith⟩
  have hrow := h.sum_ang_eq hodd (i := 1) (j := m + 1) (by omega) fun k h₁ h₂ ↦
    dot_pos (hdist 0 k (by omega) (by omega) (.inr (by omega)))
      (hdist 0 (k + 1) (by omega) (by omega) (.inr (by omega))) (by
        have e : mid (A (k + 1)) (d (k + 1)) - Q 0 - (mid (A k) (d k) - Q 0) = Q (k + 1) - Q k := by
          simp only [hQ]; abel
        rw [e]; exact h.nsq_step k)
  have e₁ : mid (A 1) (d 1) - Q 0 = chord (b 0) (d 0) := hstep 0
  have e₂ : mid (A (m + 1)) (d (m + 1)) - Q 0 = -chord (b (m + 1)) (d (m + 1)) := by
    rw [← hstep (m + 1), ← hc, neg_sub]
  have n₁ : ¬OnRay (Q 0) (mid (A 1) (d 1)) := fun o ↦ (chord_facts (b 0) (d 0)).2.2 (by
    rw [← e₁, Prod.snd_sub, o.1, sub_self])
  have n₂ : ¬OnRay (Q 0) (mid (A (m + 1)) (d (m + 1))) := fun o ↦
    (chord_facts (b (m + 1)) (d (m + 1))).2.2 (by
      have : (-chord (b (m + 1)) (d (m + 1))).2 = 0 := by rw [← e₂, Prod.snd_sub, o.1, sub_self]
      simpa using this)
  have hexit : (dir (ex (b (m + 1)) (d (m + 1)))).2 = -(dir (d 0)).2 := by
    have := (h (m + 1)).2
    rw [hd] at this
    rw [this, dir_add_two]; simp
  have hrow' : row Q 0 (m + 1) = ∑ k ∈ Ico 1 (m + 1), ang (mid (A k) (d k) - Q 0)
      (mid (A (k + 1)) (d (k + 1)) - Q 0) := rfl
  have hsum : ∑ k ∈ range (m + 2), (if OnRay (Q 0) (mid (A k) (d k)) then -(dir (d k)).2 else 0) =
      ∑ k ∈ Ico 1 (m + 1), if OnRay (Q 0) (mid (A k) (d k)) then -(dir (d k)).2 else 0 := by
    rw [sum_range_succ, ite_eq_right n₂, add_zero, range_eq_Ico,
      sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1), ite_eq_right, zero_add]
    exact fun o ↦ lt_irrefl _ o.2
  rw [hsum]
  rw [e₁, e₂, heading_chord _ _ hv, heading_neg_chord _ _ (by rw [hexit]; simpa using hv), hexit,
    ite_eq_right (fun o ↦ n₁ o.1), ite_eq_right (fun o ↦ n₂ o.1)] at hrow
  rw [hL, hlast, hrow', hrow] at key
  have hπ := pi_pos
  have : ((turning b (m + 2) : ℤ) : ℝ) = ((-4 * (dir (d 0)).2 + 8 * ∑ k ∈ Ico 1 (m + 1),
      if OnRay (Q 0) (mid (A k) (d k)) then -(dir (d k)).2 else 0 : ℤ) : ℝ) := by
    apply mul_right_cancel₀ hπ.ne'
    push_cast at key ⊢
    linarith
  exact_mod_cast this

/-- **The turning of a simple arc with both ends on a line**, if the line to the east of the ends
is not met. The first side is `(0, 0)` from below. The arc ends at a distance `k` on the same bank
(`d n = 1`) or on the other one (`d n = 3`). -/
theorem turning_arc (h : Walk A d b) {n : ℕ} (hs : ∀ i j, i < j → j ≤ n →
    mid (A i) (d i) ≠ mid (A j) (d j)) (h₀ : mid (A 0) (d 0) = (0, -1)) (hd₀ : d 0 = 3) {k : ℤ}
    (hk : k ≠ 0) (hn : 0 < n) (h₁ : mid (A n) (d n) = (2 * k, -1)) (hd₁ : d n = 1 ∨ d n = 3)
    (hfree : ∀ j, 0 < j → j < n → (mid (A j) (d j)).2 = -1 →
      (mid (A j) (d j)).1 < 0 ∧ (mid (A j) (d j)).1 < 2 * k) :
    turning b n = if d n = 1 then (if 0 < k then -2 else 2) else 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set Q : ℕ → ℤ × ℤ := fun j ↦ mid (A j) (d j) with hQ
  have hdist : ∀ i j, i < j → j ≤ m + 1 → 2 ≤ nsq (Q j - Q i) :=
    fun i j h₁ h₂ ↦ two_le_nsq (hs i j h₁ h₂)
  have hstep : ∀ j, Q (j + 1) - Q j = chord (b j) (d j) := h.mid_sub
  have key := sum_ang_open (Q := Q) (m := m) (fun k _ ↦ h.nsq_step k) hdist
  have hL : ∑ i ∈ range m, ang (Q (i + 1) - Q i) (Q (i + 2) - Q (i + 1)) =
      (2 * turning b (m + 1) - quarter (b 0) - quarter (b m) : ℤ) * (π / 4) := by
    rw [← sum_quarter, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hstep, hstep (i + 1), (h i).2, ang_chord]
  have hm : 1 ≤ m := by
    by_contra hm
    obtain rfl : m = 0 := by omega
    have := (chord_facts (b 0) (d 0)).2.2
    rw [← hstep 0] at this
    simp only [hQ, h₀, zero_add, h₁] at this
    simp at this
  have hdots : ∀ p k', 2 ≤ nsq (Q k' - p) → 2 ≤ nsq (Q (k' + 1) - p) →
      0 < dot (mid (A k') (d k') - p) (mid (A (k' + 1)) (d (k' + 1)) - p) := fun p k' g₁ g₂ ↦
    dot_pos g₁ g₂ (by
      have e : mid (A (k' + 1)) (d (k' + 1)) - p - (mid (A k') (d k') - p) =
        Q (k' + 1) - Q k' := by simp only [hQ]; abel
      rw [e]; exact h.nsq_step k')
  have hrow := h.sum_ang_eq (p := Q 0) (by simp only [hQ, h₀]; decide) (i := 1) (j := m + 1)
    (by omega) fun k h₁ h₂ ↦
      hdots _ _ (hdist 0 k (by omega) (by omega)) (hdist 0 (k + 1) (by omega) (by omega))
  have hnsq : ∀ z w, nsq (z - w) = nsq (w - z) := fun z w ↦ by
    simp only [nsq, dot, Prod.fst_sub, Prod.snd_sub]; ring
  have htop := h.sum_ang_eq (p := Q (m + 1)) (by simp only [hQ, h₁]; decide) (i := 0) (j := m)
    (by omega) fun k h₁ h₂ ↦ hdots _ _ (by rw [hnsq]; exact hdist k (m + 1) (by omega) le_rfl)
      (by rw [hnsq]; exact hdist (k + 1) (m + 1) (by omega) le_rfl)
  have e₁ : mid (A 1) (d 1) - Q 0 = chord (b 0) (d 0) := hstep 0
  have e₂ : mid (A m) (d m) - Q (m + 1) = -chord (b m) (d m) := by rw [← hstep m, neg_sub]
  have e₃ : mid (A (m + 1)) (d (m + 1)) - Q 0 = (2 * k, 0) := by
    simp only [hQ, h₀, h₁]; exact Prod.ext (by simp) (by simp)
  have e₄ : mid (A 0) (d 0) - Q (m + 1) = (-(2 * k), 0) := by
    simp only [hQ, h₀, h₁]; exact Prod.ext (by simp) (by simp)
  have r₁ : ∀ j, 0 < j → j < m + 1 → ¬OnRay (Q 0) (mid (A j) (d j)) := fun j q₁ q₂ o ↦ by
    have o₁ := o.1
    have o₂ := o.2
    simp only [hQ, h₀] at o₁ o₂
    have := hfree j q₁ q₂ o₁
    omega
  have r₂ : ∀ j, 0 < j → j < m + 1 → ¬OnRay (Q (m + 1)) (mid (A j) (d j)) := fun j q₁ q₂ o ↦ by
    have o₁ := o.1
    have o₂ := o.2
    simp only [hQ, h₁] at o₁ o₂
    have := hfree j q₁ q₂ o₁
    omega
  have r₃ : OnRay (Q 0) (mid (A (m + 1)) (d (m + 1))) ↔ 0 < k := by
    simp only [hQ, h₀, h₁, OnRay, true_and]; omega
  have r₄ : OnRay (Q (m + 1)) (mid (A 0) (d 0)) ↔ k < 0 := by
    simp only [hQ, h₀, h₁, OnRay, true_and]; omega
  have s₁ : ∑ j ∈ Ico 1 (m + 1), (if OnRay (Q 0) (mid (A j) (d j)) then -(dir (d j)).2 else 0) =
      0 := sum_eq_zero fun j hj ↦ by
    rw [mem_Ico] at hj; exact ite_eq_right (r₁ j (by omega) (by omega))
  have s₂ : ∑ j ∈ Ico 0 m, (if OnRay (Q (m + 1)) (mid (A j) (d j)) then -(dir (d j)).2 else 0) =
      if k < 0 then 1 else 0 := by
    rw [sum_eq_sum_Ico_succ_bot (by omega : 0 < m), sum_eq_zero, add_zero]
    · by_cases c : k < 0
      · rw [ite_eq_left (r₄.2 c), ite_eq_left c, hd₀]; decide
      · rw [ite_eq_right fun o ↦ c (r₄.1 o), ite_eq_right c]
    · intro j hj
      rw [mem_Ico] at hj; exact ite_eq_right (r₂ j (by omega) (by omega))
  have t₂ : ¬(OnRay (Q (m + 1)) (mid (A m) (d m)) ∧ 0 < (dir (d m)).2) :=
    fun o ↦ r₂ m (by omega) (by omega) o.1
  have hexit : (dir (ex (b m) (d m))).2 = -(dir (d (m + 1))).2 := by
    rw [(h m).2, dir_add_two]; simp
  have hv₁ : (dir (d (m + 1))).2 ≠ 0 := by rcases hd₁ with e | e <;> rw [e] <;> decide
  have hv₀ : (dir (d 0)).2 ≠ 0 := by rw [hd₀]; decide
  have hrow' : row Q 0 (m + 1) = ∑ k ∈ Ico 1 (m + 1), ang (mid (A k) (d k) - Q 0)
      (mid (A (k + 1)) (d (k + 1)) - Q 0) := rfl
  have htop' : ∑ i ∈ range m, ang (Q i - Q (m + 1)) (Q (i + 1) - Q (m + 1)) =
      ∑ k ∈ Ico 0 m, ang (mid (A k) (d k) - Q (m + 1))
        (mid (A (k + 1)) (d (k + 1)) - Q (m + 1)) := by rw [← range_eq_Ico]
  rw [e₁, e₃, s₁, heading_chord _ _ hv₀, ite_eq_right (fun o ↦ r₁ 1 (by omega) (by omega) o.1)]
    at hrow
  rw [e₂, e₄, s₂, heading_neg_chord _ _ (by rw [hexit]; simpa using hv₁), hexit,
    ite_eq_right t₂] at htop
  simp only [r₃, r₄] at hrow htop
  rw [hd₀] at hrow htop
  rw [hL, hrow', htop', hrow, htop] at key
  have hπ := pi_pos
  have d3 : (dir 3).2 = -1 := by decide
  have d1 : (dir 1).2 = 1 := by decide
  have goal : ((turning b (m + 1) : ℤ) : ℝ) =
      ((if d (m + 1) = 1 then (if 0 < k then -2 else 2) else 4 : ℤ) : ℝ) := by
    apply mul_right_cancel₀ hπ.ne'
    rcases lt_or_gt_of_ne hk with hk' | hk'
    · rw [heading_west (z := (2 * k, 0)) (show 2 * k < 0 by omega) rfl,
        heading_east (z := (-(2 * k), 0)) (show 0 < -(2 * k) by omega) rfl] at key
      rcases hd₁ with e | e <;> simp only [e, d1, d3, hk', not_lt.2 hk'.le] at key ⊢ <;>
        norm_num at key ⊢ <;> apply mul_right_cancel₀ hπ.ne' <;> linarith
    · rw [heading_east (z := (2 * k, 0)) (show 0 < 2 * k by omega) rfl,
        heading_west (z := (-(2 * k), 0)) (show -(2 * k) < 0 by omega) rfl] at key
      rcases hd₁ with e | e <;> simp only [e, d1, d3, hk', not_lt.2 hk'.le] at key ⊢ <;>
        norm_num at key ⊢
      · linarith
      · apply mul_right_cancel₀ hπ.ne'
        linarith
  exact_mod_cast goal

end Walk
end StatMech.Tiles
