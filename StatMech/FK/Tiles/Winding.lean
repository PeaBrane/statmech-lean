module

public import StatMech.FK.Tiles.Turning
import Mathlib.Tactic.LinearCombination

/-!
# Winding numbers of strands in the plane

The crossings of a ray to the east, counted with signs, for a strand in the plane.

* `Loop.wind_corner`: the winding number of a simple closed strand is `0` or one quarter of its
  turning, at every corner.
* `wind_east`, `wind_north`, `Loop.wind_north`: it does not change across a side which is not met.
* `exists_of_wind_ne`: it is zero outside the smallest box around the strand.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tiles

/-- The corner `w`, the lower left corner of the tile `w`, with all lengths doubled. -/
def corner (w : ℤ × ℤ) : ℤ × ℤ := (2 * w.1 - 1, 2 * w.2 - 1)

theorem dir_cases : ∀ q : Fin 4, (q = 0 ∧ dir q = (1, 0)) ∨ (q = 1 ∧ dir q = (0, 1)) ∨
    (q = 2 ∧ dir q = (-1, 0)) ∨ (q = 3 ∧ dir q = (0, -1)) := by decide

variable {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool}

/-- The crossings of the ray to the east of `p`: `1` upwards and `-1` downwards. -/
def wind (A : ℕ → ℤ × ℤ) (d : ℕ → Fin 4) (I : Finset ℕ) (p : ℤ × ℤ) : ℤ :=
  ∑ j ∈ I, if OnRay p (mid (A j) (d j)) then -(dir (d j)).2 else 0

theorem mid_even {t : ℤ × ℤ} {q : Fin 4} {y : ℤ} (h : (mid t q).2 = 2 * y - 1) :
    ∃ x, (mid t q).1 = 2 * x ∧ ((q = 3 ∧ t = (x, y)) ∨ (q = 1 ∧ t = (x, y - 1))) := by
  obtain ⟨t₁, t₂⟩ := t
  simp only [mid] at h ⊢
  rcases dir_cases q with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] at h ⊢ <;>
    simp only at h ⊢
  · omega
  · exact ⟨t₁, by ring, .inr ⟨trivial, Prod.ext rfl (by simp only; omega)⟩⟩
  · omega
  · exact ⟨t₁, by ring, .inl ⟨trivial, Prod.ext rfl (by simp only; omega)⟩⟩

theorem wind_east {I : Finset ℕ} {x y : ℤ} (h : ∀ j ∈ I, mid (A j) (d j) ≠ (2 * x, 2 * y - 1)) :
    wind A d I (corner (x + 1, y)) = wind A d I (corner (x, y)) := by
  refine sum_congr rfl fun j hj ↦ ?_
  have : OnRay (corner (x + 1, y)) (mid (A j) (d j)) ↔ OnRay (corner (x, y)) (mid (A j) (d j)) := by
    simp only [OnRay, corner]
    refine and_congr_right fun e ↦ ?_
    obtain ⟨x', e', -⟩ := mid_even e
    have : x' ≠ x := fun e'' ↦ h j hj (Prod.ext (by rw [e', e'']) e)
    omega
  simp only [this]

namespace Walk

theorem prev (h : Walk A d b) (j : ℕ) : A j = A (j + 1) + dir (d (j + 1)) := by
  rw [(h j).1, (h j).2, dir_add_two, add_neg_cancel_right]

/-- The strand enters or leaves the half row to the east of a tile. -/
private theorem row_step (h : Walk A d b) (j : ℕ) (x y : ℤ) :
    ((if (A (j + 1)).2 = y ∧ x ≤ (A (j + 1)).1 then 1 else 0) -
      if (A j).2 = y ∧ x ≤ (A j).1 then 1 else 0 : ℤ) =
      (if OnRay (corner (x, y)) (mid (A (j + 1)) (d (j + 1))) then -(dir (d (j + 1))).2 else 0) -
        (if OnRay (corner (x, y + 1)) (mid (A (j + 1)) (d (j + 1))) then -(dir (d (j + 1))).2
          else 0) +
        if mid (A (j + 1)) (d (j + 1)) = (2 * x - 1, 2 * y) then -(dir (d (j + 1))).1 else 0 := by
  rw [h.prev j]
  generalize A (j + 1) = t
  generalize d (j + 1) = q
  obtain ⟨t₁, t₂⟩ := t
  simp only [OnRay, corner, mid, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
  rcases dir_cases q with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
    simp only [e] <;> split_ifs <;> omega

private theorem line_step (h : Walk A d b) (j : ℕ) (y : ℤ) :
    ((if y ≤ (A (j + 1)).2 then 1 else 0) - if y ≤ (A j).2 then 1 else 0 : ℤ) =
      if (mid (A (j + 1)) (d (j + 1))).2 = 2 * y - 1 then -(dir (d (j + 1))).2 else 0 := by
  rw [h.prev j]
  generalize A (j + 1) = t
  generalize d (j + 1) = q
  obtain ⟨t₁, t₂⟩ := t
  simp only [mid, Prod.snd_add]
  rcases dir_cases q with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
    simp only [e] <;> split_ifs <;> omega

private theorem sum_Ico_one (F : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Ico 1 (n + 1), F j = ∑ j ∈ range n, F (j + 1) := by
  rw [sum_Ico_eq_sum_range]
  exact sum_congr (by simp) fun j _ ↦ by rw [add_comm]

/-- **Conservation**: the change of the winding number across a vertical side, for the sides
`1, …, n`. -/
theorem wind_north (h : Walk A d b) {n : ℕ} {x y : ℤ}
    (hs : ∀ j ∈ Ico 1 (n + 1), mid (A j) (d j) ≠ (2 * x - 1, 2 * y)) :
    wind A d (Ico 1 (n + 1)) (corner (x, y + 1)) = wind A d (Ico 1 (n + 1)) (corner (x, y)) +
      (if (A 0).2 = y ∧ x ≤ (A 0).1 then 1 else 0) -
        if (A n).2 = y ∧ x ≤ (A n).1 then 1 else 0 := by
  have key := sum_range_sub (fun j ↦ (if (A j).2 = y ∧ x ≤ (A j).1 then 1 else 0 : ℤ)) n
  rw [sum_congr rfl fun j _ ↦ h.row_step j x y, sum_add_distrib, sum_sub_distrib] at key
  rw [sum_eq_zero fun j hj ↦ ite_eq_right
    (hs (j + 1) (mem_Ico.2 ⟨by omega, by have := mem_range.1 hj; omega⟩)), add_zero] at key
  simp only [wind, sum_Ico_one]
  linarith

/-- The winding number is zero outside the smallest box around the strand. -/
theorem exists_of_wind_ne (h : Walk A d b) {n : ℕ} (hn : (A n).2 = (A 0).2) {w : ℤ × ℤ}
    (hw : wind A d (Ico 1 (n + 1)) (corner w) ≠ 0) :
    (∃ i ≤ n, w.1 ≤ (A i).1) ∧ (∃ i ≤ n, (A i).1 < w.1) ∧ (∃ i ≤ n, w.2 ≤ (A i).2) ∧
      ∃ i ≤ n, (A i).2 < w.2 := by
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hw
  have hray : OnRay (corner (w₁, w₂)) (mid (A i) (d i)) := by
    by_contra hc
    exact hne (ite_eq_right hc)
  rw [mem_Ico] at hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨x, e₁, e₂⟩ := mid_even hray.1
  have hx := hray.2
  rw [e₁] at hx
  simp only [corner] at hx
  have hp := h.prev j
  refine ⟨⟨j + 1, by omega, ?_⟩, ?_, ?_, ?_⟩
  · rcases e₂ with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp only <;> omega
  · by_contra hc
    push Not at hc
    apply hw
    have key := sum_range_sub (fun j ↦ (if w₂ ≤ (A j).2 then 1 else 0 : ℤ)) n
    rw [sum_congr rfl fun j _ ↦ h.line_step j w₂, hn, sub_self] at key
    rw [wind, sum_Ico_one]
    refine Eq.trans ?_ key
    refine sum_congr rfl fun j' hj' ↦ ?_
    have hj' := mem_range.1 hj'
    have : OnRay (corner (w₁, w₂)) (mid (A (j' + 1)) (d (j' + 1))) ↔
        (mid (A (j' + 1)) (d (j' + 1))).2 = 2 * w₂ - 1 := by
      refine and_iff_left_of_imp fun e ↦ ?_
      obtain ⟨x', e₁', e₂'⟩ := mid_even e
      have := hc (j' + 1) (by omega)
      rw [e₁']
      rcases e₂' with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at this <;>
        simp only [corner] at this ⊢ <;> omega
    simp only [this]
  · rcases e₂ with ⟨-, e⟩ | ⟨e', e⟩
    · exact ⟨j + 1, by omega, by rw [e]⟩
    · refine ⟨j, by omega, ?_⟩
      rw [hp, e, e', show dir 1 = (0, 1) from rfl]; simp
  · rcases e₂ with ⟨e', e⟩ | ⟨-, e⟩
    · refine ⟨j, by omega, ?_⟩
      rw [hp, e, e', show dir 3 = (0, -1) from rfl]; simp
    · exact ⟨j + 1, by omega, by rw [e]; simp⟩

end Walk

/-! ### Simple closed strands -/

/-- A simple closed strand of `n` steps in the plane. -/
structure Loop (A : ℕ → ℤ × ℤ) (d : ℕ → Fin 4) (b : ℕ → Bool) (n : ℕ) : Prop where
  walk : Walk A d b
  per : ∀ j, A (j + n) = A j ∧ d (j + n) = d j ∧ b (j + n) = b j
  pos : 0 < n
  inj : ∀ i j, i < n → j < n → mid (A i) (d i) = mid (A j) (d j) → i = j

private theorem sum_shift {F : ℕ → ℤ} {n : ℕ} (h : ∀ j, F (j + n) = F j) (i : ℕ) :
    ∑ j ∈ range n, F (j + i) = ∑ j ∈ range n, F j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e₁ := sum_range_succ (fun j ↦ F (j + i)) n
    have e₂ := sum_range_succ' (fun j ↦ F (j + i)) n
    have e₃ : F (n + i) = F (0 + i) := by rw [add_comm n, h, zero_add]
    have e₄ : ∀ j, F (j + 1 + i) = F (j + (i + 1)) := fun j ↦ by rw [add_assoc, add_comm 1 i]
    simp only [e₄] at e₂
    linarith

namespace Loop

variable {n : ℕ}

theorem three_le (h : Loop A d b n) : 3 ≤ n := by
  have h0 := h.pos
  have f : ∀ (b b' : Bool) (q : Fin 4), dir (ex b q) ≠ 0 ∧
      dir (ex b q) + dir (ex b' (ex b q + 2)) ≠ 0 := by decide
  by_contra hc
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · have e := (h.per 0).1
    rw [zero_add, (h.walk 0).1] at e
    exact (f (b 0) (b 0) (d 0)).1 (by simpa using e)
  · have e := (h.per 0).1
    rw [zero_add, (h.walk 1).1, (h.walk 0).1, (h.walk 0).2, add_assoc] at e
    exact (f (b 0) (b 1) (d 0)).2 (by simpa using e)

theorem mid_ne (h : Loop A d b n) (i₀ : ℕ) :
    SimpleSides (fun j ↦ A (j + i₀)) (fun j ↦ d (j + i₀)) n := by
  intro i j hij hj hne e
  have hA : Function.Periodic A n := fun j ↦ (h.per j).1
  have hd : Function.Periodic d n := fun j ↦ (h.per j).2.1
  simp only at e
  rw [← hA.map_mod_nat (i + i₀), ← hA.map_mod_nat (j + i₀), ← hd.map_mod_nat (i + i₀),
    ← hd.map_mod_nat (j + i₀)] at e
  have e' : i + i₀ ≡ j + i₀ [MOD n] :=
    h.inj _ _ (Nat.mod_lt _ h.pos) (Nat.mod_lt _ h.pos) e
  have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 e')
  omega

private theorem turning_at (h : Loop A d b n) {i : ℕ} (hv : (dir (d i)).2 ≠ 0) :
    turning b n = -4 * (dir (d i)).2 + 8 * wind A d (range n) (mid (A i) (d i)) := by
  have hw : Walk (fun j ↦ A (j + i)) (fun j ↦ d (j + i)) (fun j ↦ b (j + i)) := fun j ↦ by
    have := h.walk (j + i)
    rwa [show j + i + 1 = j + 1 + i by ring] at this
  have key := hw.turning_closed h.three_le (by simp only [zero_add]; rw [add_comm, (h.per i).1])
    (by simp only [zero_add]; rw [add_comm, (h.per i).2.1]) (h.mid_ne i) (by simpa using hv)
  simp only [zero_add] at key
  have e₁ : turning (fun j ↦ b (j + i)) n = turning b n :=
    sum_shift (F := fun j ↦ quarter (b j)) (fun j ↦ by rw [(h.per j).2.2]) i
  have e₂ := sum_shift (F := fun j ↦ if OnRay (mid (A i) (d i)) (mid (A j) (d j)) then
    -(dir (d j)).2 else 0) (fun j ↦ by rw [(h.per j).1, (h.per j).2.1]) i
  rw [e₁, e₂] at key
  exact key

private theorem vertical_cases {q : Fin 4} (h : (dir q).2 ≠ 0) :
    (dir q).2 = 1 ∨ (dir q).2 = -1 := by
  rcases dir_cases q with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h ⊢ <;> simp_all

private theorem vertical_of_odd {t : ℤ × ℤ} {q : Fin 4} {y : ℤ} (h : (mid t q).2 = 2 * y - 1) :
    (dir q).2 ≠ 0 := by
  obtain ⟨x, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := mid_even h <;> decide

private theorem odd_of_vertical {t : ℤ × ℤ} {q : Fin 4} (h : (dir q).2 ≠ 0) :
    ∃ y, (mid t q).2 = 2 * y - 1 := by
  rcases vertical_cases h with e | e
  · exact ⟨t.2 + 1, by rw [mid, e]; ring⟩
  · exact ⟨t.2, by rw [mid, e]; ring⟩

/-- **The turning of a simple closed strand is one full turn.** -/
theorem turning_eq (h : Loop A d b n) : turning b n = 4 ∨ turning b n = -4 := by
  have hne : ((range n).filter fun j ↦ (dir (d j)).2 ≠ 0).Nonempty := by
    have f : ∀ (b : Bool) (q : Fin 4), (dir q).2 = 0 → (dir (ex b q + 2)).2 ≠ 0 := by decide
    have := h.three_le
    by_cases c : (dir (d 0)).2 = 0
    · exact ⟨1, mem_filter.2 ⟨mem_range.2 (by omega), by rw [(h.walk 0).2]; exact f _ _ c⟩⟩
    · exact ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), c⟩⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image _ (fun j ↦ (mid (A j) (d j)).1) hne
  rw [mem_filter] at hi
  have key := h.turning_at hi.2
  have : wind A d (range n) (mid (A i) (d i)) = 0 := by
    refine sum_eq_zero fun j hj ↦ ite_eq_right fun o ↦ ?_
    obtain ⟨y, hy⟩ := odd_of_vertical (t := A i) hi.2
    have := hmax j (mem_filter.2 ⟨hj, vertical_of_odd (o.1.trans hy)⟩)
    exact absurd o.2 (not_lt.2 this)
  rw [this] at key
  rcases vertical_cases hi.2 with e | e <;> rw [e] at key <;> omega

/-- **The winding number of a simple closed strand** is `0` or a quarter of its turning. -/
theorem wind_corner (h : Loop A d b n) (w : ℤ × ℤ) :
    4 * wind A d (range n) (corner w) = 0 ∨
      4 * wind A d (range n) (corner w) = turning b n := by
  by_cases hne : ((range n).filter fun j ↦ OnRay (corner w) (mid (A j) (d j))).Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image _ (fun j ↦ (mid (A j) (d j)).1) hne
    rw [mem_filter] at hi
    obtain ⟨hi, hray⟩ := hi
    have hv := vertical_of_odd hray.1
    have key := h.turning_at hv
    have e : wind A d (range n) (corner w) =
        wind A d (range n) (mid (A i) (d i)) + -(dir (d i)).2 := by
      have : -(dir (d i)).2 = ∑ j ∈ range n, if j = i then -(dir (d j)).2 else 0 := by
        rw [sum_ite_eq' _ _ fun j ↦ -(dir (d j)).2, ite_eq_left hi]
      rw [this, wind, wind, ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      by_cases o : OnRay (corner w) (mid (A j) (d j))
      · have hm := hmin j (mem_filter.2 ⟨hj, o⟩)
        by_cases c : j = i
        · subst c
          rw [ite_eq_left o, ite_eq_right fun o' ↦ lt_irrefl _ o'.2, ite_eq_left rfl, zero_add]
        · have hne' : (mid (A i) (d i)).1 ≠ (mid (A j) (d j)).1 := fun e' ↦
            c (h.inj j i (mem_range.1 hj) (mem_range.1 hi)
              (Prod.ext e'.symm (o.1.trans hray.1.symm)))
          rw [ite_eq_left o, ite_eq_left ⟨o.1.trans hray.1.symm, lt_of_le_of_ne hm hne'⟩,
            ite_eq_right c, add_zero]
      · have o' : ¬OnRay (mid (A i) (d i)) (mid (A j) (d j)) := fun o' ↦
          o ⟨o'.1.trans hray.1, hray.2.trans o'.2⟩
        have c : j ≠ i := fun c ↦ o (c ▸ hray)
        rw [ite_eq_right o, ite_eq_right o', ite_eq_right c, add_zero]
    rcases vertical_cases hv with e' | e' <;> rw [e'] at key e <;>
      rcases h.turning_eq with t | t <;> omega
  · left
    rw [wind, sum_eq_zero, mul_zero]
    exact fun j hj ↦ ite_eq_right fun o ↦ hne ⟨j, mem_filter.2 ⟨hj, o⟩⟩

theorem wind_eq (h : Loop A d b n) (p : ℤ × ℤ) :
    wind A d (range n) p = wind A d (Ico 1 (n + 1)) p := by
  rw [wind, wind, Walk.sum_Ico_one]
  exact (sum_shift (F := fun j ↦ if OnRay p (mid (A j) (d j)) then -(dir (d j)).2 else 0)
    (fun j ↦ by rw [(h.per j).1, (h.per j).2.1]) 1).symm

theorem mid_mod (h : Loop A d b n) (j : ℕ) :
    ∃ i < n, mid (A j) (d j) = mid (A i) (d i) ∧ A j = A i := by
  have hA : Function.Periodic A n := fun j ↦ (h.per j).1
  have hd : Function.Periodic d n := fun j ↦ (h.per j).2.1
  exact ⟨j % n, Nat.mod_lt _ h.pos, by rw [hA.map_mod_nat, hd.map_mod_nat],
    (hA.map_mod_nat j).symm⟩

theorem wind_north (h : Loop A d b n) {x y : ℤ}
    (hs : ∀ j < n, mid (A j) (d j) ≠ (2 * x - 1, 2 * y)) :
    wind A d (range n) (corner (x, y + 1)) = wind A d (range n) (corner (x, y)) := by
  have e : A n = A 0 := by simpa using (h.per 0).1
  rw [h.wind_eq, h.wind_eq, h.walk.wind_north, e]
  · ring
  · intro j _
    obtain ⟨i, hi, e', -⟩ := h.mid_mod j
    rw [e']; exact hs i hi

theorem exists_of_wind_ne (h : Loop A d b n) {w : ℤ × ℤ}
    (hw : wind A d (range n) (corner w) ≠ 0) :
    (∃ i < n, w.1 ≤ (A i).1) ∧ (∃ i < n, (A i).1 < w.1) ∧ (∃ i < n, w.2 ≤ (A i).2) ∧
      ∃ i < n, (A i).2 < w.2 := by
  have e : A n = A 0 := by simpa using (h.per 0).1
  rw [h.wind_eq] at hw
  have g : ∀ p : ℤ × ℤ → Prop, (∃ i ≤ n, p (A i)) → ∃ i < n, p (A i) := fun p ⟨j, _, hj⟩ ↦ by
    obtain ⟨i, hi, -, e'⟩ := h.mid_mod j
    exact ⟨i, hi, e' ▸ hj⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.walk.exists_of_wind_ne (by rw [e]) hw
  exact ⟨g (fun t ↦ w.1 ≤ t.1) h₁, g (fun t ↦ t.1 < w.1) h₂, g (fun t ↦ w.2 ≤ t.2) h₃,
    g (fun t ↦ t.2 < w.2) h₄⟩

end Loop
end StatMech.Tiles
