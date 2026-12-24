module

public import StatMech.FK.Tiles.Points
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Small arcs of a regular diagram

* `Diagram.SmallArc`: a small strand between two walls, with its lift to the plane. The first side
  is the lower side of the tile `(0, 0)`, and the wall is horizontal.
* `Diagram.SmallArc.turning`: it turns by two quarters if both ends are on one bank of the wall, and
  by four if it goes around a tip.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

/-! ### Mirror images in the plane -/

/-- The mirror image of a side. -/
def flipSide (q : Fin 4) : Fin 4 := ![2, 1, 0, 3] q

private theorem flip_facts : ∀ (b : Bool) (q : Fin 4),
    dir (ex (!b) (flipSide q)) = (-(dir (ex b q)).1, (dir (ex b q)).2) ∧
      flipSide (ex b q + 2) = ex (!b) (flipSide q) + 2 ∧
        dir (flipSide q) = (-(dir q).1, (dir q).2) := by decide

variable {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ} {k : ℤ}

theorem Walk.mirror (h : Walk A d b) :
    Walk (fun j ↦ (-(A j).1, (A j).2)) (fun j ↦ flipSide (d j)) fun j ↦ !b j := fun j ↦ by
  obtain ⟨e₁, e₂, -⟩ := flip_facts (b j) (d j)
  simp only [e₁, (h j).1, (h j).2]
  refine ⟨Prod.ext ?_ ?_, e₂⟩
  · simp only [Prod.fst_add]; ring
  · simp only [Prod.snd_add]

theorem mid_mirror (t : ℤ × ℤ) (q : Fin 4) :
    mid (-t.1, t.2) (flipSide q) = (-(mid t q).1, (mid t q).2) := by
  simp only [mid, (flip_facts true q).2.2]
  exact Prod.ext (by simp only; ring) rfl

theorem turning_mirror (b : ℕ → Bool) (n : ℕ) : turning (fun j ↦ !b j) n = -turning b n := by
  rw [turning, turning, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ ↦ by cases b j <;> rfl

private theorem turning_east (h : Walk A d b) (hn : 0 < n)
    (hs : ∀ i j, i < j → j ≤ n → (i ≠ 0 ∨ j ≠ n ∨ k ≠ 0) → mid (A i) (d i) ≠ mid (A j) (d j))
    (h₀ : A 0 = (0, 0)) (hd₀ : d 0 = 3)
    (h₁ : (A n = (k, -1) ∧ d n = 1) ∨ (A n = (k, 0) ∧ d n = 3)) (hk : d n = 1 → k ≠ 0)
    (hfree : ∀ j, 0 < j → j < n → (mid (A j) (d j)).2 = -1 →
      (mid (A j) (d j)).1 < 0 ∧ (mid (A j) (d j)).1 < 2 * k) :
    turning b n = if d n = 1 then (if 0 < k then -2 else 2) else 4 := by
  have hm₀ : mid (A 0) (d 0) = (0, -1) := by rw [h₀, hd₀]; decide
  by_cases hk₀ : k = 0
  · subst hk₀
    obtain ⟨hA, hd⟩ := h₁.resolve_left fun h' ↦ hk h'.2 rfl
    have hn₃ : 3 ≤ n := by
      have f : ∀ (b b' : Bool) (q : Fin 4), dir (ex b q) ≠ 0 ∧
          dir (ex b q) + dir (ex b' (ex b q + 2)) ≠ 0 := by decide
      by_contra hc
      obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      · have e := (h 0).1
        rw [zero_add, hA, h₀] at e
        exact (f (b 0) (b 0) (d 0)).1 (by simpa using e.symm)
      · have e := (h 1).1
        rw [show 1 + 1 = 2 from rfl, hA, (h 0).1, (h 0).2, h₀, add_assoc] at e
        exact (f (b 0) (b 1) (d 0)).2 (by simpa using e.symm)
    have key := h.turning_closed hn₃ (hA.trans h₀.symm) (hd.trans hd₀.symm)
      (fun i j h₁ h₂ h₃ ↦ hs i j h₁ h₂ (h₃.imp_right .inl)) (by rw [hd₀]; decide)
    rw [key, sum_eq_zero fun j hj ↦ ?_, hd₀, hd]
    · decide
    · refine ite_eq_right fun o ↦ ?_
      rw [hm₀] at o
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · rw [hm₀] at o; exact absurd o.2 (by decide)
      · have := (hfree j hj' (mem_range.1 hj) o.1).1
        have := o.2
        simp only at this
        omega
  · refine h.turning_arc (fun i j h₁ h₂ ↦ hs i j h₁ h₂ (.inr (.inr hk₀))) hm₀ hd₀ hk₀ hn ?_
      (h₁.imp (·.2) (·.2)) hfree
    rcases h₁ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] <;> exact Prod.ext (by simp [mid, dir]) rfl

/-- **The turning of an arc**, if the wall is long on one side. -/
theorem Walk.turning_of_long (h : Walk A d b) (hn : 0 < n)
    (hs : ∀ i j, i < j → j ≤ n → (i ≠ 0 ∨ j ≠ n ∨ k ≠ 0) → mid (A i) (d i) ≠ mid (A j) (d j))
    (h₀ : A 0 = (0, 0)) (hd₀ : d 0 = 3)
    (h₁ : (A n = (k, -1) ∧ d n = 1) ∨ (A n = (k, 0) ∧ d n = 3)) (hk : d n = 1 → k ≠ 0)
    (hfree : (∀ j, 0 < j → j < n → (mid (A j) (d j)).2 = -1 →
      (mid (A j) (d j)).1 < 0 ∧ (mid (A j) (d j)).1 < 2 * k) ∨
      ∀ j, 0 < j → j < n → (mid (A j) (d j)).2 = -1 →
        0 < (mid (A j) (d j)).1 ∧ 2 * k < (mid (A j) (d j)).1) :
    (d n = 1 → turning b n = if 0 < k then -2 else 2) ∧
      (d n = 3 → turning b n = 4 ∨ turning b n = -4) := by
  rcases hfree with hfree | hfree
  · have key := turning_east h hn hs h₀ hd₀ h₁ hk hfree
    exact ⟨fun e ↦ by rw [key, ite_eq_left e], fun e ↦ .inl (by rw [key, e]; rfl)⟩
  · have key := turning_east (k := -k) h.mirror hn (fun i j h₁ h₂ h₃ e ↦ ?_)
      (by simp only [h₀]; rfl) (by simp only [hd₀]; rfl) ?_ (fun e ↦ ?_) fun j h₁ h₂ e ↦ ?_
    · rw [turning_mirror] at key
      constructor
      · intro e
        have := hk e
        rw [e, ite_eq_left (by rfl)] at key
        split_ifs at key ⊢ <;> omega
      · intro e
        rw [e, ite_eq_right (by decide)] at key
        exact .inr (by omega)
    · rw [mid_mirror, mid_mirror, Prod.ext_iff] at e
      exact hs i j h₁ h₂ (by omega) (Prod.ext (by have := e.1; simp only at this; omega) e.2)
    · rcases h₁ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact .inl ⟨by simp only [e₁], by simp only [e₂]; rfl⟩
      · exact .inr ⟨by simp only [e₁], by simp only [e₂]; rfl⟩
    · have : ∀ q, flipSide q = 1 → q = 1 := by decide
      have := hk (this _ e)
      omega
    · rw [mid_mirror] at e ⊢
      have := hfree j h₁ h₂ e
      simp only
      omega

/-! ### Small arcs -/

theorem along_zero (f : Flag M) : along f 0 = f := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [along, move]

namespace Diagram

variable [NeZero M] {lam : ℝ} {r : ℕ} {D : Diagram M} {σ : Tile M → Bool} {f : Flag M}

omit [NeZero M] in
/-- All sides between two wall sides of one fragment are walls. -/
theorem Regular.wall_between (hD : D.Regular r) {s : ℤ} (hs : s ∈ ({1, -1} : Finset ℤ)) {m : ℕ}
    (hm : m ≤ 4 * r) (hf : D.wall f = true) (h : D.wall (along f (s * m)) = true) {i : ℕ}
    (hi : i ≤ m) : D.wall (along f (s * i)) = true := by
  induction m generalizing f i with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ m ih =>
    cases hw : D.wall (along f s)
    · rw [hD.gap f hf s hs hw (m + 1) (by omega) hm] at h
      exact absurd h (by simp)
    · rcases i with _ | i
      · simpa [along_zero] using hf
      · have := ih (by omega) hw (i := i)
          (by rw [along_add]; convert h using 3; push_cast; ring) (by omega)
        rw [along_add] at this
        convert this using 3; push_cast; ring

/-- A small strand from the wall side `f`, without marked steps, and its lift to the plane. The
other end is `along f k` or the other side of `along f k`. -/
structure SmallArc (D : Diagram M) (r : ℕ) (σ : Tile M → Bool) (f : Flag M) (A : ℕ → ℤ × ℤ)
    (d : ℕ → Fin 4) (b : ℕ → Bool) (n : ℕ) (k : ℤ) : Prop where
  reg : D.Regular r
  runs : D.Runs σ f n
  wall : D.wall f = true
  free : ∀ g ∈ D.strand σ f, D.source g = none
  small : Small r (D.strand σ f)
  lift : Lifted σ f f A d b
  start : A 0 = (0, 0)
  side : d 0 = 3
  last : (A (n - 1) = (k, 0) ∧ ex (b (n - 1)) (d (n - 1)) = 3) ∨
    (A (n - 1) = (k, -1) ∧ ex (b (n - 1)) (d (n - 1)) = 1)

omit [NeZero M] in
theorem Runs.wall_last (h : D.Runs σ f n) (hf : D.wall f = true) :
    D.wall (pass σ (run σ f (n - 1))) = true := by
  rcases h.ends with ⟨-, e⟩ | ⟨e, -⟩
  · exact e
  · rw [e] at hf; exact absurd hf (by simp)

theorem Runs.last_mem (h : D.Runs σ f n) : pass σ (run σ f (n - 1)) ∈ D.strand σ f := by
  have := h.pos
  exact h.mem_iff.2 ⟨n - 1, by omega, .inr rfl⟩

theorem exists_smallArc (hD : D.Regular r) (hf : D.wall f = true)
    (hS : ∀ g ∈ D.strand σ f, D.source g = none) (hs : Small r (D.strand σ f)) :
    ∃ A d b n k, D.SmallArc r σ f A d b n k := by
  obtain ⟨n, hn⟩ := exists_runs (σ := σ) hD.wall_opp (.inl hf)
  obtain ⟨A, d, b, hl, hA, hd⟩ := exists_lifted σ (lift_zero f)
  have hpos := hn.pos
  have hr := hD.pos
  have hM := hD.size
  have hw := hl.window hM hs (n := n) (fun j hj ↦ hn.mem_iff.2 ⟨j, hj, .inl rfl⟩) hpos
    (j := n - 1) (by omega)
  rw [hA, abs_lt, abs_lt] at hw
  obtain ⟨a, c, ha, hc, e⟩ := hs f mem_strand_self _ hn.last_mem
  obtain ⟨k, hk, e'⟩ := hD.straight f _ hf (hn.wall_last hf)
    ⟨a, c, by push_cast; omega, by push_cast; omega, e⟩
  rw [abs_le] at hk
  refine ⟨A, d, b, n, k, hD, hn, hf, hS, hs, hl, hA, hd, ?_⟩
  rw [hl.pass_eq, along_eq_lift, opp_lift] at e'
  rcases e' with e' | e'
  · exact .inl (lift_inj e' (by simp only; rw [abs_lt]; omega) (by simp only; rw [abs_lt]; omega))
  · have e₁ : ((k, 0) : ℤ × ℤ) + dir 3 = (k, -1) := Prod.ext (by simp [dir]) (by simp [dir])
    rw [e₁] at e'
    exact .inr (lift_inj e' (by simp only; rw [abs_lt]; omega) (by simp only; rw [abs_lt]; omega))

namespace SmallArc

theorem window (h : D.SmallArc r σ f A d b n k) {j : ℕ} (hj : j < n) :
    |(A j).1| < r ∧ |(A j).2| < r := by
  have := h.lift.window h.reg.size h.small (n := n)
    (fun j hj ↦ h.runs.mem_iff.2 ⟨j, hj, .inl rfl⟩) h.runs.pos hj
  rw [h.start] at this
  simpa using this

theorem abs_lt (h : D.SmallArc r σ f A d b n k) : |k| < r := by
  have hn := h.runs.pos
  have := (h.window (j := n - 1) (by omega)).1
  rcases h.last with ⟨e, -⟩ | ⟨e, -⟩ <;> rwa [e] at this

/-- The two kinds of arcs. -/
theorem ends (h : D.SmallArc r σ f A d b n k) :
    (A n = (k, -1) ∧ d n = 1 ∧ pass σ (run σ f (n - 1)) = along f k) ∨
      (A n = (k, 0) ∧ d n = 3 ∧ pass σ (run σ f (n - 1)) = opp (along f k)) := by
  have hn := h.runs.pos
  have e := h.lift.walk (n - 1)
  rw [show n - 1 + 1 = n by omega] at e
  rw [h.lift.pass_eq, opp_along_eq_lift, along_eq_lift]
  rcases h.last with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] at e <;> rw [e₁, e₂, e.1, e.2]
  · exact .inl ⟨Prod.ext (by simp [dir]) (by simp [dir]), rfl, rfl⟩
  · exact .inr ⟨Prod.ext (by simp [dir]) (by simp [dir]), rfl, rfl⟩

theorem wall_last (h : D.SmallArc r σ f A d b n k) : D.wall (along f k) = true := by
  have := h.runs.wall_last h.wall
  rcases h.ends with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] at this
  · exact this
  · rwa [h.reg.wall_opp] at this

/-- The arc meets the line of the wall in gaps only. -/
theorem inner (h : D.SmallArc r σ f A d b n k) {j : ℕ} (hj₀ : 0 < j) (hj : j < n) {x : ℤ}
    (e : mid (A j) (d j) = (2 * x, -1)) : D.wall (along f x) = false ∧ |x| < r := by
  constructor
  · have e' : mid (A j) (d j) = mid (x, 0) 3 :=
      e.trans (Prod.ext (by simp [mid, dir]) (by simp [mid, dir]))
    rw [along_eq_lift]
    rcases h.lift.meet e' with e₁ | e₁ <;> rw [e₁]
    · exact h.runs.wall_run h.reg.wall_opp hj₀ hj
    · rw [h.reg.wall_opp]; exact h.runs.wall_run h.reg.wall_opp hj₀ hj
  · obtain ⟨x', e₂, e₃⟩ := mid_even (y := 0) (by rw [e]; rfl)
    rw [e] at e₂
    simp only at e₂
    have := (h.window hj).1
    rcases e₃ with ⟨-, e₃⟩ | ⟨-, e₃⟩ <;> rw [e₃] at this <;> rwa [show x = x' by omega]

theorem between (h : D.SmallArc r σ f A d b n k) {x : ℤ}
    (hx : (0 ≤ x ∧ x ≤ k) ∨ (k ≤ x ∧ x ≤ 0)) : D.wall (along f x) = true := by
  have hk := h.abs_lt
  have hw := h.wall_last
  rw [_root_.abs_lt] at hk
  rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have := h.reg.wall_between (s := 1) (by simp) (m := k.toNat) (by omega) h.wall
      (by rwa [one_mul, Int.toNat_of_nonneg (by omega)]) (i := x.toNat) (by omega)
    rwa [one_mul, Int.toNat_of_nonneg h₁] at this
  · have := h.reg.wall_between (s := -1) (by simp) (m := (-k).toNat) (by omega) h.wall
      (by rwa [Int.toNat_of_nonneg (by omega), neg_one_mul, neg_neg]) (i := (-x).toNat) (by omega)
    rwa [Int.toNat_of_nonneg (by omega), neg_one_mul, neg_neg] at this

theorem ne_zero (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) : k ≠ 0 := by
  rintro rfl
  rcases h.ends with ⟨-, -, e⟩ | ⟨-, e, -⟩
  · rw [along_zero] at e
    exact Runs.run_ne_pass h.reg.even 0 (n - 1) e.symm
  · rw [hd] at e; exact absurd e (by decide)

theorem mid_ne (h : D.SmallArc r σ f A d b n k) {i j : ℕ} (hij : i < j) (hj : j ≤ n)
    (hne : i ≠ 0 ∨ j ≠ n ∨ k ≠ 0) : mid (A i) (d i) ≠ mid (A j) (d j) := by
  intro e
  rcases Nat.lt_or_ge j n with hj' | hj'
  · exact hij.ne (h.runs.inj i j (by omega) hj' (h.lift.inj h.reg.even e))
  · obtain rfl : j = n := by omega
    have hm : mid (A j) (d j) = (2 * k, -1) := by
      rcases h.ends with ⟨e₁, e₂, -⟩ | ⟨e₁, e₂, -⟩ <;> rw [e₁, e₂] <;>
        exact Prod.ext (by simp [mid, dir]) rfl
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hm, h.start, h.side] at e
      have := (Prod.ext_iff.1 e).1
      simp [mid, dir] at this
      omega
    · have := (h.inner hi hij (e.trans hm)).1
      rw [h.wall_last] at this
      exact absurd this (by simp)

/-- **The turning of a small arc.** -/
theorem turning (h : D.SmallArc r σ f A d b n k) :
    (d n = 1 → turning b n = if 0 < k then -2 else 2) ∧
      (d n = 3 → StatMech.Tiles.turning b n = 4 ∨ StatMech.Tiles.turning b n = -4) := by
  have hr := h.reg.pos
  refine h.lift.walk.turning_of_long h.runs.pos (fun i j h₁ h₂ h₃ ↦ h.mid_ne h₁ h₂ h₃) h.start
    h.side (h.ends.imp (fun e ↦ ⟨e.1, e.2.1⟩) fun e ↦ ⟨e.1, e.2.1⟩) h.ne_zero ?_
  have key : ∀ j, 0 < j → j < n → (mid (A j) (d j)).2 = -1 → ∃ x, (mid (A j) (d j)).1 = 2 * x ∧
      D.wall (along f x) = false ∧ |x| < r ∧ ¬(0 ≤ x ∧ x ≤ k) ∧ ¬(k ≤ x ∧ x ≤ 0) := by
    intro j h₁ h₂ e
    obtain ⟨x, e₂, -⟩ := mid_even (y := 0) (by rw [e]; rfl)
    obtain ⟨h₃, h₄⟩ := h.inner h₁ h₂ (Prod.ext e₂ e)
    refine ⟨x, e₂, h₃, h₄, fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [h.between (.inl hx)] at h₃; exact absurd h₃ (by simp)
    · rw [h.between (.inr hx)] at h₃; exact absurd h₃ (by simp)
  refine (h.reg.long f h.wall).imp (fun hl j h₁ h₂ e ↦ ?_) fun hl j h₁ h₂ e ↦ ?_
  · obtain ⟨x, e₂, h₃, h₄, h₅, h₆⟩ := key j h₁ h₂ e
    rw [_root_.abs_lt] at h₄
    have : x < 0 := by
      by_contra hc
      have := hl x.toNat (by omega)
      rw [Int.toNat_of_nonneg (by omega), h₃] at this
      exact absurd this (by simp)
    omega
  · obtain ⟨x, e₂, h₃, h₄, h₅, h₆⟩ := key j h₁ h₂ e
    rw [_root_.abs_lt] at h₄
    have : 0 < x := by
      by_contra hc
      have := hl (-x).toNat (by omega)
      rw [Int.toNat_of_nonneg (by omega), neg_neg, h₃] at this
      exact absurd this (by simp)
    omega

/-- An arc around a tip crosses a gap of the wall. -/
theorem crosses (h : D.SmallArc r σ f A d b n k) (hd : d n = 3) :
    ∃ x : ℤ, |x| < r ∧ D.wall (along f x) = false := by
  by_contra hc
  push Not at hc
  have hn := h.runs.pos
  have up : ∀ j < n, 0 ≤ (A j).2 := by
    intro j hj
    induction j with
    | zero => rw [h.start]
    | succ j ih =>
      have ih := ih (by omega)
      by_contra hneg
      have e := (h.lift.walk j).1
      have h₂ := (Prod.ext_iff.1 e).2
      simp only [Prod.snd_add] at h₂
      rcases dir_cases (ex (b j) (d j)) with ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨e'', e'⟩ <;>
        rw [e'] at h₂ <;> simp only at h₂ <;> try omega
      have e₃ := h.lift.walk.mid_succ j
      obtain ⟨h₃, h₄⟩ := h.inner (j := j + 1) (by omega) hj (x := (A j).1)
        (by rw [e₃, e'']; exact Prod.ext (by simp [mid, dir]) (by simp [mid, dir]; omega))
      exact hc _ h₄ h₃
  have := up (n - 1) (by omega)
  rcases h.last with ⟨e₁, e₂⟩ | ⟨e₁, -⟩
  · rcases h.ends with ⟨-, e, -⟩ | ⟨e₃, -⟩
    · rw [hd] at e; exact absurd e (by decide)
    · have e := (h.lift.walk (n - 1)).1
      rw [show n - 1 + 1 = n by omega, e₁, e₂, e₃] at e
      have := (Prod.ext_iff.1 e).2
      simp [dir] at this
  · rw [e₁] at this
    simp at this

end SmallArc
end Diagram
end StatMech.Tiles
