module

public import StatMech.FK.Tiles.Local
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Strands below a small arc

* `Diagram.SmallArc.nested`: a strand which starts at a wall side between the two ends of a small
  arc ends between them, too.

The proof follows the winding number of the arc along the other strand. There are two versions,
which differ by one on the wall between the ends: `up` for the tiles above the wall and `low` for
those below.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram.SmallArc

variable {r : ℕ} {D : Diagram M} {σ : Tile M → Bool} {f : Flag M} {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4}
  {b : ℕ → Bool} {n : ℕ} {k : ℤ}

/-- The crossings of the ray to the east of a corner, with both ends of the arc. -/
def up (A : ℕ → ℤ × ℤ) (d : ℕ → Fin 4) (n : ℕ) (w : ℤ × ℤ) : ℤ :=
  wind A d (range (n + 1)) (corner w)

/-- The crossings of the ray to the east of a corner, without the ends of the arc. -/
def low (A : ℕ → ℤ × ℤ) (d : ℕ → Fin 4) (n : ℕ) (w : ℤ × ℤ) : ℤ := wind A d (Ico 1 n) (corner w)

theorem last_eq (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) :
    A n = (k, -1) ∧ pass σ (run σ f (n - 1)) = along f k := by
  have := h.ends.resolve_right fun h' ↦ by rw [hd] at h'; exact absurd h'.2.1 (by decide)
  exact ⟨this.1, this.2.2⟩

private theorem term_zero (h : D.SmallArc r σ f A d b n k) (w : ℤ × ℤ) :
    (if OnRay (corner w) (mid (A 0) (d 0)) then -(dir (d 0)).2 else 0) =
      if w.2 = 0 ∧ w.1 ≤ 0 then 1 else 0 := by
  rw [h.start, h.side]
  have : OnRay (corner w) (mid (0, 0) 3) ↔ w.2 = 0 ∧ w.1 ≤ 0 := by
    simp only [OnRay, corner, mid, dir]
    simp
    omega
  simp only [this]
  rfl

private theorem term_last (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) (w : ℤ × ℤ) :
    (if OnRay (corner w) (mid (A n) (d n)) then -(dir (d n)).2 else 0) =
      if w.2 = 0 ∧ w.1 ≤ k then -1 else 0 := by
  rw [(h.last_eq hd).1, hd]
  have : OnRay (corner w) (mid (k, -1) 1) ↔ w.2 = 0 ∧ w.1 ≤ k := by
    simp only [OnRay, corner, mid, dir]
    simp
    omega
  simp only [this]
  rfl

private theorem wind_eq_low (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) (w : ℤ × ℤ) :
    wind A d (Ico 1 (n + 1)) (corner w) = low A d n w + if w.2 = 0 ∧ w.1 ≤ k then -1 else 0 := by
  rw [low, wind, sum_Ico_succ_top h.runs.pos, h.term_last hd, wind]

private theorem up_eq (h : D.SmallArc r σ f A d b n k) (w : ℤ × ℤ) :
    up A d n w = wind A d (Ico 1 (n + 1)) (corner w) + if w.2 = 0 ∧ w.1 ≤ 0 then 1 else 0 := by
  rw [up, wind, sum_range_eq_add_Ico _ (by omega), h.term_zero, wind, add_comm]

theorem up_zero (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) (hk : 0 < k) (x : ℤ) :
    up A d n (x, 0) = low A d n (x, 0) - if 0 < x ∧ x ≤ k then 1 else 0 := by
  rw [h.up_eq, h.wind_eq_low hd]
  simp only [true_and]
  split_ifs <;> omega

private theorem mid_last (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) (x y : ℤ) :
    mid (A n) (d n) ≠ (2 * x - 1, 2 * y) := by
  rw [(h.last_eq hd).1, hd]
  intro e
  have := (Prod.ext_iff.1 e).1
  simp [mid, dir] at this
  omega

private theorem up_north (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) {x y : ℤ} (hy : 0 ≤ y)
    (hs : ∀ j, 0 < j → j < n → mid (A j) (d j) ≠ (2 * x - 1, 2 * y)) :
    up A d n (x, y + 1) = up A d n (x, y) := by
  have key := h.lift.walk.wind_north (n := n) (x := x) (y := y) fun j hj ↦ by
    rw [mem_Ico] at hj
    rcases Nat.lt_or_ge j n with hj' | hj'
    · exact hs j (by omega) hj'
    · rw [show j = n by omega]; exact h.mid_last hd x y
  rw [h.start, (h.last_eq hd).1] at key
  rw [h.up_eq, h.up_eq, key]
  simp only
  split_ifs <;> omega

private theorem low_north (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) {x y : ℤ} (hy : y < 0)
    (hs : ∀ j, 0 < j → j < n → mid (A j) (d j) ≠ (2 * x - 1, 2 * y)) :
    low A d n (x, y + 1) = low A d n (x, y) := by
  have key := h.lift.walk.wind_north (n := n) (x := x) (y := y) fun j hj ↦ by
    rw [mem_Ico] at hj
    rcases Nat.lt_or_ge j n with hj' | hj'
    · exact hs j (by omega) hj'
    · rw [show j = n by omega]; exact h.mid_last hd x y
  rw [h.start, (h.last_eq hd).1, h.wind_eq_low hd, h.wind_eq_low hd] at key
  simp only at key
  split_ifs at key <;> omega

private theorem near_mid (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) {j : ℕ} (hj : j ≤ n) :
    |(mid (A j) (d j)).1| < 2 * r ∧ |(mid (A j) (d j)).2| ≤ 2 * r + 1 := by
  have hr := h.reg.pos
  have hw : |(A j).1| < r ∧ |(A j).2| ≤ r := by
    rcases Nat.lt_or_ge j n with hj' | hj'
    · exact ⟨(h.window hj').1, (h.window hj').2.le⟩
    · rw [show j = n by omega, (h.last_eq hd).1]
      exact ⟨h.abs_lt, by simp; omega⟩
  have hdir : ∀ q : Fin 4, |(dir q).1| ≤ 1 ∧ |(dir q).2| ≤ 1 := by decide
  have := hdir (d j)
  simp only [mid, _root_.abs_lt, abs_le] at hw this ⊢
  omega

private theorem up_eq_zero {w : ℤ × ℤ} (H : ∀ j ≤ n, ¬OnRay (corner w) (mid (A j) (d j))) :
    up A d n w = 0 := by
  unfold up wind
  exact sum_eq_zero fun j hj ↦ ite_eq_right (H j (by have := mem_range.1 hj; omega))

private theorem low_eq_zero {w : ℤ × ℤ} (H : ∀ j ≤ n, ¬OnRay (corner w) (mid (A j) (d j))) :
    low A d n w = 0 := by
  unfold low wind
  exact sum_eq_zero fun j hj ↦ ite_eq_right (H j (by have := mem_Ico.1 hj; omega))

/-- The arc goes around corners near it only. -/
theorem near_up (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) {w : ℤ × ℤ} (hw : 0 ≤ w.2)
    (hne : up A d n w ≠ 0) : |w.1| ≤ r ∧ |w.2| ≤ r + 1 := by
  obtain ⟨x, y⟩ := w
  simp only at hw ⊢
  have top : ∀ y : ℤ, (r : ℤ) + 1 < y → up A d n (x, y) = 0 := fun y hy ↦
    up_eq_zero fun j hj o ↦ by
      have h₁ := (h.near_mid hd hj).2
      have := o.1
      simp only [corner] at this
      rw [this, abs_le] at h₁
      omega
  have east : x < r := by
    by_contra hx
    refine hne (up_eq_zero fun j hj o ↦ ?_)
    have h₁ := (h.near_mid hd hj).1
    have := o.2
    simp only [corner] at this
    rw [_root_.abs_lt] at h₁
    omega
  have west : -(r : ℤ) < x := by
    by_contra hx
    have key : ∀ m : ℕ, up A d n (x, y + m) = up A d n (x, y) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show y + ((m + 1 : ℕ) : ℤ) = y + m + 1 by push_cast; ring,
          h.up_north hd (by omega) fun j h₁ h₂ e ↦ ?_, ih]
        have h₃ := (h.near_mid hd (j := j) (by omega)).1
        rw [e, _root_.abs_lt] at h₃
        simp only at h₃
        omega
    exact hne ((key (r + 2)).symm.trans (top _ (by push_cast; omega)))
  rw [abs_le, abs_le]
  refine ⟨by omega, by omega, ?_⟩
  by_contra hy
  exact hne (top y (by omega))

theorem near_low (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) {w : ℤ × ℤ} (hw : w.2 ≤ 0)
    (hne : low A d n w ≠ 0) : |w.1| < r ∧ |w.2| ≤ r + 1 := by
  obtain ⟨x, y⟩ := w
  simp only at hw ⊢
  have bot : ∀ y : ℤ, y < -(r : ℤ) - 1 → low A d n (x, y) = 0 := fun y hy ↦
    low_eq_zero fun j hj o ↦ by
      have h₁ := (h.near_mid hd hj).2
      have := o.1
      simp only [corner] at this
      rw [this, abs_le] at h₁
      omega
  have east : x < r := by
    by_contra hx
    refine hne (low_eq_zero fun j hj o ↦ ?_)
    have h₁ := (h.near_mid hd hj).1
    have := o.2
    simp only [corner] at this
    rw [_root_.abs_lt] at h₁
    omega
  have west : -(r : ℤ) < x := by
    by_contra hx
    have key : ∀ m : ℕ, low A d n (x, y - m) = low A d n (x, y) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← ih, show y - (m : ℤ) = y - ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
          h.low_north hd (by push_cast; omega) fun j h₁ h₂ e ↦ ?_]
        have h₃ := (h.near_mid hd (j := j) (by omega)).1
        rw [e, _root_.abs_lt] at h₃
        simp only at h₃
        omega
    exact hne ((key (r + 2)).symm.trans (bot _ (by push_cast; omega)))
  rw [_root_.abs_lt, abs_le]
  refine ⟨by omega, ?_, by omega⟩
  by_contra hy
  exact hne (bot y (by omega))

/-- The arc does not go around the corners of the wall, seen from below. -/
theorem low_wall (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) {x : ℤ} (hx : |x| ≤ 4 * r)
    (hw : D.wall (along f x) = true) : low A d n (x, 0) = 0 ∧ low A d n (x + 1, 0) = 0 := by
  have hr := h.reg.pos
  have step : ∀ x, D.wall (along f x) = true → low A d n (x + 1, 0) = low A d n (x, 0) :=
    fun x hw ↦ wind_east fun j hj e ↦ by
      rw [mem_Ico] at hj
      rw [(h.inner (by omega) hj.2 (x := x) (e.trans rfl)).1] at hw
      exact absurd hw (by simp)
  have right_ : ∀ m : ℕ, (∀ i : ℕ, i < m → D.wall (along f i) = true) →
      low A d n (m, 0) = low A d n (0, 0) := fun m hm ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih fun i hi ↦ hm i (by omega), ← step m (hm m (by omega))]
      push_cast; rfl
  have left_ : ∀ m : ℕ, (∀ i : ℕ, i ≤ m → D.wall (along f (-i)) = true) →
      low A d n (-m, 0) = low A d n (0, 0) := fun m hm ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih fun i hi ↦ hm i (by omega), ← step _ (hm (m + 1) le_rfl)]
      congr 2; push_cast; ring
  have zero : low A d n (0, 0) = 0 := by
    by_contra hne
    rcases h.reg.long f h.wall with hl | hl
    · rw [← right_ r fun i hi ↦ hl i (by omega)] at hne
      have := (h.near_low hd le_rfl hne).1
      simp at this
    · rw [← left_ r fun i hi ↦ hl i (by omega)] at hne
      have := (h.near_low hd le_rfl hne).1
      simp at this
  have key : low A d n (x, 0) = 0 := by
    rw [abs_le] at hx
    rcases le_total 0 x with hx₀ | hx₀
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = m := ⟨x.toNat, by omega⟩
      rw [right_ m fun i hi ↦ ?_, zero]
      have := h.reg.wall_between (s := 1) (by simp) (m := m) (by omega) h.wall
        (by rwa [one_mul]) (i := i) hi.le
      rwa [one_mul] at this
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = -m := ⟨(-x).toNat, by omega⟩
      rw [left_ m fun i hi ↦ ?_, zero]
      have := h.reg.wall_between (s := -1) (by simp) (m := m) (by omega) h.wall
        (by rwa [neg_one_mul]) (i := i) hi
      rwa [neg_one_mul] at this
  exact ⟨key, by rw [step x hw, key]⟩

/-- The winding number of the arc at a corner of the tile `t`. -/
def val (A : ℕ → ℤ × ℤ) (d : ℕ → Fin 4) (n : ℕ) (t w : ℤ × ℤ) : ℤ :=
  if 0 ≤ t.2 then up A d n w else low A d n w

/-- The winding number is the same at both ends of a side which the arc does not cross. -/
theorem val_side (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) {t : ℤ × ℤ} {q : Fin 4}
    (hs : ∀ j ≤ n, mid (A j) (d j) ≠ mid t q) :
    val A d n t (st t (q + 1)) = val A d n t (st t q) := by
  have e₀ : mid t 0 = (2 * (t.1 + 1) - 1, 2 * t.2) :=
    Prod.ext (by simp [mid, dir]; ring) (by simp [mid, dir])
  have e₁ : mid t 1 = (2 * t.1, 2 * (t.2 + 1) - 1) :=
    Prod.ext (by simp [mid, dir]) (by simp [mid, dir]; ring)
  have e₂ : mid t 2 = (2 * t.1 - 1, 2 * t.2) :=
    Prod.ext (by simp [mid, dir]; ring) (by simp [mid, dir])
  have e₃ : mid t 3 = (2 * t.1, 2 * t.2 - 1) :=
    Prod.ext (by simp [mid, dir]) (by simp [mid, dir]; ring)
  unfold val
  split_ifs with ht
  · fin_cases q
    · exact h.up_north hd (x := t.1 + 1) (y := t.2) ht fun j _ hj ↦ e₀ ▸ hs j hj.le
    · exact (wind_east (x := t.1) (y := t.2 + 1) fun j hj ↦
        e₁ ▸ hs j (by have := mem_range.1 hj; omega)).symm
    · exact (h.up_north hd (x := t.1) (y := t.2) ht fun j _ hj ↦ e₂ ▸ hs j hj.le).symm
    · exact wind_east (x := t.1) (y := t.2) fun j hj ↦
        e₃ ▸ hs j (by have := mem_range.1 hj; omega)
  · push Not at ht
    fin_cases q
    · exact h.low_north hd (x := t.1 + 1) (y := t.2) ht fun j _ hj ↦ e₀ ▸ hs j hj.le
    · exact (wind_east (x := t.1) (y := t.2 + 1) fun j hj ↦
        e₁ ▸ hs j (by have := mem_Ico.1 hj; omega)).symm
    · exact (h.low_north hd (x := t.1) (y := t.2) ht fun j _ hj ↦ e₂ ▸ hs j hj.le).symm
    · exact wind_east (x := t.1) (y := t.2) fun j hj ↦
        e₃ ▸ hs j (by have := mem_Ico.1 hj; omega)

omit [NeZero M] in
/-- A strand which turns at a corner leaves by a side with this corner. -/
private theorem turn_corner {V : Fin 4 → ℤ} {ω : ℤ} {q : Fin 4} (b : Bool) (h₀ : V q = ω)
    (h₁ : V (q + 1) = ω) : V (ex b q) = ω ∨ V (ex b q + 1) = ω := by
  have e : ∀ q : Fin 4, q + 3 + 1 = q := by decide
  cases b
  · exact .inr ((congrArg V (e q)).trans h₀)
  · exact .inl h₁

/-- **Strands below a small arc.** A strand which starts between the two ends of the arc ends there,
too. -/
theorem nested (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) (hk : 0 < k) {i : ℤ} (hi₀ : 0 < i)
    (hi : i < k) {g : Flag M} (hg : g ∈ D.strand σ (along f i)) (hw : D.wall g = true) :
    ∃ j, 0 < j ∧ j < k ∧ g = along f j := by
  have hD := h.reg
  have hr := hD.pos
  have hM := hD.size
  have hkr := h.abs_lt
  rw [_root_.abs_lt] at hkr
  obtain ⟨hA, hlast⟩ := h.last_eq hd
  have hf' : D.wall (along f i) = true := h.between (.inl ⟨by omega, by omega⟩)
  have hnot : along f i ∉ D.strand σ f := fun hm ↦ by
    rcases h.wall_left hd hm hf' with e | e
    · have := along_inj (e.trans (along_zero f).symm) (by rw [_root_.abs_lt]; omega)
      omega
    · have := along_inj e (by rw [_root_.abs_lt]; omega)
      omega
  have hdisj : ∀ x ∈ D.strand σ (along f i), x ∉ D.strand σ f := fun x h₁ h₂ ↦ hnot (by
    rw [← strand_eq hD.wall_opp h₂, strand_eq hD.wall_opp h₁]; exact mem_strand_self)
  obtain ⟨n', hn'⟩ := exists_runs (σ := σ) hD.wall_opp (.inl hf')
  obtain ⟨A', d', b', hl, hA', hd'⟩ := exists_lifted σ (along_eq_lift f i).symm
  have hpos := hn'.pos
  -- the other strand crosses no side of the arc
  have hside : ∀ {t q}, StatMech.Tiles.lift f t q ∈ D.strand σ (along f i) →
      D.wall (StatMech.Tiles.lift f t q) = false → ∀ j ≤ n, mid (A j) (d j) ≠ mid t q := by
    intro t q hm hwq j hj e
    rcases Nat.lt_or_ge j n with hj' | hj'
    · rcases h.lift.meet e with e' | e'
      · exact hdisj _ hm (e' ▸ h.runs.mem_iff.2 ⟨j, hj', .inl rfl⟩)
      · have : D.wall (run σ f j) = false := by rw [← hD.wall_opp, ← e', hwq]
        exact hdisj _ hm
          (e' ▸ opp_mem (strand_mem D σ f) (h.runs.mem_iff.2 ⟨j, hj', .inl rfl⟩) this)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.runs.pos; omega⟩
      obtain rfl : j = m + 1 := by omega
      rw [Nat.add_sub_cancel] at hlast
      have : D.wall (run σ f (m + 1)) = true := by rw [run, hlast, hD.wall_opp]; exact h.wall_last
      rcases h.lift.meet e with e' | e' <;> rw [e'] at hwq
      · rw [this] at hwq; exact absurd hwq (by simp)
      · rw [hD.wall_opp, this] at hwq; exact absurd hwq (by simp)
  have key : ∀ j < n', val A d n (A' j) (st (A' j) (d' j)) = -1 ∧
      val A d n (A' j) (st (A' j) (d' j + 1)) = -1 := by
    intro j hj
    induction j with
    | zero =>
      have h₁ := h.low_wall hd (x := i) (by rw [abs_le]; omega) hf'
      have e₁ : st (i, 0) 3 = (i, 0) := rfl
      have e₂ : st (i, 0) (3 + 1) = (i + 1, 0) := rfl
      simp only [hA', hd', val, le_refl, ite_true, e₁, e₂]
      rw [h.up_zero hd hk, h.up_zero hd hk, h₁.1, h₁.2, ite_eq_left ⟨hi₀, hi.le⟩,
        ite_eq_left ⟨by omega, by omega⟩]
      exact ⟨rfl, rfl⟩
    | succ j ih =>
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      have hp : pass σ (run σ (along f i) j) ∈ D.strand σ (along f i) :=
        hn'.mem_iff.2 ⟨j, by omega, .inr rfl⟩
      have hpw := hn'.inner j hj
      rw [hl.pass_eq] at hp hpw
      have hs' := h.val_side hd (hside hp hpw)
      obtain ⟨k₁, k₂⟩ := follow (V := fun q ↦ val A d n (A' j) (st (A' j) q)) (b' j) h₁ h₂ hs'
      rw [(hl.walk j).1, (hl.walk j).2, (st_add _ _).2.1, (st_add _ _).2.2]
      -- the two winding numbers agree at a gap of the wall
      have hgap : ∀ x : ℤ, D.wall (along f x) = false → up A d n (x, 0) = low A d n (x, 0) ∧
          up A d n (x + 1, 0) = low A d n (x + 1, 0) := fun x hx ↦ by
        have : ¬(0 ≤ x ∧ x ≤ k) := fun hx' ↦ by
          rw [h.between (.inl hx')] at hx; exact absurd hx (by simp)
        rw [h.up_zero hd hk, h.up_zero hd hk, ite_eq_right (by omega), ite_eq_right (by omega),
          sub_zero,
          sub_zero]
        exact ⟨rfl, rfl⟩
      have hval : val A d n (A' j + dir (ex (b' j) (d' j))) (st (A' j) (ex (b' j) (d' j) + 1)) =
          val A d n (A' j) (st (A' j) (ex (b' j) (d' j) + 1)) ∧
            val A d n (A' j + dir (ex (b' j) (d' j))) (st (A' j) (ex (b' j) (d' j))) =
              val A d n (A' j) (st (A' j) (ex (b' j) (d' j))) := by
        generalize ex (b' j) (d' j) = q at hpw
        generalize A' j = t at hpw
        obtain ⟨x, y⟩ := t
        simp only [val, Prod.snd_add]
        fin_cases q
        · simp [dir]
        · by_cases hy : y = -1
          · subst hy
            have e : StatMech.Tiles.lift f (x, -1) 1 = opp (along f x) :=
              (opp_along_eq_lift f x).symm
            have := hgap x (by rw [← hD.wall_opp, ← e]; exact hpw)
            simp [dir, st, this.1, this.2]
          · have : 0 ≤ y + (dir 1).2 ↔ 0 ≤ y := by simp only [dir]; simp; omega
            exact ⟨by simp only [Fin.mk_one, this], by simp only [Fin.mk_one, this]⟩
        · simp [dir]
        · by_cases hy : y = 0
          · subst hy
            have := hgap x (by rw [along_eq_lift]; exact hpw)
            simp [dir, st, this.1, this.2]
          · have : 0 ≤ y + (dir 3).2 ↔ 0 ≤ y := by simp only [dir]; simp; omega
            have e₃ : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
            exact ⟨by simp only [e₃, this], by simp only [e₃, this]⟩
      exact ⟨hval.1.trans k₂, hval.2.trans k₁⟩
  -- the last side
  rcases (hn'.wall_iff hD.wall_opp hf' hg).1 hw with rfl | hg'
  · exact ⟨i, hi₀, hi, rfl⟩
  obtain ⟨h₁, h₂⟩ := key (n' - 1) (by omega)
  have hc := turn_corner (V := fun q ↦ val A d n (A' (n' - 1)) (st (A' (n' - 1)) q)) (b' (n' - 1))
    h₁ h₂
  have hgS := hdisj g hg
  rw [hl.pass_eq] at hg'
  generalize ex (b' (n' - 1)) (d' (n' - 1)) = q at hg' hc
  generalize A' (n' - 1) = t at hg' hc
  have hnear : |t.1| ≤ r + 1 ∧ |t.2| ≤ r + 2 := by
    have key : ∀ q, val A d n t (st t q) = -1 → |t.1| ≤ r + 1 ∧ |t.2| ≤ r + 2 := fun q hq ↦ by
      have hst := st_near t q
      unfold val at hq
      split_ifs at hq with ht
      · have := h.near_up hd (w := st t q) (by omega) (by rw [hq]; decide)
        rw [abs_le, abs_le] at this ⊢
        omega
      · have := h.near_low hd (w := st t q) (by omega) (by rw [hq]; decide)
        rw [_root_.abs_lt, abs_le] at this
        rw [abs_le, abs_le]
        omega
    exact hc.elim (key _) (key _)
  rw [abs_le, abs_le] at hnear
  have hf₀ : place f (0, 0) = f.1 := congrArg Prod.fst (lift_zero f)
  obtain ⟨j, hj, e⟩ := hD.straight f g h.wall hw (by
    rw [hg']
    exact hf₀ ▸ near_place (by push_cast; rw [abs_le]; omega)
      (by push_cast; rw [abs_le]; omega))
  rw [abs_le] at hj
  rcases e with e | e
  · have e' := hg'.symm.trans (e.trans (along_eq_lift f j))
    obtain ⟨rfl, rfl⟩ := lift_inj e' (by simp only; rw [_root_.abs_lt]; omega)
      (by simp only; rw [_root_.abs_lt]; omega)
    simp only at hnear
    have hwj : D.wall (along f j) = true := e ▸ hw
    have h₃ := h.low_wall hd (x := j) (by rw [abs_le]; omega) hwj
    have e₁ : st (j, 0) 3 = (j, 0) := rfl
    have e₂ : st (j, 0) (3 + 1) = (j + 1, 0) := rfl
    simp only [val, le_refl, ite_true, e₁, e₂] at hc
    rw [h.up_zero hd hk, h.up_zero hd hk, h₃.1, h₃.2] at hc
    have h₀ : j ≠ 0 := by
      rintro rfl
      exact hgS (by rw [e, along_zero]; exact mem_strand_self)
    have hk' : j ≠ k := by
      rintro rfl
      exact hgS (by rw [e, ← hlast]; exact h.runs.last_mem)
    refine ⟨j, ?_, ?_, e⟩ <;> split_ifs at hc <;> omega
  · have e' := hg'.symm.trans (e.trans (opp_along_eq_lift f j))
    obtain ⟨rfl, rfl⟩ := lift_inj e' (by simp only; rw [_root_.abs_lt]; omega)
      (by simp only; rw [_root_.abs_lt]; omega)
    simp only at hnear
    have hwj : D.wall (along f j) = true := by rw [← hD.wall_opp, ← e]; exact hw
    have h₃ := h.low_wall hd (x := j) (by rw [abs_le]; omega) hwj
    have e₁ : st (j, -1) 1 = (j + 1, 0) := rfl
    have e₂ : st (j, -1) (1 + 1) = (j, 0) := rfl
    simp only [val, e₁, e₂] at hc
    rw [ite_eq_right (by decide), ite_eq_right (by decide), h₃.1, h₃.2] at hc
    exact absurd hc (by decide)

end Diagram.SmallArc
end StatMech.Tiles
