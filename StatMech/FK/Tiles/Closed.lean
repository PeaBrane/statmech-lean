module

public import StatMech.FK.Tiles.Lifts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Small closed strands of a regular diagram

* `Diagram.SmallLoop.not_mark`, `Diagram.SmallLoop.not_source`: a small closed strand goes around no
  mark, and if it goes around a marked step there are no arrows.
* `Diagram.SmallLoop.norm_part`: its factor is `2 cos lam`, or `2 |cos (lam + θ)|` around a distant
  point with the charge `θ`.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

/-- The corner where a side of a tile starts, counterclockwise. -/
def st (t : ℤ × ℤ) (q : Fin 4) : ℤ × ℤ :=
  ![(t.1 + 1, t.2), (t.1 + 1, t.2 + 1), (t.1, t.2 + 1), t] q

theorem st_add (t : ℤ × ℤ) (q : Fin 4) : st t (q + 1) = st t q + dir (q + 1) ∧
    st (t + dir q) (q + 2) = st t (q + 1) ∧ st (t + dir q) (q + 2 + 1) = st t q := by
  fin_cases q <;> refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    simp [st, dir]

theorem st_near (t : ℤ × ℤ) (q : Fin 4) : 0 ≤ (st t q).1 - t.1 ∧ (st t q).1 - t.1 ≤ 1 ∧
    0 ≤ (st t q).2 - t.2 ∧ (st t q).2 - t.2 ≤ 1 := by
  fin_cases q <;> simp [st]

theorem st_translate (t v : ℤ × ℤ) (q : Fin 4) : st (t + v) q = st t q + v := by
  fin_cases q <;> refine Prod.ext ?_ ?_ <;> simp [st] <;> ring

theorem exists_st (w : ℤ × ℤ) (q : Fin 4) : ∃ t, st t q = w := by
  fin_cases q
  · exact ⟨(w.1 - 1, w.2), by simp [st]⟩
  · exact ⟨(w.1 - 1, w.2 - 1), by simp [st]⟩
  · exact ⟨(w.1, w.2 - 1), by simp [st]⟩
  · exact ⟨w, by simp [st]⟩

theorem Loop.wind_side {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ}
    (h : Loop A d b n) {t : ℤ × ℤ} {q : Fin 4} (hs : ∀ j < n, mid (A j) (d j) ≠ mid t q) :
    wind A d (range n) (corner (st t (q + 1))) = wind A d (range n) (corner (st t q)) := by
  fin_cases q
  · refine h.wind_north (x := t.1 + 1) (y := t.2) fun j hj e ↦ hs j hj (e.trans ?_)
    exact Prod.ext (by simp [mid, dir]; ring) (by simp [mid, dir])
  · refine (wind_east (x := t.1) (y := t.2 + 1) fun j hj e ↦
      hs j (mem_range.1 hj) (e.trans ?_)).symm
    exact Prod.ext (by simp [mid, dir]) (by simp [mid, dir]; ring)
  · refine (h.wind_north (x := t.1) (y := t.2) fun j hj e ↦ hs j hj (e.trans ?_)).symm
    exact Prod.ext (by simp [mid, dir]; ring) (by simp [mid, dir])
  · refine wind_east (x := t.1) (y := t.2) fun j hj e ↦ hs j (mem_range.1 hj) (e.trans ?_)
    exact Prod.ext (by simp [mid, dir]) (by simp [mid, dir]; ring)

/-- A strand which turns at a corner sees this corner on both sides. -/
theorem follow {V : Fin 4 → ℤ} {ω : ℤ} {q : Fin 4} (b : Bool) (h₀ : V q = ω) (h₁ : V (q + 1) = ω)
    (hs : V (ex b q + 1) = V (ex b q)) : V (ex b q) = ω ∧ V (ex b q + 1) = ω := by
  have e : ∀ q : Fin 4, q + 3 + 1 = q := by decide
  cases b
  · have hs' : V (q + 3 + 1) = V (q + 3) := hs
    rw [e] at hs'
    exact ⟨hs'.symm.trans h₀, hs.trans (hs'.symm.trans h₀)⟩
  · exact ⟨h₁, hs.trans h₁⟩

/-! ### Corners on the torus -/

theorem place_abs (t : Tile M) (A : ℤ × ℤ) : place (t, 3) A = move t A.1 A.2 := by
  have e : dir ((3 : Fin 4) + 1) = (1, 0) ∧ dir ((3 : Fin 4) + 2) = (0, 1) := by decide
  simp only [place, e.1, e.2]
  congr 1 <;> ring

theorem lift_abs (t : Tile M) (A : ℤ × ℤ) (q : Fin 4) :
    lift (t, 3) A q = (move t A.1 A.2, q) := by
  have e : ∀ q : Fin 4, q + 3 + 1 = q := by decide
  exact Prod.ext (place_abs t A) (e q)

theorem sideAt_abs (t : Tile M) (A : ℤ × ℤ) (q : Fin 4) :
    Diagram.sideAt (place (t, 3) (st A q)) (q + 2) = lift (t, 3) A (q + 3) := by
  rw [lift_abs, place_abs]
  fin_cases q <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [Diagram.sideAt, st, move] <;>
    ring1

theorem charge_abs (D : Diagram M) (t : Tile M) (w : ℤ × ℤ) :
    chargeAt (fun A q ↦ D.string (lift (t, 3) A q)) w = D.charge (place (t, 3) w) := by
  simp only [chargeAt, Diagram.charge, Fin.sum_univ_four, lift_abs, place_abs]
  congr 1
  · congr 1
    · congr 1
      congr 1
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [Diagram.sideAt, move]; ring
    · congr 1
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [Diagram.sideAt, move]; ring
  · congr 1
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [Diagram.sideAt, move] <;> ring

theorem along_abs (t : Tile M) (A : ℤ × ℤ) (q : Fin 4) (k : ℤ) : along (lift (t, 3) A q) k =
    lift (t, 3) (A + (k * (dir (q + 1)).1, k * (dir (q + 1)).2)) q := by
  rw [lift_abs, lift_abs]
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [along, move, Prod.fst_add, Prod.snd_add] <;>
    push_cast <;> ring

theorem along_add (f : Flag M) (k l : ℤ) : along (along f k) l = along f (k + l) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [along, move] <;> push_cast <;> ring

namespace Diagram

variable [NeZero M] {lam : ℝ} {r : ℕ} {D : Diagram M} {σ : Tile M → Bool}

/-- A small closed strand without marked steps, and its lift to the plane. -/
structure SmallLoop (D : Diagram M) (r : ℕ) (σ : Tile M → Bool) (f : Flag M) (A : ℕ → ℤ × ℤ)
    (d : ℕ → Fin 4) (b : ℕ → Bool) (n : ℕ) : Prop where
  reg : D.Regular r
  runs : D.Runs σ f n
  back : run σ f n = f
  free : ∀ g ∈ D.strand σ f, D.wall g = false ∧ D.source g = none
  small : Small r (D.strand σ f)
  lift : Lifted σ (f.1, 3) f A d b
  start : A 0 = (0, 0)
  loop : Loop A d b n

theorem exists_smallLoop (hD : D.Regular r) {f : Flag M}
    (hS : ∀ g ∈ D.strand σ f, D.wall g = false ∧ D.source g = none)
    (hs : Small r (D.strand σ f)) : ∃ A d b n, D.SmallLoop r σ f A d b n := by
  obtain ⟨n, hn⟩ := exists_runs hD.wall_opp (.inr fun g hg ↦ (hS g hg).1)
  have hback : run σ f n = f := by
    rcases hn.ends with ⟨h, -⟩ | ⟨-, -, h⟩
    · rw [(hS f mem_strand_self).1] at h; exact absurd h (by simp)
    · exact h
  have h0 : StatMech.Tiles.lift (f.1, 3) (0, 0) f.2 = f := by rw [lift_abs]; simp [move]
  obtain ⟨A, d, b, hl, hA, -⟩ := exists_lifted σ h0
  have hmem : ∀ j < n + 1, run σ f j ∈ D.strand σ f := by
    intro j hj
    rcases Nat.lt_or_ge j n with hj' | hj'
    · exact hn.mem_iff.2 ⟨j, hj', .inl rfl⟩
    · rw [show j = n by omega, hback]; exact mem_strand_self
  have hw := hl.window hD.size hs hmem (i := 0) (j := n) (by omega) (by omega)
  have hAn : A n = A 0 := by
    have hr := hD.size
    have hp := hD.pos
    refine (place_inj (f := (f.1, 3)) ?_ (by omega) (by omega)).symm
    rw [← hl.fst_eq, ← hl.fst_eq, hback]; rfl
  exact ⟨A, d, b, n, hD, hn, hback, hS, hs, hl, hA, hl.loop hD.even hn hback hAn⟩

namespace SmallLoop

variable {f : Flag M} {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ}

theorem mem (h : D.SmallLoop r σ f A d b n) {j : ℕ} (hj : j < n) : run σ f j ∈ D.strand σ f :=
  h.runs.mem_iff.2 ⟨j, hj, .inl rfl⟩

/-- A side of the plane which the strand meets belongs to the strand. -/
theorem lift_mem (h : D.SmallLoop r σ f A d b n) {j : ℕ} (hj : j < n) {t : ℤ × ℤ} {q : Fin 4}
    (e : mid (A j) (d j) = mid t q) : StatMech.Tiles.lift (f.1, 3) t q ∈ D.strand σ f := by
  rcases h.lift.meet e with e | e <;> rw [e]
  · exact h.mem hj
  · exact opp_mem (strand_mem D σ f) (h.mem hj) (h.free _ (h.mem hj)).1

/-- The corners around which the strand goes are close to it. -/
theorem near (h : D.SmallLoop r σ f A d b n) {w : ℤ × ℤ}
    (hw : wind A d (range n) (corner w) ≠ 0) {j : ℕ} (hj : j < n) :
    |(A j).1 - w.1| ≤ r ∧ |(A j).2 - w.2| ≤ r := by
  obtain ⟨⟨i₁, h₁, g₁⟩, ⟨i₂, h₂, g₂⟩, ⟨i₃, h₃, g₃⟩, ⟨i₄, h₄, g₄⟩⟩ := h.loop.exists_of_wind_ne hw
  have hin : ∀ j < n, run σ f j ∈ D.strand σ f := fun j hj ↦ h.mem hj
  have k₁ := (h.lift.window h.reg.size h.small hin h₁ hj).1
  have k₂ := (h.lift.window h.reg.size h.small hin h₂ hj).1
  have k₃ := (h.lift.window h.reg.size h.small hin h₃ hj).2
  have k₄ := (h.lift.window h.reg.size h.small hin h₄ hj).2
  rw [abs_lt] at k₁ k₂ k₃ k₄
  rw [abs_le, abs_le]
  omega

theorem not_mark (h : D.SmallLoop r σ f A d b n) {w : ℤ × ℤ}
    (hw : wind A d (range n) (corner w) ≠ 0) {g : Flag M} (hg : D.Mark g)
    (hs : stem g = sideAt (place (f.1, 3) w) (g.2 + 2)) : False := by
  obtain ⟨t, ht⟩ := exists_st w g.2
  rw [← ht, sideAt_abs] at hs
  have hg₁ : along g 1 = StatMech.Tiles.lift (f.1, 3) t g.2 := by
    have := congrArg Prod.fst hs
    rw [lift_abs] at this ⊢
    exact Prod.ext this rfl
  have hr := h.reg.pos
  have key : ∀ k : ℕ, k ≤ 2 * r + 1 → wind A d (range n) (corner (w +
      ((k : ℤ) * (dir (g.2 + 1)).1, (k : ℤ) * (dir (g.2 + 1)).2))) ≠ 0 := by
    intro k hk
    induction k with
    | zero =>
      rw [show w + (((0 : ℕ) : ℤ) * (dir (g.2 + 1)).1, ((0 : ℕ) : ℤ) * (dir (g.2 + 1)).2) = w from
        Prod.ext (by simp) (by simp)]
      exact hw
    | succ k ih =>
      have ih := ih (by omega)
      set t' := t + ((k : ℤ) * (dir (g.2 + 1)).1, (k : ℤ) * (dir (g.2 + 1)).2) with ht'
      have hwall : D.wall (StatMech.Tiles.lift (f.1, 3) t' g.2) = true := by
        rw [ht', ← along_abs, ← hg₁, along_add]
        exact h.reg.mark_tip g hg _ (by rw [abs_le]; omega)
      have hside := h.loop.wind_side (t := t') (q := g.2) fun j hj e ↦ by
        rw [(h.free _ (h.lift_mem hj e)).1] at hwall
        exact absurd hwall (by simp)
      rw [(st_add _ _).1, ht', st_translate, ht] at hside
      have e : w + (((k + 1 : ℕ) : ℤ) * (dir (g.2 + 1)).1, ((k + 1 : ℕ) : ℤ) * (dir (g.2 + 1)).2) =
          w + ((k : ℤ) * (dir (g.2 + 1)).1, (k : ℤ) * (dir (g.2 + 1)).2) + dir (g.2 + 1) := by
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
      rw [e, hside]
      exact ih
  have h₁ := h.near hw h.runs.pos
  have h₂ := h.near (key (2 * r + 1) le_rfl) h.runs.pos
  rw [abs_le, abs_le] at h₁ h₂
  simp only [Prod.fst_add, Prod.snd_add] at h₂
  push_cast at h₂
  rcases dir_cases (g.2 + 1) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h₂ <;>
    simp only at h₂ <;> omega

theorem not_source (h : D.SmallLoop r σ f A d b n) {c : Flag M → Bool} (hc : D.Valid σ c)
    {w : ℤ × ℤ} (hw : wind A d (range n) (corner w) ≠ 0) {a : Fin 4}
    (hs : D.source (sideAt (place (f.1, 3) w) a) ≠ none) : False := by
  have hD := h.reg
  have hr := hD.pos
  obtain ⟨t, ht⟩ := exists_st w (a + 2)
  have ha : a + 2 + 2 = a := by rw [add_assoc]; exact add_zero a
  set e := sideAt (place (f.1, 3) w) a with he
  have he' : StatMech.Tiles.lift (f.1, 3) t (a + 2 + 3) = e := by
    rw [he, ← sideAt_abs, ht, ha]
  obtain ⟨A', d', b', hl, hA', hd'⟩ := exists_lifted σ he'
  have heS : e ∉ D.strand σ f := fun hm ↦ hs (h.free e hm).2
  have hdisj : ∀ g ∈ D.strand σ e, g ∉ D.strand σ f := fun g h₁ h₂ ↦ heS (by
    rw [← strand_eq hD.wall_opp h₂, strand_eq hD.wall_opp h₁]; exact mem_strand_self)
  set ω := wind A d (range n) (corner w) with hω
  have hside : ∀ t q, StatMech.Tiles.lift (f.1, 3) t q ∈ D.strand σ e →
      wind A d (range n) (corner (st t (q + 1))) = wind A d (range n) (corner (st t q)) :=
    fun t q hm ↦ h.loop.wind_side fun j hj e' ↦ hdisj _ hm (h.lift_mem hj e')
  have hnear : ∀ t q, wind A d (range n) (corner (st t q)) ≠ 0 →
      |(A 0).1 - t.1| ≤ r + 1 ∧ |(A 0).2 - t.2| ≤ r + 1 := fun t q hne ↦ by
    have h₁ := h.near hne h.runs.pos
    have h₂ := st_near t q
    rw [abs_le, abs_le] at h₁ ⊢
    omega
  have hb₀ : wind A d (range n) (corner (st (A' 0) (d' 0))) = ω ∧
      wind A d (range n) (corner (st (A' 0) (d' 0 + 1))) = ω := by
    have e₁ : wind A d (range n) (corner (st (A' 0) (d' 0 + 1))) = ω := by
      rw [hA', hd', hω, ← ht]
      congr 3
      rw [add_assoc]; exact add_zero _
    exact ⟨(hside _ _ (by rw [hA', hd', he']; exact mem_strand_self)).symm.trans e₁, e₁⟩
  have hfar : ∀ j, wind A d (range n) (corner (st (A' j) (d' j))) = ω →
      D.wall (pass σ (run σ e j)) = false ∧ (D.source (pass σ (run σ e j)) ≠ none →
        pass σ (run σ e j) = e ∨ pass σ (run σ e j) = opp e) := by
    intro j hj
    refine hD.source_far e _ hs ?_
    have h₁ := hnear _ _ (by rw [hj]; exact hw)
    have h₂ := hnear _ _ (by rw [hb₀.1]; exact hw)
    rw [abs_le, abs_le] at h₁ h₂
    have : Near (4 * r) (place (f.1, 3) (A' 0)) (place (f.1, 3) (A' j)) :=
      near_place (by push_cast; rw [abs_le]; omega) (by push_cast; rw [abs_le]; omega)
    rwa [← hl.fst_eq, ← hl.fst_eq] at this
  have key : ∀ j, run σ e j ∈ D.strand σ e ∧ wind A d (range n) (corner (st (A' j) (d' j))) = ω ∧
      wind A d (range n) (corner (st (A' j) (d' j + 1))) = ω := by
    intro j
    induction j with
    | zero => exact ⟨mem_strand_self, hb₀⟩
    | succ j ih =>
      obtain ⟨hm, h₁, h₂⟩ := ih
      have hp := pass_mem (strand_mem D σ e) hm
      have hs' := hside (A' j) (ex (b' j) (d' j)) (by rw [← hl.pass_eq]; exact hp)
      obtain ⟨k₁, k₂⟩ := follow (V := fun q ↦ wind A d (range n) (corner (st (A' j) q)))
        (b' j) h₁ h₂ hs'
      refine ⟨opp_mem (strand_mem D σ e) hp (hfar j h₁).1, ?_, ?_⟩
      · rw [(hl.walk j).1, (hl.walk j).2, (st_add _ _).2.1]; exact k₂
      · rw [(hl.walk j).1, (hl.walk j).2, (st_add _ _).2.2]; exact k₁
  have hex : ∃ m, run σ e (m + 1) = e := by
    obtain ⟨i, j, hij, e'⟩ := Finite.exists_ne_map_eq_of_infinite (run σ e)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm e'.symm (by omega)
    · exact ⟨j - i - 1, run_cancel (i := i)
        (by rw [show i + (j - i - 1 + 1) = j by omega, e'])⟩
  have hconst : ∀ j ≤ Nat.find hex, c (run σ e j) = c e := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨hwj, hsj⟩ := hfar j (key j).2.1
      have hnone : D.source (pass σ (run σ e j)) = none := by
        by_contra hne
        rcases hsj hne with e' | e'
        · exact Runs.run_ne_pass hD.even 0 j e'.symm
        · exact Nat.find_min hex (show j < Nat.find hex by omega) (by rw [run, e', opp_opp])
      have := hc.1 _ hwj
      rw [hnone] at this
      simp only at this
      rw [run, this, hc.2, ih (by omega), Bool.not_not]
  have hlast : pass σ (run σ e (Nat.find hex)) = opp e := by
    have := congrArg opp (Nat.find_spec hex)
    rwa [run, opp_opp] at this
  obtain ⟨s, hs'⟩ := Option.ne_none_iff_exists'.1 hs
  have hwe := (hD.string_source e hs).2
  have c₁ := hc.1 e hwe
  have c₂ := hc.1 (opp e) (by rw [hD.wall_opp, hwe])
  rw [hD.source_opp, hs'] at c₂
  rw [hs'] at c₁
  simp only at c₁ c₂
  have c₃ := hc.2 (run σ e (Nat.find hex))
  rw [hlast, hconst _ le_rfl, c₁, c₂] at c₃
  revert c₃
  cases s.1 <;> simp

theorem point_of_wind (h : D.SmallLoop r σ f A d b n) {c : Flag M → Bool} (hc : D.Valid σ c)
    {w : ℤ × ℤ} (hw : wind A d (range n) (corner w) ≠ 0)
    (hq : D.charge (place (f.1, 3) w) ≠ 0) : D.Point (place (f.1, 3) w) := by
  rcases h.reg.ends _ hq with h₁ | ⟨g, hg, hs⟩ | ⟨a, ha⟩
  · exact h₁
  · exact (h.not_mark hw hg hs).elim
  · exact (h.not_source hc hw ha).elim

/-- The strand goes around at most one distant point. -/
theorem point_unique (h : D.SmallLoop r σ f A d b n) {w w' : ℤ × ℤ}
    (hw : wind A d (range n) (corner w) ≠ 0) (hw' : wind A d (range n) (corner w') ≠ 0)
    (hp : D.Point (place (f.1, 3) w)) (hp' : D.Point (place (f.1, 3) w')) : w' = w := by
  have h₁ := h.near hw h.runs.pos
  have h₂ := h.near hw' h.runs.pos
  have hr := h.reg.pos
  have hM := h.reg.size
  rw [abs_le, abs_le] at h₁ h₂
  have := h.reg.point_point _ _ hp hp' (near_place (by push_cast; rw [abs_le]; omega)
    (by push_cast; rw [abs_le]; omega))
  exact (place_inj this (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)).symm

end SmallLoop
end Diagram
end StatMech.Tiles
