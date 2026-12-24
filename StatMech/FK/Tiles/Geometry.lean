module

public import StatMech.FK.Tiles.Stencil
import Mathlib.Tactic.FinCases

/-!
# The eight terms of a mixed difference, from the geometry of the two paths

* `Diagram.Leaves`, `Diagram.Apart`: two paths start at the two banks of a mark, and their marked
  steps are far from the walls, from the distant points and from each other.
* `Diagram.ready_of_leaves`: then each of the eight terms is regular, and the strings at the mark
  are complete. This is where the proof uses that differences are taken. A term of the function
  itself with a marked step near the mark is not regular.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable (lam : ℝ) (r : ℕ) (D : Diagram M)

/-- The sides of a path from the corner `v`. -/
def sides : Tile M → List ℤ → List (Flag M)
  | _, [] => []
  | v, a :: l => sideAt v (a : ZMod 4) :: sides (pathEnd v [a]) l

/-- The marked step `c` after the path `l`. -/
def lastSide (v : Tile M) (l : List ℤ) (c : ℤ) : Flag M := sideAt (pathEnd v l) (c : ZMod 4)

/-- The path `l` from `v` leaves the wall at the mark `f` and does not meet a wall again. The step
`c` after it is far from all data of `D`. -/
structure Leaves (v : Tile M) (l : List ℤ) (c : ℤ) (f : Flag M) : Prop where
  mark : D.Mark f
  first : (sides v l).head? = some (stem f)
  once : (sides v l).count (stem f) = 1
  wall : ∀ g ∈ sides v l, D.wall g = false
  stems : ∀ h, D.wall h → opp (stem h) ∉ sides v l ∧ (stem h ∈ sides v l → h = f)
  simple : lastSide v l c ∉ sides v l ∧ opp (lastSide v l c) ∉ sides v l
  string : D.string (lastSide v l c) = 0
  far : ∀ g, Near (4 * r + 1) (lastSide v l c).1 g.1 → D.wall g = false
  points : ∀ w, D.Point w → ¬Near (4 * r + 1) w (lastSide v l c).1

/-- The marked steps of two paths are far from each other, and no path crosses the marked step of
the other one. -/
def Apart (v : Tile M) (l : List ℤ) (c : ℤ) (m : List ℤ) (c' : ℤ) : Prop :=
  ¬Near (4 * r + 2) (lastSide v l c).1 (lastSide v m c').1 ∧
    (lastSide v l c ∉ sides v m ∧ opp (lastSide v l c) ∉ sides v m) ∧
      lastSide v m c' ∉ sides v l ∧ opp (lastSide v m c') ∉ sides v l

variable {lam r D}

/-! ### Sides at a corner -/

omit [NeZero M] in
private theorem snd_sideAt (v : Tile M) (a : Fin 4) : (sideAt v a).2 = a + 1 := by
  fin_cases a <;> rfl

omit [NeZero M] in
theorem sideAt_inj {v w : Tile M} {a c : Fin 4} : sideAt v a = sideAt w c ↔ v = w ∧ a = c := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  have ha : a = c := by
    have := congrArg Prod.snd h
    rwa [snd_sideAt, snd_sideAt, add_left_inj] at this
  subst ha
  refine ⟨?_, rfl⟩
  have := congrArg Prod.fst h
  obtain ⟨x, y⟩ := v
  obtain ⟨z, w⟩ := w
  fin_cases a <;> simpa [sideAt] using this

omit [NeZero M] in
theorem opp_sideAt (v : Tile M) (a : Fin 4) :
    opp (sideAt v a) = sideAt (move v (dir a).1 (dir a).2) (a + 2) := by
  obtain ⟨x, y⟩ := v
  fin_cases a <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [opp, sideAt, move, dir, sub_eq_add_neg]

omit [NeZero M] in
/-- The wall side before the corner where a stem starts. -/
theorem eq_sideAt_of_stem {f : Flag M} {v : Tile M} {a : Fin 4} (h : stem f = sideAt v a) :
    a = f.2 + 2 ∧ f = sideAt v (f.2 + 3) := by
  have ha : a = f.2 + 2 := by
    have := congrArg Prod.snd h
    rw [snd_sideAt] at this
    have e : ∀ x y : Fin 4, y + 3 = x + 1 → x = y + 2 := by decide
    exact e _ _ this
  refine ⟨ha, ?_⟩
  subst ha
  obtain ⟨⟨x, y⟩, d⟩ := f
  obtain ⟨z, w⟩ := v
  have := congrArg Prod.fst h
  fin_cases d <;> simp [stem, along, move, dir, sideAt, sub_eq_add_neg] at this ⊢ <;>
    simp [← this.1, ← this.2]

/-! ### The string along a path -/

omit [NeZero M] in
theorem pathString_eq_count (θ : ℝ) (v : Tile M) (l : List ℤ) (f : Flag M) :
    pathString θ v l f = θ * (((sides v l).count f : ℝ) - (sides v l).count (opp f)) := by
  induction l generalizing v with
  | nil => simp [pathString, sides]
  | cons a l ih =>
    have e : ∀ x y : Flag M, (if x = y then θ else 0) =
        θ * (if (y == x) = true then (1 : ℕ) else 0 : ℕ) := fun x y ↦ by
      by_cases h : x = y
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (by simpa using Ne.symm h)]; simp
    have e' : (if f = opp (sideAt v (a : ZMod 4)) then θ else 0) =
        if opp f = sideAt v (a : ZMod 4) then θ else 0 := by simp only [opp_eq_iff]
    rw [pathString, ih, sides, List.count_cons, List.count_cons, e', e, e]
    push_cast
    ring

omit [NeZero M] in
theorem pathString_eq_zero_of_notMem {θ : ℝ} {v : Tile M} {l : List ℤ} {f : Flag M}
    (h : f ∉ sides v l) (h' : opp f ∉ sides v l) : pathString θ v l f = 0 := by
  rw [pathString_eq_count, List.count_eq_zero_of_not_mem h, List.count_eq_zero_of_not_mem h']
  simp

omit [NeZero M] in
/-- A string has a charge at its two ends only. -/
theorem sum_pathString (θ : ℝ) (v : Tile M) (l : List ℤ) (w : Tile M) :
    ∑ a, pathString θ v l (sideAt w a) =
      (if w = v then θ else 0) - if w = pathEnd v l then θ else 0 := by
  have one : ∀ (u : Tile M) (c : Fin 4), ∑ a, (if sideAt w a = sideAt u c then θ else 0) =
      if w = u then θ else 0 := fun u c ↦ by
    simp only [sideAt_inj]
    by_cases h : w = u <;> simp [h]
  have two : ∀ (u : Tile M) (c : Fin 4), ∑ a, (if sideAt w a = opp (sideAt u c) then θ else 0) =
      if w = move u (dir c).1 (dir c).2 then θ else 0 := fun u c ↦ by
    simp only [opp_sideAt]; exact one _ _
  induction l generalizing v with
  | nil => simp [pathString, pathEnd]
  | cons a l ih =>
    have h₁ : ∑ x, (if sideAt w x = sideAt v (a : ZMod 4) then θ else 0) =
        if w = v then θ else 0 := one v _
    have h₂ : ∑ x, (if sideAt w x = opp (sideAt v (a : ZMod 4)) then θ else 0) =
        if w = pathEnd v [a] then θ else 0 := two v _
    simp only [pathString, sum_add_distrib, sum_sub_distrib, ih]
    rw [h₁, h₂, show pathEnd (pathEnd v [a]) l = pathEnd v (a :: l) from rfl]
    ring

omit [NeZero M] in
private theorem near_opp (f : Flag M) : Near 1 f.1 (opp f).1 := by
  refine ⟨_, _, ?_, ?_, rfl⟩ <;> rcases dir_cases f.2 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
    rw [e] <;> simp

omit [NeZero M] in
private theorem near_trans {R R' : ℕ} {t u w : Tile M} (h : Near R t u) (h' : Near R' u w) :
    Near (R + R') t w := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨c, d, hc, hd, rfl⟩ := h'
  refine ⟨a + c, b + d, ?_, ?_, Prod.ext ?_ ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add ha hc)
  · push_cast; exact (abs_add_le _ _).trans (add_le_add hb hd)
  · simp only [move]; push_cast; ring
  · simp only [move]; push_cast; ring

omit [NeZero M] in
private theorem near_mono {R R' : ℕ} {t u : Tile M} (hR : R ≤ R') (h : Near R t u) :
    Near R' t u := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  exact ⟨a, b, by omega, by omega, e⟩

/-! ### One of the eight terms -/

variable {v : Tile M} {l m : List ℤ} {c c' : ℤ} {f g : Flag M}

omit [NeZero M] in
/-- The string at the mark where the path starts. -/
theorem Leaves.string_stem (h : D.Leaves r v l c f) (θ : ℝ) : pathString θ v l (stem f) = θ := by
  rw [pathString_eq_count, h.once, List.count_eq_zero_of_not_mem (h.stems f h.mark.1).1]
  simp

omit [NeZero M] in
theorem Leaves.string_stem_ne (h : D.Leaves r v l c f) (θ : ℝ) {x : Flag M} (hx : D.wall x = true)
    (hne : x ≠ f) : pathString θ v l (stem x) = 0 :=
  pathString_eq_zero_of_notMem (fun h' ↦ hne ((h.stems x hx).2 h')) (h.stems x hx).1

omit [NeZero M] in
theorem Leaves.string_wall (h : D.Leaves r v l c f) (hw : ∀ x, D.wall (opp x) = D.wall x) (θ : ℝ)
    {x : Flag M} (hx : D.wall x = true) : pathString θ v l x = 0 := by
  refine pathString_eq_zero_of_notMem (fun h' ↦ ?_) fun h' ↦ ?_
  · rw [h.wall x h'] at hx; exact absurd hx (by simp)
  · rw [← hw, h.wall _ h'] at hx; exact absurd hx (by simp)

omit [NeZero M] in
/-- The first side of the path starts at the corner of the mark. -/
theorem Leaves.start (h : D.Leaves r v l c f) :
    stem f = sideAt v (f.2 + 2) ∧ f = sideAt v (f.2 + 3) := by
  have h₁ := h.first
  cases l with
  | nil => simp [sides] at h₁
  | cons a l =>
    have h₂ : stem f = sideAt v (a : ZMod 4) := by simpa [sides, eq_comm] using h₁
    obtain ⟨e₁, e₂⟩ := eq_sideAt_of_stem h₂
    exact ⟨h₂.trans (congrArg _ e₁), e₂⟩

/-- One of the eight terms, for two paths with their marked steps. -/
def term (lam : ℝ) (D : Diagram M) (v : Tile M) (l : List ℤ) (c : ℤ) (m : List ℤ) (c' : ℤ) :
    Diagram M := (D.mark lam v l c).mark lam v m c'

omit [NeZero M] in
private theorem source_term_iff (hs : ∀ x, D.source x = none) (x : Flag M) :
    (term lam D v l c m c').source x ≠ none ↔ (x = lastSide v l c ∨ x = opp (lastSide v l c)) ∨
      x = lastSide v m c' ∨ x = opp (lastSide v m c') := by
  change (if x = lastSide v m c' ∨ x = opp (lastSide v m c') then some (false, lam * c' / 2) else
    if x = lastSide v l c ∨ x = opp (lastSide v l c) then some (false, lam * c / 2) else
      D.source x) ≠ none ↔ _
  rw [hs x]
  split_ifs with h₁ h₂ <;> simp [*]

omit [NeZero M] in
private theorem charge_term (w : Tile M) : (term lam D v l c m c').charge w = D.charge w +
    ((if w = v then lam + π else 0) - if w = pathEnd v l then lam + π else 0) +
      ((if w = v then lam + π else 0) - if w = pathEnd v m then lam + π else 0) := by
  rw [← sum_pathString, ← sum_pathString, charge, charge, ← sum_add_distrib, ← sum_add_distrib]
  rfl

omit [NeZero M] in
/-- The data of a term are those of `D`, with complete strings at the mark. -/
theorem Leaves.term_drop (hl : D.Leaves r v l c f) (hm : D.Leaves r v m c' g) (hfg : f ≠ g) :
    (term lam D v l c m c').drop lam f = D.drop lam f - (lam + π) / lam ∧
      (term lam D v l c m c').drop lam g = D.drop lam g - (lam + π) / lam ∧
      ∀ x, D.wall x = true → x ≠ f → x ≠ g → (term lam D v l c m c').drop lam x = D.drop lam x := by
  have e : ∀ x, (term lam D v l c m c').drop lam x = D.base x - D.base (along x 1) -
      (D.string (stem x) + pathString (lam + π) v l (stem x) + pathString (lam + π) v m (stem x)) /
        lam := fun _ ↦ rfl
  refine ⟨?_, ?_, fun x hx h₁ h₂ ↦ ?_⟩ <;> rw [e, drop]
  · rw [hl.string_stem, hm.string_stem_ne _ hl.mark.1 hfg]; ring
  · rw [hm.string_stem, hl.string_stem_ne _ hm.mark.1 hfg.symm]; ring
  · rw [hl.string_stem_ne _ hx h₁, hm.string_stem_ne _ hx h₂]; ring

omit [NeZero M] in
/-- The distant points of a term are those of `D`. -/
theorem Leaves.term_point (hD : D.Regular r) (hs : ∀ x, D.source x = none)
    (hl : D.Leaves r v l c f) (hm : D.Leaves r v m c' g) (w : Tile M) :
    ((term lam D v l c m c').Point w ↔ D.Point w) ∧
      (D.Point w → (term lam D v l c m c').charge w = D.charge w) := by
  have hr := hD.pos
  -- A distant point is neither an end of a path nor next to a marked step.
  have away : ∀ {l : List ℤ} {c : ℤ} {f : Flag M}, D.Leaves r v l c f → D.Point w →
      ∀ x : Flag M, Near (4 * r) w x.1 → x ≠ lastSide v l c ∧ x ≠ opp (lastSide v l c) := by
    intro l c f h hw x hx
    refine ⟨fun e ↦ h.points w hw (e ▸ near_mono (by omega) hx), fun e ↦ h.points w hw ?_⟩
    have := near_trans hx (near_opp x)
    rwa [e, opp_opp] at this
  have start : D.Point w → w ≠ v := fun hw e ↦ by
    have := (hw.2 (f.2 + 3)).1
    rw [e, ← hl.start.2, hl.mark.1] at this
    exact absurd this (by simp)
  have ne : ∀ {l : List ℤ} {c : ℤ} {f : Flag M}, D.Leaves r v l c f → D.Point w →
      w ≠ pathEnd v l := fun {l c f} h hw e ↦
    (away h hw _ (near_sideAt (by omega) w (c : ZMod 4))).1 (by rw [e]; rfl)
  have ch : D.Point w → (term lam D v l c m c').charge w = D.charge w := fun hw ↦ by
    rw [charge_term, ite_eq_right (start hw), ite_eq_right (ne hl hw), ite_eq_right (ne hm hw)]
    ring
  refine ⟨⟨fun hw ↦ ?_, fun hw ↦ ⟨by rw [ch hw]; exact hw.1, fun a ↦ ⟨(hw.2 a).1, ?_⟩⟩⟩, ch⟩
  · have h₁ : w ≠ v := fun e ↦ by
      have : D.wall (sideAt w (f.2 + 3)) = false := (hw.2 (f.2 + 3)).1
      rw [e, ← hl.start.2, hl.mark.1] at this
      exact absurd this (by simp)
    have h₂ : w ≠ pathEnd v l := fun e ↦
      (source_term_iff hs _).2 (.inl (.inl rfl)) (e ▸ (hw.2 (c : ZMod 4)).2)
    have h₃ : w ≠ pathEnd v m := fun e ↦
      (source_term_iff hs _).2 (.inr (.inl rfl)) (e ▸ (hw.2 (c' : ZMod 4)).2)
    have := hw.1
    rw [charge_term, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃] at this
    exact ⟨by simpa using this, fun a ↦ ⟨(hw.2 a).1, hs _⟩⟩
  · by_contra h
    have hn := near_sideAt (R := 4 * r) (by omega) w a
    rcases (source_term_iff hs _).1 h with (h | h) | h | h
    exacts [(away hl hw _ hn).1 h, (away hl hw _ hn).2 h, (away hm hw _ hn).1 h,
      (away hm hw _ hn).2 h]

omit [NeZero M] in
/-- **A term is regular.** Its strings are complete near the mark, since its marked steps are far
from there. -/
theorem Leaves.term_regular (hD : D.Regular r) (hs : ∀ x, D.source x = none)
    (hl : D.Leaves r v l c f) (hm : D.Leaves r v m c' g) (ha : Apart r v l c m c') :
    (term lam D v l c m c').Regular r := by
  have hr := hD.pos
  have str : ∀ x, (term lam D v l c m c').string x = D.string x + pathString (lam + π) v l x +
      pathString (lam + π) v m x := fun _ ↦ rfl
  have hopp : ∀ x, (term lam D v l c m c').string (opp x) = -(term lam D v l c m c').string x := by
    intro x
    rw [str, str, hD.string_opp, pathString_opp, pathString_opp]; ring
  have pt := fun w ↦ (hl.term_point (lam := lam) hD hs hm w).1
  -- The two marked steps.
  have last : ∀ {l : List ℤ} {c : ℤ} {f : Flag M}, D.Leaves r v l c f → ∀ x,
      (x = lastSide v l c ∨ x = opp (lastSide v l c)) → Near 1 (lastSide v l c).1 x.1 := by
    rintro l c f - x (rfl | rfl)
    · exact ⟨0, 0, by simp, by simp, by simp [move]⟩
    · exact near_opp _
  have clean : ∀ {l : List ℤ} {c : ℤ} {f : Flag M}, D.Leaves r v l c f → ∀ x,
      (x = lastSide v l c ∨ x = opp (lastSide v l c)) → ∀ y : Flag M, Near (4 * r) x.1 y.1 →
        D.wall y = false := fun h x hx y hy ↦
    h.far y (near_mono (by omega) (near_trans (last h x hx) hy))
  have apart : ∀ x y : Flag M, (x = lastSide v l c ∨ x = opp (lastSide v l c)) →
      (y = lastSide v m c' ∨ y = opp (lastSide v m c')) → ¬Near (4 * r) x.1 y.1 :=
    fun x y hx hy hn ↦ ha.1 (near_mono (by omega)
      (near_trans (near_trans (last hl x hx) hn) (near_symm (last hm y hy))))
  have quiet : ∀ x, (term lam D v l c m c').source x ≠ none →
      (term lam D v l c m c').string x = 0 ∧ D.wall x = false := by
    have self : ∀ x : Flag M, Near (4 * r) x.1 x.1 := fun x ↦
      ⟨0, 0, by simp, by simp, by simp [move]⟩
    have s₁ : (term lam D v l c m c').string (lastSide v l c) = 0 := by
      rw [str, hl.string, pathString_eq_zero_of_notMem hl.simple.1 hl.simple.2,
        pathString_eq_zero_of_notMem ha.2.1.1 ha.2.1.2]; ring
    have s₂ : (term lam D v l c m c').string (lastSide v m c') = 0 := by
      rw [str, hm.string, pathString_eq_zero_of_notMem hm.simple.1 hm.simple.2,
        pathString_eq_zero_of_notMem ha.2.2.1 ha.2.2.2]; ring
    intro x hx
    rcases (source_term_iff hs x).1 hx with h | h
    · refine ⟨?_, clean hl x h x (self x)⟩
      rcases h with rfl | rfl
      exacts [s₁, by rw [hopp, s₁, neg_zero]]
    · refine ⟨?_, clean hm x h x (self x)⟩
      rcases h with rfl | rfl
      exacts [s₂, by rw [hopp, s₂, neg_zero]]
  exact
  { even := hD.even
    size := hD.size
    pos := hr
    wall_opp := hD.wall_opp
    source_opp := fun x ↦ by
      change (if opp x = lastSide v m c' ∨ opp x = opp (lastSide v m c') then
          some (false, lam * c' / 2) else if opp x = lastSide v l c ∨ opp x = opp (lastSide v l c)
          then some (false, lam * c / 2) else D.source (opp x)) =
        if x = lastSide v m c' ∨ x = opp (lastSide v m c') then some (false, lam * c' / 2) else
          if x = lastSide v l c ∨ x = opp (lastSide v l c) then some (false, lam * c / 2) else
            D.source x
      simp only [opp_eq_iff, opp_opp, hs, or_comm]
    string_opp := hopp
    string_wall := fun x hx ↦ by
      rw [str, hD.string_wall x hx, hl.string_wall hD.wall_opp _ hx,
        hm.string_wall hD.wall_opp _ hx]; ring
    string_source := quiet
    straight := hD.straight
    long := hD.long
    gap := hD.gap
    flat := fun x hx hx' hn ↦ by
      obtain ⟨h₁, h₂⟩ := hD.flat x hx hx' hn
      refine ⟨h₁, ?_⟩
      rw [str, h₂, hl.string_stem_ne _ hx fun e ↦ hn (e ▸ hl.mark),
        hm.string_stem_ne _ hx fun e ↦ hn (e ▸ hm.mark)]; ring
    tip := hD.tip
    mark_tip := hD.mark_tip
    mark_mark := hD.mark_mark
    ends := fun w hw ↦ by
      by_cases h₁ : w = v
      · exact .inr (.inl ⟨f, hl.mark, h₁ ▸ hl.start.1⟩)
      by_cases h₂ : w = pathEnd v l
      · exact .inr (.inr ⟨(c : ZMod 4), (source_term_iff hs _).2 (.inl (.inl (by rw [h₂]; rfl)))⟩)
      by_cases h₃ : w = pathEnd v m
      · exact .inr (.inr ⟨(c' : ZMod 4), (source_term_iff hs _).2 (.inr (.inl (by rw [h₃]; rfl)))⟩)
      rw [charge_term, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃] at hw
      rcases hD.ends w (by simpa using hw) with h | h | ⟨a, h⟩
      · exact .inl ((pt w).2 h)
      · exact .inr (.inl h)
      · exact absurd (hs _) h
    source_far := fun x y hx hn ↦ by
      rcases (source_term_iff hs x).1 hx with h | h
      · refine ⟨clean hl x h y hn, fun hy ↦ ?_⟩
        rcases (source_term_iff hs y).1 hy with h' | h'
        · rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [opp_opp]
        · exact absurd hn (apart x y h h')
      · refine ⟨clean hm x h y hn, fun hy ↦ ?_⟩
        rcases (source_term_iff hs y).1 hy with h' | h'
        · exact absurd (near_symm hn) (apart y x h' h)
        · rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [opp_opp]
    point_wall := fun w x hw a b h₁ h₂ h₃ h₄ e ↦ by
      have hw' := (pt w).1 hw
      refine ⟨(hD.point_wall w x hw' a b h₁ h₂ h₃ h₄ e).1, ?_⟩
      have hn : Near (4 * r) w x.1 := ⟨a, b, by push_cast; rw [abs_le]; omega, by
        push_cast; rw [abs_le]; omega, e⟩
      by_contra h
      rcases (source_term_iff hs x).1 h with h' | h'
      · exact hl.points w hw' (near_trans hn (near_symm (last hl x h')))
      · exact hm.points w hw' (near_trans hn (near_symm (last hm x h')))
    point_point := fun w w' hw hw' ↦ hD.point_point w w' ((pt w).1 hw) ((pt w').1 hw') }

/-- **The eight terms are ready.** The hypotheses are on `D` and on the two paths only. `D` has no
marked step. Its marks `f` and `g` are the two banks of `p`, with the drop `-s`. Both paths start
there, and their last two steps are far from everything. The strings at `p` are not complete in `D`.
They are complete in each of the eight terms, because its marked step is one of these last steps. -/
theorem ready_of_leaves {lam : ℝ} (h₀ : 0 < lam) (h₁ : lam < π / 2) {J r : ℕ} {D : Diagram M}
    {v : Tile M} {l m : List ℤ} {a : Fin 2 → ℤ} {b : ℤ} {f g : Flag M} (hD : D.Regular r)
    (hsource : ∀ h, D.source h = none) (hfg : f ≠ g)
    (hf : D.drop lam f = -(π / (2 * lam) - 1 / 2)) (hg : D.drop lam g = -(π / (2 * lam) - 1 / 2))
    (hl : ∀ e i : Fin 2, D.Leaves r v (l ++ List.replicate i (a e)) (a e) f)
    (hm : ∀ j : Fin 2, D.Leaves r v (m ++ List.replicate j b) b g)
    (hlm : ∀ e i j : Fin 2, Apart r v (l ++ List.replicate i (a e)) (a e)
      (m ++ List.replicate j b) b)
    (h8 : #{h | D.Mark h} = 8) (h4 : D.markCount lam 1 0 = 4)
    (h2 : D.markCount lam 1 (2 * cos lam) = 2) (hJ : #{w | D.Point w} ≤ J)
    (hpos : ∀ w, D.Point w → 0 < D.charge w) {β : Diagram M → ℝ}
    (hβ : ∀ p ∈ D.stencilTerms lam v l m a b, β p.2 = β D) :
    Ready lam J r D (D.stencilTerms lam v l m a b) β := by
  refine ⟨hJ, hpos, fun p hp ↦ ?_⟩
  have hβp := hβ p hp
  simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
  have hl := hl e i
  have hm := hm j
  have ha := hlm e i j
  obtain ⟨d₁, d₂, d₃⟩ := hl.term_drop (lam := lam) hm hfg
  have pt := hl.term_point (lam := lam) hD hsource hm
  obtain ⟨w₁, w₂⟩ := arcWeight_p h₀ h₁
  obtain ⟨w₃, -⟩ := arcWeight_p_without_string h₀ h₁
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₁⟩
  set E := term lam D v (l ++ List.replicate i (a e)) (a e) (m ++ List.replicate j b) b with hE
  -- The weights at the two banks of `p`, with and without the string.
  have ef : arcWeight lam (E.drop lam f) = 1 ∧ arcWeight lam (-E.drop lam f) = 0 := by
    have e' : -E.drop lam f = π / (2 * lam) - 1 / 2 + (lam + π) / lam := by rw [d₁, hf]; ring
    rw [e', d₁, hf]; exact ⟨w₁, w₂⟩
  have eg : arcWeight lam (E.drop lam g) = 1 ∧ arcWeight lam (-E.drop lam g) = 0 := by
    have e' : -E.drop lam g = π / (2 * lam) - 1 / 2 + (lam + π) / lam := by rw [d₂, hg]; ring
    rw [e', d₂, hg]; exact ⟨w₁, w₂⟩
  have df : arcWeight lam (D.drop lam f) = 0 := by rw [hf]; exact w₃
  have dg : arcWeight lam (D.drop lam g) = 0 := by rw [hg]; exact w₃
  refine ⟨hl.term_regular hD hsource hm ha, hβp, h8, ?_, ?_, fun x ↦ ?_⟩
  · have key : univ.filter (fun x ↦ E.Mark x ∧ arcWeight lam (E.drop lam x) = 1 ∧
        arcWeight lam (-E.drop lam x) = 0) = insert f (insert g (univ.filter fun x ↦ D.Mark x ∧
          arcWeight lam (D.drop lam x) = 1 ∧ arcWeight lam (-D.drop lam x) = 0)) := by
      ext x
      simp only [mem_insert, mem_filter, mem_univ, true_and]
      by_cases hxf : x = f
      · rw [hxf]; exact iff_of_true ⟨hl.mark, ef⟩ (.inl rfl)
      by_cases hxg : x = g
      · rw [hxg]; exact iff_of_true ⟨hm.mark, eg⟩ (.inr (.inl rfl))
      simp only [hxf, hxg, false_or]
      refine and_congr_right fun hx : D.Mark x ↦ ?_
      rw [d₃ x hx.1 hxf hxg]
    change #(univ.filter fun x ↦ E.Mark x ∧ arcWeight lam (E.drop lam x) = 1 ∧
      arcWeight lam (-E.drop lam x) = 0) = 6
    rw [key, card_insert_of_notMem, card_insert_of_notMem]
    · exact congrArg (· + 1 + 1) h4
    · simp [dg]
    · simp [df, hfg]
  · refine Eq.trans (congrArg card (filter_congr fun x _ ↦ ?_)) h2
    by_cases hxf : x = f
    · rw [hxf]
      refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
      · have := ef.2.symm.trans h.2.2; linarith
      · have := h.2.1; rw [df] at this; exact zero_ne_one this
    by_cases hxg : x = g
    · rw [hxg]
      refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
      · have := eg.2.symm.trans h.2.2; linarith
      · have := h.2.1; rw [dg] at this; exact zero_ne_one this
    refine and_congr_right fun hx : D.Mark x ↦ ?_
    change arcWeight lam (E.drop lam x) = _ ∧ arcWeight lam (-E.drop lam x) = _ ↔ _
    rw [d₃ x hx.1 hxf hxg]
  · refine congrArg card (filter_congr fun w _ ↦ ?_)
    change E.Point w ∧ E.charge w = x ↔ _
    rw [(pt w).1]
    exact and_congr_right fun hw ↦ by rw [(pt w).2 hw]

end Diagram
end StatMech.Tiles
