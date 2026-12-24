module

public import StatMech.FK.Tiles.Reflected
public import StatMech.FK.Tiles.Cut

/-!
# Two regular diagrams joined along a cut

* `Diagram.regular_join_reflect`: a reflection of a regular diagram in a cut which is far from its
  data gives a regular diagram. In particular the strings at a reflected mark are complete.

This is used in Step 2 of [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534).
Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

namespace Diagram

/-- Two diagrams have the same walls, and the same strings near the cut. -/
def Agree (r : ℕ) (D : Diagram M) (axis : Bool) (k : ZMod M) (D' : Diagram M) : Prop :=
  D.wall = D'.wall ∧ D.base = D'.base ∧ D.high = D'.high ∧
    ∀ f g, OnCut axis k g → Near (4 * r + 1) g.1 f.1 → D.string f = D'.string f

variable {axis : Bool} {k : ZMod M} {r : ℕ} {D A B : Diagram M}

/-! ### Tiles far from the cut -/

theorem half_move_iff (t : Tile M) (a b : ℤ) : Half axis k (move t a b) ↔
    Half axis k (if axis then move t 0 b else move t a 0) := by
  cases axis <;> simp [Half, move]

private theorem half_line {R : ℕ} {t : Tile M} {p q : ℤ}
    (hpq : (p = 1 ∨ p = -1) ∧ q = 0 ∨ p = 0 ∧ (q = 1 ∨ q = -1))
    (h : ∀ g : Flag M, OnCut axis k g → ¬Near R g.1 t) : ∀ n : ℕ, n ≤ R →
      (Half axis k (move t (n * p) (n * q)) ↔ Half axis k t) := by
  intro n
  induction n with
  | zero => intro _; simp [move]
  | succ n ih =>
    intro hn
    rw [← ih (by omega)]
    by_contra hc
    obtain ⟨d, hd⟩ : ∃ d, dir d = (p, q) := by
      rcases hpq with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
    refine h (move t (n * p) (n * q), d) (fun hc' ↦ hc ?_) ⟨-(n * p), -(n * q), ?_, ?_, ?_⟩
    · rw [hc']
      simp only [opp, hd]
      refine iff_of_eq (congrArg _ (Prod.ext ?_ ?_)) <;> simp only [move] <;> push_cast <;> ring
    · rcases hpq with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> rw [abs_le] <;> omega
    · rcases hpq with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> rw [abs_le] <;> omega
    · refine Prod.ext ?_ ?_ <;> simp only [move] <;> push_cast <;> ring

/-- All tiles near a tile which is far from the cut are in the same half. -/
theorem half_iff_of_near {R : ℕ} {t u : Tile M} (h : ∀ g : Flag M, OnCut axis k g → ¬Near R g.1 t)
    (hu : Near R t u) : Half axis k u ↔ Half axis k t := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  rw [half_move_iff]
  have key : ∀ (c p q : ℤ), |c| ≤ R → ((p = 1 ∨ p = -1) ∧ q = 0 ∨ p = 0 ∧ (q = 1 ∨ q = -1)) →
      (Half axis k (move t (c * p) (c * q)) ↔ Half axis k t) := fun c p q hc hpq ↦ by
    obtain ⟨n, rfl | rfl⟩ := c.eq_nat_or_neg
    · exact half_line hpq h n (by rw [abs_le] at hc; omega)
    · have := half_line (p := -p) (q := -q) (by omega) h n (by rw [abs_le] at hc; omega)
      rwa [mul_neg, mul_neg, ← neg_mul, ← neg_mul] at this
  cases axis
  · simpa using key a 1 0 ha (by omega)
  · simpa using key b 0 1 hb (by omega)

/-- What a cut needs: nothing is close to it, and no string runs along it. -/
structure Apart (r : ℕ) (D : Diagram M) (axis : Bool) (k : ZMod M) : Prop where
  string : ∀ f, OnCut axis k f → D.string f = 0
  flag : ∀ f g, OnCut axis k g → Near (4 * r + 1) g.1 f.1 → D.wall f = false ∧ D.source f = none
  point : ∀ v g, OnCut axis k g → Near (4 * r) g.1 v → ¬D.Point v

theorem Clear.apart (h : D.Clear r axis k) : D.Apart r axis k where
  string := h.string
  flag := h.flag
  point v g hg hn := h.point v g hg (by
    obtain ⟨a, b, ha, hb, e⟩ := hn
    push_cast at ha hb
    exact ⟨a, b, by push_cast; omega, by push_cast; omega, e⟩)

theorem Clear.apart_reflect [NeZero M] (hD : D.Regular r) (h : D.Clear r axis k) :
    (D.reflect axis k).Apart r axis k where
  string f hf := h.string _ ((onCut_mirror hD.even).2 hf)
  flag f g hg hn := by
    obtain ⟨h₁, h₂⟩ := h.flag (mirror axis k f) _ ((onCut_mirror hD.even).2 hg) (by
      rw [mirror_eq, mirror_eq]; exact near_mirrorTile axis k hn)
    exact ⟨h₁, by simp only [Diagram.reflect, h₂, Option.map_none]⟩
  point v g hg hn hv := by
    rw [point_reflect axis k hD.string_opp hD.wall_opp hD.source_opp] at hv
    refine h.point _ _ ((onCut_mirror hD.even).2 hg) ?_ hv
    obtain ⟨a, b, ha, hb, e⟩ := hn
    push_cast at ha hb
    rw [abs_le] at ha hb
    rw [mirror_eq, e]
    cases axis
    · refine ⟨1 - a, b, ?_, ?_, Prod.ext ?_ rfl⟩
      · push_cast; rw [abs_le]; omega
      · push_cast; rw [abs_le]; omega
      · simp [mirrorTile, mirrorCorner, move]; ring
    · refine ⟨a, 1 - b, ?_, ?_, Prod.ext rfl ?_⟩
      · push_cast; rw [abs_le]; omega
      · push_cast; rw [abs_le]; omega
      · simp [mirrorTile, mirrorCorner, move]; ring

/-! ### Corners on the cut -/

/-- The side at a corner which is on the cut if the corner is. -/
def cutSide (axis : Bool) (v : Tile M) : Flag M := sideAt v (if axis then 0 else 3)

theorem half_sideAt {v : Tile M} (h : ¬OnCut axis k (cutSide axis v)) (a : Fin 4) :
    Half axis k (sideAt v a).1 ↔ Half axis k v := by
  rw [OnCut, not_not] at h
  obtain ⟨x, y⟩ := v
  cases axis <;> simp [Half, cutSide, sideAt, opp, move, dir] at h ⊢ <;> fin_cases a <;> simp [h]

theorem mirror_of_onCut [NeZero M] (heven : Even M) {f : Flag M} (h : OnCut axis k f) :
    mirror axis k f = opp f := by
  by_cases h₁ : Half axis k f.1
  · exact mirror_eq_opp heven h₁ fun h₂ ↦ h (iff_of_true h₁ h₂)
  · have h₂ : Half axis k (opp f).1 := by
      by_contra h₂
      exact h (iff_of_false h₁ h₂)
    have := mirror_eq_opp heven h₂ (by rwa [opp_opp])
    rw [mirror_opp] at this
    rw [← opp_opp (mirror axis k f), this, opp_opp]

theorem mirrorCorner_of_onCut [NeZero M] (heven : Even M) {v : Tile M}
    (h : OnCut axis k (cutSide axis v)) : mirrorCorner axis k v = v := by
  have h := mirror_of_onCut heven h
  obtain ⟨x, y⟩ := v
  cases axis
  · have : 2 * k - 1 - (x - 1) = x - 1 + 1 := by
      simpa [mirror, cutSide, sideAt, opp, move, dir] using congrArg (·.1.1) h
    exact Prod.ext (by simp only [mirrorCorner]; simp; linear_combination this) rfl
  · have : 2 * k - 1 - (y - 1) = y - 1 + 1 := by
      simpa [mirror, cutSide, sideAt, opp, move, dir] using congrArg (·.1.2) h
    exact Prod.ext rfl (by simp only [mirrorCorner]; simp; linear_combination this)

theorem near_sideAt {R : ℕ} (hR : 1 ≤ R) (v : Tile M) (a : Fin 4) : Near R v (sideAt v a).1 := by
  obtain ⟨x, y⟩ := v
  have h : ∀ c ∈ ({0, -1} : Finset ℤ), |c| ≤ (R : ℤ) := by
    intro c hc
    rw [mem_insert, mem_singleton] at hc
    rw [abs_le]; omega
  fin_cases a
  · exact ⟨0, -1, h _ (by simp), h _ (by simp), by simp [sideAt, move, sub_eq_add_neg]⟩
  · exact ⟨0, 0, h _ (by simp), h _ (by simp), by simp [sideAt, move]⟩
  · exact ⟨-1, 0, h _ (by simp), h _ (by simp), by simp [sideAt, move, sub_eq_add_neg]⟩
  · exact ⟨-1, -1, h _ (by simp), h _ (by simp), by simp [sideAt, move, sub_eq_add_neg]⟩

/-! ### Joined diagrams -/

/-- A diagram which is `A` at some flags. -/
structure Same (E A : Diagram M) (f : Flag M) : Prop where
  wall : E.wall f = A.wall f
  base : E.base f = A.base f
  high : E.high f = A.high f
  string : E.string f = A.string f
  source : E.source f = A.source f

/-- A diagram which coincides in each half with a regular one that has nothing near the cut. -/
theorem regular_of_halves [NeZero M] {E : Diagram M} (hA : A.Regular r) (hB : B.Regular r)
    (kA : A.Apart r axis k) (kB : B.Apart r axis k)
    (eA : ∀ f, Half axis k f.1 → E.Same A f) (eB : ∀ f, ¬Half axis k f.1 → E.Same B f)
    (hc : ∀ v, OnCut axis k (cutSide axis v) → E.charge v = 0) : E.Regular r := by
  -- Near a tile which is far from the cut, `E` is one of the two diagrams.
  have loc : ∀ {R : ℕ} {t : Tile M}, (∀ g : Flag M, OnCut axis k g → ¬Near R g.1 t) →
      ∃ C : Diagram M, C.Regular r ∧ C.Apart r axis k ∧
        ∀ f : Flag M, Near R t f.1 → E.Same C f := by
    intro R t ht
    by_cases h : Half axis k t
    · exact ⟨A, hA, kA, fun f hf ↦ eA f ((half_iff_of_near ht hf).2 h)⟩
    · exact ⟨B, hB, kB, fun f hf ↦ eB f fun h' ↦ h ((half_iff_of_near ht hf).1 h')⟩
  have flag : ∀ f, (E.wall f = true ∨ E.source f ≠ none) → ∀ g : Flag M, OnCut axis k g →
      ¬Near (4 * r + 1) g.1 f.1 := by
    intro f hf g hg hn
    by_cases h : Half axis k f.1
    · obtain ⟨h₁, h₂⟩ := kA.flag f g hg hn
      rw [(eA f h).wall, (eA f h).source, h₁, h₂] at hf
      simp at hf
    · obtain ⟨h₁, h₂⟩ := kB.flag f g hg hn
      rw [(eB f h).wall, (eB f h).source, h₁, h₂] at hf
      simp at hf
  have hr := hA.pos
  have self : ∀ {R : ℕ} (t : Tile M), Near R t t := fun t ↦ ⟨0, 0, by simp, by simp, by simp [move]⟩
  have line : ∀ (f : Flag M) (x : ℤ), |x| ≤ 4 * r + 1 → Near (4 * r + 1) f.1 (along f x).1 := by
    intro f x hx
    refine ⟨_, _, ?_, ?_, rfl⟩ <;> push_cast <;> rw [abs_le] at hx ⊢ <;>
      rcases dir_cases (f.2 + 1) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      simp only <;> omega
  have nopp : ∀ (f : Flag M) (x : ℤ), |x| ≤ 4 * r → Near (4 * r + 1) f.1 (opp (along f x)).1 := by
    intro f x hx
    refine ⟨x * (dir (f.2 + 1)).1 + (dir f.2).1, x * (dir (f.2 + 1)).2 + (dir f.2).2, ?_, ?_, ?_⟩
    · push_cast; rw [abs_le] at hx ⊢
      rcases dir_cases f.2 with ⟨e', e⟩ | ⟨e', e⟩ | ⟨e', e⟩ | ⟨e', e⟩ <;> rw [e, e'] <;>
        simp [dir] <;> omega
    · push_cast; rw [abs_le] at hx ⊢
      rcases dir_cases f.2 with ⟨e', e⟩ | ⟨e', e⟩ | ⟨e', e⟩ | ⟨e', e⟩ <;> rw [e, e'] <;>
        simp [dir] <;> omega
    · refine Prod.ext ?_ ?_ <;> simp only [opp, along, move] <;> push_cast <;> ring
  have mono : ∀ {R R' : ℕ} {t u : Tile M}, R ≤ R' → Near R t u → Near R' t u :=
    fun h ⟨a, b, ha, hb, e⟩ ↦ ⟨a, b, by omega, by omega, e⟩
  -- The data at a flag come from one diagram.
  have one : ∀ f, ∃ C : Diagram M, C.Regular r ∧ E.Same C f := fun f ↦ by
    by_cases h : Half axis k f.1
    exacts [⟨A, hA, eA f h⟩, ⟨B, hB, eB f h⟩]
  have onC : ∀ f, OnCut axis k f → E.wall f = false ∧ E.source f = none ∧ E.string f = 0 := by
    intro f hf
    by_cases h : Half axis k f.1
    · rw [(eA f h).wall, (eA f h).source, (eA f h).string]
      exact ⟨(kA.flag f f hf (self _)).1, (kA.flag f f hf (self _)).2, kA.string f hf⟩
    · rw [(eB f h).wall, (eB f h).source, (eB f h).string]
      exact ⟨(kB.flag f f hf (self _)).1, (kB.flag f f hf (self _)).2, kB.string f hf⟩
  have both : ∀ f, E.wall (opp f) = E.wall f ∧ E.source (opp f) = E.source f ∧
      E.string (opp f) = -E.string f := by
    intro f
    by_cases hf : OnCut axis k f
    · have hf' : OnCut axis k (opp f) := by rw [OnCut, opp_opp]; exact fun h ↦ hf h.symm
      obtain ⟨h₁, h₂, h₃⟩ := onC _ hf
      obtain ⟨h₁', h₂', h₃'⟩ := onC _ hf'
      rw [h₁, h₂, h₃, h₁', h₂', h₃', neg_zero]
      exact ⟨rfl, rfl, rfl⟩
    · rw [OnCut, not_not] at hf
      by_cases h : Half axis k f.1
      · have e := eA f h
        have e' := eA _ (hf.1 h)
        rw [e.wall, e.source, e.string, e'.wall, e'.source, e'.string]
        exact ⟨hA.wall_opp f, hA.source_opp f, hA.string_opp f⟩
      · have e := eB f h
        have e' := eB _ fun h' ↦ h (hf.2 h')
        rw [e.wall, e.source, e.string, e'.wall, e'.source, e'.string]
        exact ⟨hB.wall_opp f, hB.source_opp f, hB.string_opp f⟩
  -- A corner with a charge is not on the cut.
  have corner : ∀ v, E.charge v ≠ 0 → ∃ C : Diagram M, C.Regular r ∧ C.Apart r axis k ∧
      C.charge v = E.charge v ∧ (∀ a, E.Same C (sideAt v a)) ∧
      ∀ t : Tile M, (∀ g : Flag M, OnCut axis k g → ¬Near (4 * r + 1) g.1 t) → ∀ a,
        Near (4 * r + 1) t (sideAt v a).1 → ∀ f : Flag M, Near (4 * r + 1) t f.1 → E.Same C f := by
    intro v hv
    have h := half_sideAt fun h ↦ hv (hc v h)
    by_cases h' : Half axis k v
    · have e := fun a ↦ eA _ ((h a).2 h')
      refine ⟨A, hA, kA, sum_congr rfl fun a _ ↦ (e a).string.symm, e, fun t ht a ha f hf ↦ ?_⟩
      exact eA f ((half_iff_of_near ht hf).2 ((half_iff_of_near ht ha).1 ((h a).2 h')))
    · have e := fun a ↦ eB _ fun h'' ↦ h' ((h a).1 h'')
      refine ⟨B, hB, kB, sum_congr rfl fun a _ ↦ (e a).string.symm, e, fun t ht a ha f hf ↦ ?_⟩
      exact eB f fun h'' ↦
        h' ((h a).1 ((half_iff_of_near ht ha).2 ((half_iff_of_near ht hf).1 h'')))
  have pointA : ∀ v, E.Point v → Half axis k v → A.Point v := by
    intro v hv h'
    have e := fun a ↦ eA _ ((half_sideAt (fun h ↦ hv.1 (hc v h)) a).2 h')
    refine ⟨?_, fun a ↦ by rw [← (e a).wall, ← (e a).source]; exact hv.2 a⟩
    rw [show A.charge v = E.charge v from sum_congr rfl fun a _ ↦ (e a).string.symm]
    exact hv.1
  have pointB : ∀ v, E.Point v → ¬Half axis k v → B.Point v := by
    intro v hv h'
    have e := fun a ↦ eB _ fun h ↦ h' ((half_sideAt (fun h ↦ hv.1 (hc v h)) a).1 h)
    refine ⟨?_, fun a ↦ by rw [← (e a).wall, ← (e a).source]; exact hv.2 a⟩
    rw [show B.charge v = E.charge v from sum_congr rfl fun a _ ↦ (e a).string.symm]
    exact hv.1
  have point : ∀ v, E.Point v → ∃ C : Diagram M, C.Regular r ∧ C.Point v ∧
      (∀ f : Flag M, Near (4 * r) v f.1 → E.Same C f) ∧
      ∀ w, Near (4 * r) v w → E.Point w → C.Point w := by
    intro v hv
    by_cases h' : Half axis k v
    · have hp := pointA v hv h'
      have hn := fun {u} ↦ half_iff_of_near (u := u) fun g hg hn ↦ kA.point v g hg hn hp
      exact ⟨A, hA, hp, fun f hf ↦ eA f ((hn hf).2 h'), fun w hw h ↦ pointA w h ((hn hw).2 h')⟩
    · have hp := pointB v hv h'
      have hn := fun {u} ↦ half_iff_of_near (u := u) fun g hg hn ↦ kB.point v g hg hn hp
      exact ⟨B, hB, hp, fun f hf ↦ eB f fun h ↦ h' ((hn hf).1 h),
        fun w hw h ↦ pointB w h fun h'' ↦ h' ((hn hw).1 h'')⟩
  -- Near a wall side the marks are those of the same diagram.
  have wall : ∀ f, E.wall f = true → ∃ C : Diagram M, C.Regular r ∧ C.wall f = true ∧
      (∀ g : Flag M, Near (4 * r + 1) f.1 g.1 → E.Same C g) ∧
      ∀ x : ℤ, |x| ≤ 4 * r → (E.Mark (along f x) ↔ C.Mark (along f x)) := by
    intro f hf
    obtain ⟨C, hC, -, e⟩ := loc (flag f (.inl hf))
    refine ⟨C, hC, by rw [← (e f (self _)).wall, hf], e, fun x hx ↦ ?_⟩
    have e₁ := e _ (line f x (by omega))
    have e₂ := e _ (line f (x + 1) (by rw [abs_le] at hx ⊢; omega))
    rw [Mark, Mark, along_add, e₁.wall, e₂.wall, e₁.high, e₂.high]
  have abs_one : |(1 : ℤ)| ≤ 4 * r + 1 := by rw [abs_one]; omega
  exact
  { even := hA.even
    size := hA.size
    pos := hr
    wall_opp := fun f ↦ (both f).1
    source_opp := fun f ↦ (both f).2.1
    string_opp := fun f ↦ (both f).2.2
    string_wall := fun f hf ↦ by
      obtain ⟨C, hC, e⟩ := one f
      rw [e.wall] at hf
      rw [e.string, hC.string_wall f hf]
    string_source := fun f hf ↦ by
      obtain ⟨C, hC, e⟩ := one f
      rw [e.source] at hf
      rw [e.string, e.wall]
      exact hC.string_source f hf
    straight := fun f g hf hg hn ↦ by
      obtain ⟨C, hC, hf', e, -⟩ := wall f hf
      rw [(e g (mono (by omega) hn)).wall] at hg
      exact hC.straight f g hf' hg hn
    long := fun f hf ↦ by
      obtain ⟨C, hC, hf', e, -⟩ := wall f hf
      refine (hC.long f hf').imp (fun h x hx ↦ ?_) fun h x hx ↦ ?_
      · rw [(e _ (line f x (by rw [abs_le]; omega))).wall]; exact h x hx
      · rw [(e _ (line f (-x) (by rw [abs_le]; omega))).wall]; exact h x hx
    gap := fun f hf s hs h x h₁ hx ↦ by
      obtain ⟨C, hC, hf', e, -⟩ := wall f hf
      have hs' : s = 1 ∨ s = -1 := by simpa using hs
      rw [(e _ (line f s (by rcases hs' with rfl | rfl <;> rw [abs_le] <;> omega))).wall] at h
      rw [(e _ (line f (s * x) (by rcases hs' with rfl | rfl <;> rw [abs_le] <;> omega))).wall]
      exact hC.gap f hf' s hs h x h₁ hx
    flat := fun f hf hf₁ hm ↦ by
      obtain ⟨C, hC, hf', e, em⟩ := wall f hf
      have e₁ := e _ (line f 1 abs_one)
      have hm' := em 0 (by simp)
      rw [along_zero] at hm'
      rw [hm'] at hm
      rw [e₁.wall] at hf₁
      rw [e₁.base, (e f (self _)).base, (e (stem f) (line f 1 abs_one)).string]
      exact hC.flat f hf' hf₁ hm
    tip := fun f hf h ↦ by
      obtain ⟨C, hC, hf', e, -⟩ := wall f hf
      have eo := nopp f 0 (by simp)
      rw [along_zero] at eo
      have eo := e _ eo
      rw [(e _ (line f 1 abs_one)).wall, (e _ (line f (-1) (by rw [abs_le]; omega))).wall] at h
      rw [eo.base, eo.high, (e f (self _)).base, (e f (self _)).high]
      exact hC.tip f hf' h
    mark_tip := fun f hf x h₁ h₂ ↦ by
      obtain ⟨C, hC, hf', e, em⟩ := wall f hf.1
      have hm' := em 0 (by simp)
      rw [along_zero] at hm'
      rw [(e _ (line f x (by rw [abs_le]; omega))).wall]
      exact hC.mark_tip f (hm'.1 hf) x h₁ h₂
    mark_mark := fun f hf x h₀ hx ↦ by
      obtain ⟨C, hC, hf', e, em⟩ := wall f hf.1
      have hm' := em 0 (by simp)
      rw [along_zero] at hm'
      rw [em x hx]
      exact hC.mark_mark f (hm'.1 hf) x h₀ hx
    ends := fun v hv ↦ by
      obtain ⟨C, hC, kC, hch, e, e'⟩ := corner v hv
      rcases hC.ends v (by rwa [hch]) with h | ⟨f, hf, h⟩ | ⟨a, h⟩
      · refine .inl ⟨hv, fun a ↦ ?_⟩
        rw [(e a).wall, (e a).source]
        exact h.2 a
      · have ht : ∀ g : Flag M, OnCut axis k g → ¬Near (4 * r + 1) g.1 f.1 := fun g hg hn ↦ by
          have := (kC.flag f g hg hn).1
          rw [hf.1] at this
          exact absurd this (by simp)
        have e₂ := e' f.1 ht (f.2 + 2) (by rw [← h]; exact line f 1 abs_one)
        have e₁ := e₂ _ (line f 1 abs_one)
        refine .inr (.inl ⟨f, ?_, h⟩)
        rw [Mark, (e₂ f (self _)).wall, e₁.wall, (e₂ f (self _)).high, e₁.high]
        exact hf
      · exact .inr (.inr ⟨a, by rwa [(e a).source]⟩)
    source_far := fun f g hf hn ↦ by
      obtain ⟨C, hC, -, e⟩ := loc (flag f (.inr hf))
      have eg := e g (mono (by omega) hn)
      rw [(e f (self _)).source] at hf
      rw [eg.wall, eg.source]
      exact hC.source_far f g hf hn
    point_wall := fun v g hv a b h₁ h₂ h₃ h₄ h ↦ by
      obtain ⟨C, hC, hv', e, -⟩ := point v hv
      have eg := e g ⟨a, b, by push_cast; rw [abs_le]; omega, by push_cast; rw [abs_le]; omega, h⟩
      rw [eg.wall, eg.source]
      exact hC.point_wall v g hv' a b h₁ h₂ h₃ h₄ h
    point_point := fun v w hv hw hn ↦ by
      obtain ⟨C, hC, hv', -, e⟩ := point v hv
      exact hC.point_point v w hv' (e w hn hw) hn }

/-- The charges on the cut vanish, since the strings there are symmetric. -/
private theorem charge_eq_zero [NeZero M] {E : Diagram M} (heven : Even M) {v : Tile M}
    (hv : OnCut axis k (cutSide axis v))
    (h : ∀ a, E.string (mirror axis k (sideAt v a)) = E.string (sideAt v a))
    (ho : ∀ f, E.string (opp f) = -E.string f) : E.charge v = 0 := by
  have key : ∀ a, E.string (sideAt v (flipDir axis a)) = -E.string (sideAt v a) := fun a ↦ by
    rw [← h a, mirror_sideAt, mirrorCorner_of_onCut heven hv, ho, neg_neg]
  have h₀ := key 0
  have h₁ := key 1
  have h₂ := key 2
  have h₃ := key 3
  rw [charge, Fin.sum_univ_four]
  cases axis <;> simp [flipDir] at h₀ h₁ h₂ h₃ <;> linarith

/-- **A reflection keeps a diagram regular.** In particular the strings at a reflected mark are
complete too. The two halves may come from two terms which agree near the cut. -/
theorem regular_join_reflect [NeZero M] {D' : Diagram M} (hD : D.Regular r)
    (hD' : D'.Regular r) (hk : D.Clear r axis k) (hk' : D'.Clear r axis k)
    (h : D.Agree r axis k D') : (join axis k D (D'.reflect axis k)).Regular r ∧
      (join axis k (D'.reflect axis k) D).Regular r := by
  have heven := hD.even
  have hm : ∀ f, Half axis k (mirror axis k f).1 ↔ ¬Half axis k f.1 := fun f ↦ by
    rw [mirror_eq]; exact half_mirrorTile heven ..
  have hR := hD'.reflect axis k
  have kR := hk'.apart_reflect hD'
  -- Near the cut the string at a side is that at its mirror image.
  have near : ∀ v, OnCut axis k (cutSide axis v) → ∀ a,
      D.string (sideAt v a) = D'.string (sideAt v a) ∧
      D.string (mirror axis k (sideAt v a)) = D'.string (mirror axis k (sideAt v a)) := by
    intro v hv a
    have : Near (4 * r + 1) (cutSide axis v).1 (sideAt v a).1 := by
      have hr := hD.pos
      have h₁ : ∀ c ∈ ({-1, 0, 1} : Finset ℤ), |c| ≤ ((4 * r + 1 : ℕ) : ℤ) := by
        intro c hc
        simp only [mem_insert, mem_singleton] at hc
        push_cast; rw [abs_le]; omega
      obtain ⟨x, y⟩ := v
      cases axis <;> fin_cases a
      · exact ⟨1, 0, h₁ _ (by simp), h₁ _ (by simp), by simp [cutSide, sideAt, move]⟩
      · exact ⟨1, 1, h₁ _ (by simp), h₁ _ (by simp), by simp [cutSide, sideAt, move]⟩
      · exact ⟨0, 1, h₁ _ (by simp), h₁ _ (by simp), by simp [cutSide, sideAt, move]⟩
      · exact ⟨0, 0, h₁ _ (by simp), h₁ _ (by simp), by simp [cutSide, sideAt, move]⟩
      · exact ⟨0, 0, h₁ _ (by simp), h₁ _ (by simp), by simp [cutSide, sideAt, move]⟩
      · exact ⟨0, 1, h₁ _ (by simp), h₁ _ (by simp), by simp [cutSide, sideAt, move]⟩
      · exact ⟨-1, 1, h₁ _ (by simp), h₁ _ (by simp), by
          simp [cutSide, sideAt, move, sub_eq_add_neg]⟩
      · exact ⟨-1, 0, h₁ _ (by simp), h₁ _ (by simp), by
          simp [cutSide, sideAt, move, sub_eq_add_neg]⟩
    refine ⟨h.2.2.2 _ _ hv this, h.2.2.2 _ _ ((onCut_mirror heven).2 hv) ?_⟩
    rw [mirror_eq, mirror_eq]
    exact near_mirrorTile axis k this
  have ho : ∀ f, D.string (opp f) = -D.string f := hD.string_opp
  have ho' : ∀ f, (D'.reflect axis k).string (opp f) = -(D'.reflect axis k).string f :=
    hR.string_opp
  have oncut : ∀ f, OnCut axis k f → D.string f = 0 ∧ (D'.reflect axis k).string f = 0 :=
    fun f hf ↦ ⟨hk.string f hf, kR.string f hf⟩
  have same₁ : ∀ {A B : Diagram M} (f : Flag M), Half axis k f.1 → (join axis k A B).Same A f :=
    fun f hf ↦ have e := join_of_half hf; ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩
  have same₂ : ∀ {A B : Diagram M} (f : Flag M), ¬Half axis k f.1 → (join axis k A B).Same B f :=
    fun f hf ↦ have e := join_of_not_half hf; ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩
  have hopp : ∀ {A B : Diagram M}, (∀ f, A.string (opp f) = -A.string f) →
      (∀ f, B.string (opp f) = -B.string f) →
      (∀ f, OnCut axis k f → A.string f = 0 ∧ B.string f = 0) →
      ∀ f, (join axis k A B).string (opp f) = -(join axis k A B).string f := by
    intro A B oA oB o f
    by_cases hf : OnCut axis k f
    · have hf' : OnCut axis k (opp f) := by rw [OnCut, opp_opp]; exact fun h ↦ hf h.symm
      simp only [join, (o _ hf).1, (o _ hf).2, (o _ hf').1, (o _ hf').2, ite_self, neg_zero]
    · rw [OnCut, not_not] at hf
      by_cases h' : Half axis k f.1
      · rw [(same₁ f h').string, (same₁ _ (hf.1 h')).string, oA]
      · rw [(same₂ f h').string, (same₂ _ fun h ↦ h' (hf.2 h)).string, oB]
  constructor
  · refine regular_of_halves hD hR hk.apart kR same₁ same₂ fun v hv ↦
      charge_eq_zero heven hv (fun a ↦ ?_) (hopp ho ho' oncut)
    obtain ⟨n₁, n₂⟩ := near v hv a
    by_cases h' : Half axis k (sideAt v a).1
    · rw [(same₁ _ h').string, (same₂ _ fun h ↦ (hm _).1 h h').string]
      simp only [Diagram.reflect, mirror_mirror, n₁]
    · rw [(same₂ _ h').string, (same₁ _ ((hm _).2 h')).string]
      simp only [Diagram.reflect, n₂]
  · refine regular_of_halves hR hD kR hk.apart same₁ same₂ fun v hv ↦
      charge_eq_zero heven hv (fun a ↦ ?_) (hopp ho' ho fun f hf ↦ (oncut f hf).symm)
    obtain ⟨n₁, n₂⟩ := near v hv a
    by_cases h' : Half axis k (sideAt v a).1
    · rw [(same₁ _ h').string, (same₂ _ fun h ↦ (hm _).1 h h').string]
      simp only [Diagram.reflect, n₂]
    · rw [(same₂ _ h').string, (same₁ _ ((hm _).2 h')).string]
      simp only [Diagram.reflect, mirror_mirror, n₁]

end Diagram
end StatMech.Tiles
