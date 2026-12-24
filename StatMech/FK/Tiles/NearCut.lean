module

public import StatMech.FK.Tiles.Reflected
public import StatMech.FK.Tiles.Cut

/-!
# Tiles and corners near a cut

* `Diagram.half_iff_of_near`: all tiles near a tile far from the cut are in the same half.
* `Diagram.WeakClear`: a diagram with no data near the cut, apart from strings which cross it.
* `Diagram.mirrorCorner_of_onCut`: the corners on the cut are their own mirror images.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

namespace Diagram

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
structure WeakClear (r : ℕ) (D : Diagram M) (axis : Bool) (k : ZMod M) : Prop where
  string : ∀ f, OnCut axis k f → D.string f = 0
  flag : ∀ f g, OnCut axis k g → Near (4 * r + 1) g.1 f.1 → D.wall f = false ∧ D.source f = none
  point : ∀ v g, OnCut axis k g → Near (4 * r) g.1 v → ¬D.Point v

theorem Clear.weak (h : D.Clear r axis k) : D.WeakClear r axis k where
  string := h.string
  flag := h.flag
  point v g hg hn := h.point v g hg (by
    obtain ⟨a, b, ha, hb, e⟩ := hn
    push_cast at ha hb
    exact ⟨a, b, by push_cast; omega, by push_cast; omega, e⟩)

theorem Clear.weak_reflect [NeZero M] (hD : D.Regular r) (h : D.Clear r axis k) :
    (D.reflect axis k).WeakClear r axis k where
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

theorem near_symm {R : ℕ} {t u : Tile M} (h : Near R t u) : Near R u t := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨-a, -b, by rwa [abs_neg], by rwa [abs_neg], by simp [move]⟩

theorem near_along (f : Flag M) {R : ℕ} {x : ℤ} (hx : |x| ≤ R) : Near R f.1 (along f x).1 := by
  refine ⟨_, _, ?_, ?_, rfl⟩ <;> rw [abs_le] at hx ⊢ <;>
    rcases dir_cases (f.2 + 1) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
    simp only <;> omega

/-- No charge is on the cut. -/
theorem WeakClear.charge_eq_zero (h : D.WeakClear r axis k) (hr : 0 < r) {v : Tile M}
    (hv : OnCut axis k (cutSide axis v)) : D.charge v = 0 := by
  by_contra hc
  have hn : ∀ a, Near 1 (cutSide axis v).1 (sideAt v a).1 := by
    have h₁ : ∀ c ∈ ({-1, 0, 1} : Finset ℤ), |c| ≤ ((1 : ℕ) : ℤ) := by decide
    obtain ⟨x, y⟩ := v
    intro a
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
  refine h.point v _ hv (near_symm (near_sideAt (by omega) v _)) ⟨hc, fun a ↦ h.flag _ _ hv ?_⟩
  obtain ⟨x, y, hx, hy, e⟩ := hn a
  push_cast at hx hy
  exact ⟨x, y, by push_cast; omega, by push_cast; omega, e⟩

end Diagram
end StatMech.Tiles
