module

public import StatMech.FK.Tiles.CollarBox

/-!
# Tip arcs stay outside the patches of marked banks

A small strand meeting a bank box stays within three radii of the mark. In this window
the wall is solid, so the strand cannot cross to the opposite bank.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {r : ℕ} {D : Diagram M}

omit [NeZero M] in
private theorem bank_step (hD : D.Regular r) {f g : Flag M} (hf : D.Mark f)
    {x y : ℤ} (hx : |x| < 3 * r) (hy : 0 ≤ y) (he : g.1 = place f (x, y))
    (hw : D.wall g = false) :
    ∃ i j : ℤ, |i| ≤ 1 ∧ |j| ≤ 1 ∧ 0 ≤ y + j ∧ (opp g).1 = place f (x + i, y + j) := by
  obtain ⟨q, hq⟩ : ∃ q, g = lift f (x, y) q :=
    ⟨g.2 - 1 - f.2, Prod.ext he (by simp [lift])⟩
  have hd : ∀ d : Fin 4, |(dir d).1| ≤ 1 ∧ |(dir d).2| ≤ 1 ∧ ((dir d).2 < 0 → d = 3) := by
    decide
  obtain ⟨hdx, hdy, hdown⟩ := hd q
  refine ⟨_, _, hdx, hdy, ?_, by rw [hq, opp_lift]; rfl⟩
  by_contra hneg
  rw [abs_le] at hdy
  have hq₃ := hdown (by omega)
  have hy₀ : y = 0 := by omega
  rw [abs_lt] at hx
  rw [hq, hq₃, hy₀, ← along_eq_lift, hD.mark_tip f hf x (by omega) (by omega)] at hw
  contradiction

/-- Every tile of a small strand touching a marked bank box lies on that side of the wall
and within three radii of the mark, in the coordinates of the bank. -/
theorem small_trapped_in_bank (hD : D.Regular r) {f : Flag M} (hf : D.Mark f)
    {σ : Tile M → Bool} {S : Finset (Flag M)} (hS : S ∈ D.strands σ) (hs : Small r S)
    {g : Flag M} (hg : g ∈ S) (hb : g.1 ∈ bankBox r f) {t : Flag M} (ht : t ∈ S) :
    ∃ x y : ℤ, |x| < 3 * r ∧ 0 ≤ y ∧ y < 3 * r ∧ t.1 = place f (x, y) := by
  obtain ⟨a, b, ha, hb₀, hb₂, he⟩ := (mem_filter.mp hb).2
  have hr := hD.pos
  have hM := hD.size
  have hstrand := (strand_eq_iff hD.wall_opp hS).2 hg
  rw [← hstrand, mem_strand] at ht
  induction ht with
  | refl => exact ⟨a, b, by omega, hb₀, by omega, he⟩
  | @tail u v hgu huv ih =>
    rcases huv with rfl | ⟨hw, rfl⟩
    · exact ih
    obtain ⟨x, y, hx, hy, hy₃, hu⟩ := ih
    obtain ⟨i, j, hi, hj, hy', hv⟩ := bank_step hD hf hx hy hu hw
    have hvS : opp u ∈ S := by
      rw [← hstrand, mem_strand]
      exact hgu.tail (.inr ⟨hw, rfl⟩)
    obtain ⟨p, q, hp, hq, hm⟩ := hs g hg _ hvS
    rw [he, hv] at hm
    rw [abs_le] at ha hi hj
    rw [abs_lt] at hx
    have hnear := place_near hm hp hq
      (by simp only; rw [← le_sub_iff_add_le, abs_le]; omega)
      (by simp only; rw [← le_sub_iff_add_le, abs_le]; omega)
    simp only at hnear
    rw [abs_lt, abs_lt] at hnear
    exact ⟨x + i, y + j, by rw [abs_lt]; omega, hy', by omega, hv⟩

omit [NeZero M] in
private theorem bank_wall_dir (hD : D.Regular r) {f t : Flag M} (hf : D.Mark f)
    (hw : D.wall t) {x y : ℤ} (hx : |x| < 3 * r) (hy : 0 ≤ y) (hy₃ : y < 3 * r)
    (ht : t.1 = place f (x, y)) : t.2 = f.2 := by
  have hr := hD.pos
  have hM := hD.size
  rw [abs_lt] at hx
  have hf₀ : place f (0, 0) = f.1 := congrArg Prod.fst (lift_zero f)
  obtain ⟨k, hk, h⟩ := hD.straight f t hf.1 hw (by
    rw [ht]
    exact hf₀ ▸ near_place (by push_cast; rw [abs_le]; omega)
      (by push_cast; rw [abs_le]; omega))
  rcases h with rfl | h
  · rfl
  rw [abs_le] at hk
  have e : place f (x, y) = place f (k, -1) :=
    ht.symm.trans (congrArg Prod.fst (h.trans (opp_along_eq_lift f k)))
  have := place_inj e (by simp only; rw [abs_lt]; omega) (by simp only; rw [abs_lt]; omega)
  have : y = -1 := congrArg Prod.snd this
  omega

/-- A marked bank patch is disjoint from every possible tip arc, for all switch choices. -/
theorem bank_tip_disjoint (hD : D.Regular r) {f : Flag M} (hf : D.Mark f) :
    Disjoint (bankBox r f) (D.strandSupport (D.AtTip r)) := by
  rw [disjoint_left]
  intro t ht hs
  obtain ⟨σ, S, hS, ⟨hsmall, a, ha, b, hb, hwa, hwb, hne⟩, g, hg, rfl⟩ :=
    (mem_filter.mp hs).2
  have same : ∀ u ∈ S, D.wall u → u.2 = f.2 := by
    intro u hu hw
    obtain ⟨x, y, hx, hy, hy₃, he⟩ := small_trapped_in_bank hD hf hS hsmall hg ht hu
    exact bank_wall_dir hD hf hw hx hy hy₃ he
  exact hne ((same a ha hwa).trans (same b hb hwb).symm)

end StatMech.Tiles.Diagram
