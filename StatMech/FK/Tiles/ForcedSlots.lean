module

public import StatMech.FK.Tiles.Checker

/-!
# Checkerboard loops closed by prescribed caps

A high wall flag followed by a low one closes a four-flag loop in the smoothing of its
colour. It is the only high wall flag on this loop.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {r : ℕ} {cap : Flag M → Flag M}

omit [NeZero M] in
private theorem stem_free (hD : D.Regular r) {f : Flag M} (hw : D.wall (along f 1)) :
    D.wall (stem f) = false := by
  rw [← Bool.not_eq_true]
  intro hs
  obtain ⟨_, -, h⟩ := hD.straight (along f 1) (stem f) hw hs
    ⟨0, 0, by simp, by simp, by simp [stem, move]⟩
  have e : ∀ d : Fin 4, d + 3 ≠ d ∧ d + 3 ≠ d + 2 := by decide
  rcases h with h | h
  · exact (e f.2).1 (congrArg Prod.snd h)
  · exact (e f.2).2 (congrArg Prod.snd h)

private theorem forced_loop (hD : D.Regular r) (hc : D.Caps cap) {f g : Flag M}
    (hf : f ∈ D.forced) (hg : g ∈ (D.slot hD.even cap f).2) :
    g = f ∨ g = opp (stem f) ∨ g = stem f ∨ g = along f 1 := by
  obtain ⟨hw, hh, hn, hl⟩ := (mem_filter.mp hf).2
  let σ := checker hD.even (colour hD.even f)
  have step : opp (pass σ f) = stem f := by
    have turn : ∀ d : Fin 4, d + 1 + 2 = d + 3 := by decide
    simp [σ, pass_checker, opp, stem, along, turn]
  have col : colour hD.even (stem f) = colour hD.even f := by
    rw [← step, colour_opp, colour_pass, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide,
      add_zero]
  have p₁ : pass σ f = opp (stem f) := by rw [← step, opp_opp]
  have p₂ : pass σ (opp (stem f)) = f := by rw [← p₁, pass_pass]
  have p₃ : pass σ (stem f) = along f 1 := by
    have h := pass_checker hD.even (stem f)
    rw [col] at h
    have turn : ∀ d : Fin 4, d + 3 + 1 = d := by decide
    exact h.trans (Prod.ext rfl (turn _))
  have p₄ : pass σ (along f 1) = stem f := by rw [← p₃, pass_pass]
  have hs := stem_free hD hn
  have c₁ := hc.next f hw hh hn hl
  have c₂ : cap (along f 1) = f := by rw [← c₁, (hc.wall f hw).2.1]
  change g ∈ D.loopOf cap σ f at hg
  rw [mem_loopOf] at hg
  induction hg with
  | refl => exact .inl rfl
  | @tail x y _ hxy ih =>
    change (y = pass σ x ∨ D.wall x = false ∧ y = opp x) ∨ D.wall x ∧ y = cap x at hxy
    rcases ih with rfl | rfl | rfl | rfl <;>
      simp [hw, hn, hs, hD.wall_opp, opp_opp, p₁, p₂, p₃, p₄, c₁, c₂] at hxy <;>
      rcases hxy with rfl | rfl <;> simp

/-- Distinct prescribed pairs determine distinct loops with their smoothing recorded. -/
theorem forced_slots (hD : D.Regular r) (hc : D.Caps cap) :
    Set.InjOn (D.slot hD.even cap) (D.forced : Set (Flag M)) := by
  intro f hf g hg e
  have hm : g ∈ (D.slot hD.even cap f).2 := by rw [e]; exact mem_loopOf_self
  obtain ⟨hw, hh, -⟩ := (mem_filter.mp hg).2
  obtain ⟨-, -, hn, hl⟩ := (mem_filter.mp hf).2
  rcases forced_loop hD hc hf hm with rfl | rfl | rfl | rfl
  · rfl
  · simp [hD.wall_opp, stem_free hD hn] at hw
  · simp [stem_free hD hn] at hw
  · simp [hl] at hh

end StatMech.Tiles.Diagram
