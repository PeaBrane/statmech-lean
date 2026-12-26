module

public import StatMech.FK.Tiles.ArcTurning

/-!
# Completing the local caps of a tile diagram

The forced high-to-low pairs extend to a matching whenever both sides of each wall are present.
Any two such matchings can differ only at the marks and tips. This does not impose a planar
wiring on the remaining ports or estimate the resulting loop law.
-/
@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles

namespace Diagram

variable {M : ℕ} {D : Diagram M}

/-- Starting with opposite sides, insert one prescribed pair at a time by conjugation. -/
private theorem pair_walls (hw : ∀ f, D.wall (opp f) = D.wall f) (s : Finset (Flag M))
    (hs : ∀ f ∈ s, D.wall f ∧ D.high f ∧ D.wall (along f 1) ∧ D.high (along f 1) = false) :
    ∃ cap : Flag M → Flag M, Function.Involutive cap ∧ (∀ f, cap f ≠ f) ∧
      (∀ f, D.wall (cap f) = D.wall f) ∧ ∀ f ∈ s, cap f = along f 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨opp, opp_opp, fun f e ↦ ?_, hw, by simp⟩
    have h : ∀ d : Fin 4, d + 2 ≠ d := by decide
    exact h f.2 (congrArg Prod.snd e)
  | @insert f s hf ih =>
    obtain ⟨wf, hi, wt, lo⟩ := hs f (mem_insert_self ..)
    obtain ⟨c, hc, hne, wc, old⟩ := ih fun g hg ↦ hs g (mem_insert_of_mem hg)
    -- Exchange the current partner of f with its prescribed partner.
    let τ := Equiv.swap (c f) (along f 1)
    have inv : Function.Involutive τ := Equiv.swap_apply_self _ _
    have wτ (g : Flag M) : D.wall (τ g) = D.wall g := by
      simp only [τ, Equiv.swap_apply_def]
      split_ifs with e e
      · rw [e, wc, wf, wt]
      · rw [e, wc, wf, wt]
      · rfl
    refine ⟨fun g ↦ τ (c (τ g)), fun g ↦ ?_, fun g e ↦ ?_, fun g ↦ ?_, fun g hg ↦ ?_⟩
    · simp only [inv _, hc _]
    · exact hne (τ g) (inv.eq_iff.mp e)
    · rw [wτ, wc, wτ]
    change τ (c (τ g)) = along g 1
    rcases mem_insert.1 hg with rfl | hg
    · have e : g ≠ along g 1 := fun h ↦ by rw [← h, hi] at lo; contradiction
      rw [show τ g = g from Equiv.swap_apply_of_ne_of_ne (hne g).symm e]
      exact Equiv.swap_apply_left ..
    -- Both ends of every previously prescribed pair are fixed by the swap.
    obtain ⟨-, high, -, low⟩ := hs g (mem_insert_of_mem hg)
    have hgf : g ≠ f := ne_of_mem_of_not_mem hg hf
    have e₁ : g ≠ c f := fun e ↦ by rw [← old g hg, e, hc, hi] at low; contradiction
    have e₂ : g ≠ along f 1 := fun e ↦ by rw [e, lo] at high; contradiction
    have e₃ : along g 1 ≠ along f 1 := fun e ↦ hgf (by
      simpa only [along_add, add_neg_cancel, along_zero] using
        congrArg (fun x ↦ along x (-1)) e)
    rw [show τ g = g from Equiv.swap_apply_of_ne_of_ne e₁ e₂, old g hg]
    exact Equiv.swap_apply_of_ne_of_ne (by rw [← old g hg]; exact hc.injective.ne hgf) e₃

variable [NeZero M]

/-- The wall symmetry alone suffices for completing all prescribed caps. -/
theorem exists_caps_of_wall_opp (hw : ∀ f, D.wall (opp f) = D.wall f) : ∃ cap, D.Caps cap := by
  obtain ⟨cap, hc, hne, wc, next⟩ := pair_walls hw
    (univ.filter fun f ↦ D.wall f ∧ D.high f ∧ D.wall (along f 1) ∧ D.high (along f 1) = false)
    fun _ h ↦ (mem_filter.1 h).2
  exact ⟨cap, fun f h ↦ ⟨(wc f).trans h, hc f, hne f⟩, fun f w h w' h' ↦
    next f (mem_filter.2 ⟨mem_univ _, w, h, w', h'⟩)⟩

/-- Every regular diagram admits caps, chosen independently of the switches. -/
theorem exists_caps {r : ℕ} (hD : D.Regular r) : ∃ cap, D.Caps cap :=
  exists_caps_of_wall_opp hD.wall_opp

variable {cap cap' : Flag M → Flag M}

/-- At most one port per mark and the wall sides at tips can depend on the completion. -/
theorem Caps.card_disagree_le (h : D.Caps cap) (h' : D.Caps cap') :
    #{f | D.wall f ∧ cap f ≠ cap' f} ≤ #{f | D.Mark f} +
      #{f | D.wall f ∧ (D.wall (along f 1) = false ∨ D.wall (along f (-1)) = false)} := by
  let port (f : Flag M) := if D.high f then f else along f 1
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_image_le (f := port) (s := univ.filter D.Mark)) _))
  intro f hf
  obtain ⟨wf, ne⟩ := (mem_filter.1 hf).2
  by_cases ht : D.wall (along f 1) = false ∨ D.wall (along f (-1)) = false
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, wf, ht⟩)
  refine mem_union_left _ ?_
  cases hi : D.high f with
  | true =>
    have w : D.wall (along f 1) := Bool.eq_true_of_not_eq_false fun e ↦ ht (.inl e)
    have m : D.Mark f := ⟨wf, w, hi.symm ▸ Bool.eq_true_of_not_eq_false fun e ↦
      ne ((h.next _ wf hi w e).trans (h'.next _ wf hi w e).symm)⟩
    exact mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, m⟩, by simp [port, hi]⟩
  | false =>
    let g := along f (-1)
    have w : D.wall g := Bool.eq_true_of_not_eq_false fun e ↦ ht (.inr e)
    have e : along g 1 = f := by simp [g, along_add, along_zero]
    have low : D.high g = false := by
      by_contra! hn
      have key {c} (hc : D.Caps c) : c f = g := by
        have eq := hc.next g w (Bool.eq_true_of_not_eq_false hn) (e.symm ▸ wf) (e.symm ▸ hi)
        rw [← eq.trans e]
        exact (hc.wall g w).2.1
      exact ne ((key h).trans (key h').symm)
    have m : D.Mark g := ⟨w, by rw [e]; exact wf, by rw [e, hi, low]⟩
    exact mem_image.2 ⟨g, mem_filter.2 ⟨mem_univ _, m⟩, by simp [port, low, e]⟩

end Diagram
end StatMech.Tiles
