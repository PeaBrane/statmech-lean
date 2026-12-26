module

public import StatMech.FK.Tiles.LoopNetwork

/-!
# Switching two distinct capped loops

The exterior pairs all flags common to the two east loops before and after a switch.
Away from the changed tile the tile pairings also agree. Hence the intersection cannot
contain just one flag of that tile.
-/

@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tiles.Diagram

private theorem paired_sum_zero {α : Type*} {s : Finset α} (g : α → α)
    (hg : Function.Involutive g) (hne : ∀ a, g a ≠ a) (hm : ∀ a ∈ s, g a ∈ s) :
    ∑ _a ∈ s, (1 : ZMod 2) = 0 :=
  sum_involution (fun a _ ↦ g a) (fun _ _ ↦ by decide) (fun a _ _ ↦ hne a) hm
    (fun a _ ↦ hg a)

variable {M : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M}

/-- Switching a tile whose two arcs belong to distinct capped loops joins those loops at
the tile. No planarity assumption is required of the exterior pairing. -/
theorem port_eq_of_flip (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    {σ τ : Tile M → Bool} {t : Tile M} (ha : ∀ u, u ≠ t → σ u = τ u)
    (ht : σ t ≠ τ t) (hne : D.port cap σ (t, 0) ≠ D.port cap σ (t, 2)) :
    D.port cap τ (t, 0) = D.port cap τ (t, 2) := by
  by_contra hne'
  let S := D.loopOf cap σ (t, 0) ∩ D.loopOf cap τ (t, 0)
  have mem (f : Flag M) : f ∈ S ↔ D.port cap σ (t, 0) = D.port cap σ f ∧
      D.port cap τ (t, 0) = D.port cap τ f := by
    rw [port_eq_iff hw hc, port_eq_iff hw hc]
    exact mem_inter
  have east : (t, 0) ∈ S := (mem _).mpr ⟨rfl, rfl⟩
  -- Every other flag of t shares the west loop in at least one smoothing.
  have away (f : Flag M) (hf : f ∈ S.erase (t, 0)) : f.1 ≠ t := by
    obtain ⟨h, hf⟩ := mem_erase.mp hf
    obtain ⟨hs, hu⟩ := (mem _).mp hf
    obtain ⟨u, i⟩ := f
    change u ≠ t
    intro e
    subst u
    have sides : ∀ a b : Bool, a ≠ b → ∀ j : Fin 4,
        j = 0 ∨ j = 2 ∨ j = partner a 2 ∨ j = partner b 2 := by decide
    rcases sides _ _ ht i with rfl | rfl | rfl | rfl
    · exact h rfl
    · exact hne hs
    · exact hne (hs.trans (port_pass hw hc σ (t, 2)).symm)
    · exact hne' (hu.trans (port_pass hw hc τ (t, 2)).symm)
  let g (f : Flag M) := if D.wall f then cap f else opp f
  have exterior (f : Flag M) :
      g (g f) = f ∧ g f ≠ f ∧ ∀ ρ, D.CapLink cap ρ f (g f) := by
    cases h : D.wall f with
    | false =>
      have ne : ∀ i : Fin 4, i + 2 ≠ i := by decide
      have e : g f = opp f := by simp [g, h]
      rw [e]
      exact ⟨by simp [g, hw, h, opp_opp], fun he ↦ ne f.2 (congrArg Prod.snd he),
        fun _ ↦ .inl (.inr ⟨h, rfl⟩)⟩
    | true =>
      obtain ⟨hwall, hinv, hfix⟩ := hc.wall f h
      have e : g f = cap f := by simp [g, h]
      rw [e]
      exact ⟨by simp [g, hwall, hinv], hfix, fun _ ↦ .inr ⟨h, rfl⟩⟩
  have all : ∑ _f ∈ S, (1 : ZMod 2) = 0 := by
    refine paired_sum_zero g (fun f ↦ (exterior f).1) (fun f ↦ (exterior f).2.1) ?_
    intro f hf
    obtain ⟨hs, hu⟩ := (mem _).mp hf
    exact (mem _).mpr ⟨hs.trans (port_eq hw hc ((exterior f).2.2 σ)),
      hu.trans (port_eq hw hc ((exterior f).2.2 τ))⟩
  have rest : ∑ _f ∈ S.erase (t, 0), (1 : ZMod 2) = 0 := by
    have ne : ∀ a i, partner a i ≠ i := by decide
    refine paired_sum_zero (pass σ) (pass_pass σ)
      (fun f h ↦ ne _ _ (congrArg Prod.snd h)) ?_
    intro f hf
    have ht' := away f hf
    have hp : pass σ f = pass τ f := by simp only [pass, ha _ ht']
    obtain ⟨hs, hu⟩ := (mem _).mp (mem_of_mem_erase hf)
    refine mem_erase.mpr ⟨fun h ↦ ht' (congrArg Prod.fst h), (mem _).mpr ⟨?_, ?_⟩⟩
    · exact hs.trans (port_pass hw hc σ f)
    · rw [hp]
      exact hu.trans (port_pass hw hc τ f)
  rw [← sum_erase_add _ _ east, rest, zero_add] at all
  exact one_ne_zero all

end StatMech.Tiles.Diagram
