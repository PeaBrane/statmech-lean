module

public import StatMech.FK.Tiles.ForcedCount
public import StatMech.FK.Tiles.ForcedSlots
public import StatMech.FK.Tiles.SlitConnected
public import StatMech.FK.Tiles.VacantSlots
public import StatMech.FK.Tiles.WallCorners
public import StatMech.FK.Tiles.CapExistence

/-!
# A uniform FK comparison for straight slits

In the two checkerboard smoothings, each vacant corner and each prescribed cap pair
accounts for a distinct loop. Their total bounds the full-occupancy deficit in terms of
marks and tips, independently of the lengths of the slits and the size of the torus.
There is no restriction on how the remaining ports are paired.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {r : ℕ} {cap : Flag M → Flag M}

/-- Count the vacant corners and the prescribed pairs in both smoothings together. -/
theorem checker_loops (hD : D.Regular r) (hc : D.Caps cap) :
    D.vacant.card + D.forced.card ≤
      D.loops cap (checker hD.even 0) + D.loops cap (checker hD.even 1) := by
  let all (b : ZMod 2) :=
    (univ.image (D.loopOf cap (checker hD.even b))).image (Prod.mk b)
  let s := D.slot hD.even cap
  let v := fun x ↦ s (sideAt x 0)
  have cover (f : Flag M) : s f ∈ all 0 ∪ all 1 := by
    have hm : s f ∈ all (colour hD.even f) :=
      mem_image.mpr ⟨_, mem_image.mpr ⟨f, mem_univ _, rfl⟩, rfl⟩
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (colour hD.even f) with h | h
    · rw [h] at hm
      exact mem_union_left _ hm
    · rw [h] at hm
      exact mem_union_right _ hm
  obtain ⟨hv, hwall⟩ := vacant_slots hD hc
  have hd : Disjoint (D.vacant.image v) (D.forced.image s) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨f, hf, he⟩ := mem_image.mp hb
    have hm : f ∈ (v x).2 := by rw [← he]; exact mem_loopOf_self
    have hz := hwall x hx f hm
    exact Bool.noConfusion (((mem_filter.mp hf).2.1).symm.trans hz)
  have sub : D.vacant.image v ∪ D.forced.image s ⊆ all 0 ∪ all 1 := by
    intro a ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨x, _, rfl⟩ := mem_image.mp h
      exact cover _
    · obtain ⟨f, _, rfl⟩ := mem_image.mp h
      exact cover _
  have h := (card_le_card sub).trans (card_union_le (all 0) (all 1))
  rw [card_union_of_disjoint hd, card_image_of_injOn hv, card_image_of_injOn (forced_slots hD hc)]
    at h
  exact h.trans (Nat.add_le_add card_image_le card_image_le)

/-- Every wall side eventually reaches a gap along its own bank. -/
def FiniteSlits (D : Diagram M) : Prop :=
  ∀ f, D.wall f → ∃ k : ℕ, D.wall (along f k) = false

/-- Any bound on the number of tips plus half the number of marks gives a comparison
exponent, with an extra two for the torus. -/
theorem slit_reference (hD : D.Regular r) (hc : D.Caps cap) (ht : D.FiniteSlits)
    {h : ℕ} (hb : 2 + D.tipEnds.card + #{f | D.Mark f} / 2 ≤ h) :
    D.Reference cap (checker hD.even 0) h := by
  refine ⟨hD.wall_opp, hc, ?_⟩
  rw [deficit, switched_checker, card_univ]
  have he := connected_of_slits hD hc ht (checker hD.even 0)
  have hl := checker_loops hD hc
  have hv := vacant_card hD
  have hf := forced_card hD
  omega

/-- Uniform comparison of the capped and FK laws, including arbitrary nonnegative
observables and arbitrary completions of the prescribed pairs. -/
theorem slit_comparison {lam : ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hD : D.Regular r) (hc : D.Caps cap) (ht : D.FiniteSlits)
    {h : ℕ} (hb : 2 + D.tipEnds.card + #{f | D.Mark f} / 2 ≤ h)
    (X : (Tile M → Bool) → ℝ) (hx : ∀ τ, 0 ≤ X τ) :
    D.capMean lam cap X ≤ (2 * cos lam) ^ h * D.bondMean lam cap (checker hD.even 0) X ∧
    D.bondMean lam cap (checker hD.even 0) X ≤ (2 * cos lam) ^ h * D.capMean lam cap X :=
  (slit_reference hD hc ht hb).comparison h₀ h₁ X hx

end StatMech.Tiles.Diagram
