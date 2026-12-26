module

public import StatMech.FK.Tiles.BankChart

/-!
# Wiring the marked half-annulus

The comparison network identifies the floor and both rims. Every tile incident
to an interior corner lies in the induced network, so frozen edges outside
the half-annulus collapse under the same projection.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover

variable {M r : ℕ} {b : ZMod 2}

private theorem above_floor {p : ↥(band r b)} (hi : p ∉ boundary r b) : 0 < p.val.2 :=
  lt_of_le_of_ne (mem_band.mp p.property).1.2.1 (fun h ↦ hi (.inl h.symm))

private theorem neighbor_mem {p : ↥(band r b)} (hi : p ∉ boundary r b) {q : ℤ × ℤ}
    (hx : |p.val.1 - q.1| = 1) (hy : |p.val.2 - q.2| = 1) : q ∈ band r b := by
  obtain ⟨⟨hp, _, ho⟩, hl⟩ := mem_band.mp p.property
  have h : Step (fun _ ↦ True) p.val q := ⟨hx, hy, trivial⟩
  have h₁ : radius p.val ≠ r + 1 := fun e ↦ hi (.inr (.inl e))
  have h₂ : radius p.val ≠ 2 * r - 1 := fun e ↦ hi (.inr (.inr e))
  have hpos := above_floor hi
  refine mem_band.mpr ⟨⟨h.primal hp, ?_, ?_⟩, ?_⟩ <;>
    simp only [radius, abs_eq_max_neg] at hx hy ho hl h₁ h₂ ⊢ <;> omega

private theorem incident_bond {p : ↥(band r b)} (hi : p ∉ boundary r b) {t : ℤ × ℤ}
    (ht : west b t = p.val ∨ east b t = p.val) :
    west b t ∈ band r b ∧ east b t ∈ band r b := by
  have hd : |(west b t).1 - (east b t).1| = 1 ∧ |(west b t).2 - (east b t).2| = 1 := by
    by_cases h : Primal b t <;>
      simp only [west, east, h, ite_true, ite_false, abs_eq_max_neg] <;> omega
  rcases ht with h | h
  · rw [h] at hd ⊢
    exact ⟨p.property, neighbor_mem hi hd.1 hd.2⟩
  rw [h] at hd ⊢
  exact ⟨neighbor_mem hi (by rw [abs_sub_comm]; exact hd.1)
    (by rw [abs_sub_comm]; exact hd.2), p.property⟩

/-- For any frozen open set disjoint from the marked half-annulus, projecting to
the wired network preserves every bond up to orientation and collapses the frozen set. -/
theorem Model.residual [NeZero M] {V : Type} {G : Network V (Tile M)} {f : Flag M} {b : ZMod 2}
    {u : ℤ × ℤ → V} {z : V} (w : Model G f b r u z) (hr : 8 ≤ r) (hM : 16 * r ≤ M)
    (B : Finset (Tile M))
    (hd : Disjoint B (univ.image (fun e : Bond r b ↦ place f e.val))) :
    ∃ π, Occupation.ResidualMap G ((net r b).wireSet (boundary r b)) univ B
      (fun e : Bond r b ↦ place f e.val) π := by
  let chart (p : ↥(band r b)) := u p.val
  let wire (p : ↥(band r b)) : Option {p // p ∉ boundary r b} :=
    if hi : p ∈ boundary r b then none else some ⟨p, hi⟩
  -- Distinct corners can share a chart image only on the wired boundary.
  have same (p q : ↥(band r b)) (he : chart p = chart q) (hi : p ∉ boundary r b) : p = q :=
    Subtype.ext (w.unique _ (mem_band.mp p.property).1 (above_floor hi)
      _ (mem_band.mp q.property).1 he)
  have hw : Function.FactorsThrough wire chart := by
    intro p q he
    by_cases hp : p ∈ boundary r b
    · by_cases hq : q ∈ boundary r b
      · simp only [wire, dite_eq_left hp, dite_eq_left hq]
      exact congrArg wire (same q p he.symm hq).symm
    exact congrArg wire (same p q he hp)
  let π := Function.extend chart wire (fun _ ↦ none)
  have onChart (p : ↥(band r b)) : π (chart p) = wire p := hw.extend_apply _ p
  refine ⟨π, ?_, ?_, ?_⟩
  · intro e _ e' _ he
    have h := bond_strip e
    have h' := bond_strip e'
    have hsize : 4 * r < M := by omega
    unfold Strip at h h'
    exact Subtype.ext (place_inj he (by rw [abs_lt]; omega) (by rw [abs_lt]; omega))
  · intro t ht
    have outside (x : V) (hx : G.src t = x ∨ G.dst t = x) : π x = none := by
      by_cases h : x ∈ Set.range chart
      · obtain ⟨p, rfl⟩ := h
        have hp : p ∈ boundary r b := by
          by_contra hi
          obtain ⟨s, _, hs, he⟩ :=
            w.inside _ (mem_band.mp p.property).1 (.inl (above_floor hi)) t hx
          exact disjoint_left.mp hd ht
            (mem_image.mpr ⟨⟨s, incident_bond hi he⟩, mem_univ _, hs.symm⟩)
        simp only [onChart, wire, dite_eq_left hp]
      exact Function.extend_apply' wire (fun _ ↦ none) x h
    exact (outside _ (.inl rfl)).trans (outside _ (.inr rfl)).symm
  · intro e _
    have hs := onChart ((net r b).src e)
    have ht := onChart ((net r b).dst e)
    rcases w.ends e.val (bond_strip e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨(congrArg π h₁).trans hs, (congrArg π h₂).trans ht⟩
    exact .inr ⟨(congrArg π h₁).trans ht, (congrArg π h₂).trans hs⟩

end StatMech.Tiles.BankChart
