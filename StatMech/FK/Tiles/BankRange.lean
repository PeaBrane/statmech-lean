module

public import StatMech.FK.Tiles.BankChart

/-!
# The free bonds of a marked bank

Both corners of each support tile lie inside the inner rim. The bonds of the
induced half-annulus avoid the support and the exterior of the half-box.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover

/-- Adding occupied bonds preserves every crossing by actual edges. -/
theorem crosses_mono (r : ℕ) (b : ZMod 2) : Monotone (crosses r b) :=
  fun _ _ h ⟨x, y, hx, hy, hxy⟩ ↦ ⟨x, y, hx, hy, (net r b).linked_mono _ h hxy⟩

variable {M r : ℕ} [NeZero M] {D : Diagram M} {f : Flag M}

/-- Either diagonal of a marked support tile starts and ends at radius at most `r`. -/
theorem start_strip (hD : D.Regular r) (hf : D.Mark f) (b : ZMod 2) {e : Tile M}
    (he : e ∈ D.siteSupport r (.inl f)) :
    ∃ t, Strip r t ∧ e = place f t ∧ radius (west b t) ≤ r ∧ radius (east b t) ≤ r := by
  obtain ⟨x, y, hx, hy, hyr, eq⟩ := bank_support_window hD hf he
  rw [abs_lt] at hx
  refine ⟨(x, y), ?_, eq, ?_⟩
  · simp only [Strip]
    omega
  · by_cases hp : Primal b (x, y) <;>
      simp [west, east, hp, radius, max_le_iff, abs_le] <;> omega

/-- Fixing the support and exterior leaves every bond of the half-annulus free.
The scale bound matches the crossing application. Separation itself only needs regularity. -/
theorem bank_disjoint (hr : 8 ≤ r) (hD : D.Regular r) (hf : D.Mark f) (b : ZMod 2) :
    Disjoint (D.siteSupport r (.inl f) ∪ (siteBox r (.inl f))ᶜ)
      (univ.image (fun e : Bond r b ↦ place f e.val)) := by
  refine disjoint_left.mpr fun e he him ↦ ?_
  obtain ⟨a, -, rfl⟩ := mem_image.mp him
  have ha := bond_strip a
  unfold Strip at ha
  rcases mem_union.mp he with hs | ho
  · obtain ⟨t, ht, eq, hw, -⟩ := start_strip hD hf b hs
    unfold Strip at ht
    have hM : 4 * r < M :=
      (Nat.mul_lt_mul_of_pos_right (by decide : 4 < 16) (lt_of_lt_of_le (by decide) hr)).trans_le
        hD.size
    have et := place_inj eq (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
    rw [← et] at hw
    exact (mem_band.mp a.property.1).2.not_ge hw
  · apply mem_compl.mp ho
    change place f a.val ∈ bankBox r f
    exact mem_filter.mpr ⟨mem_univ _, a.val.1, a.val.2, by rw [abs_le]; omega,
      ha.2.2.1, ha.2.2.2, rfl⟩

end StatMech.Tiles.BankChart
