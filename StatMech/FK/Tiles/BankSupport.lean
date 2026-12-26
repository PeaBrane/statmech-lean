module

public import StatMech.FK.Tiles.CollarBox

/-!
# Locality of a marked bank

A small arc straddling a mark stays on the same side of the wall. Its two endpoints
bound the horizontal extent in the mark's frame and leave a margin inside the half-box.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {r : ℕ} {D : Diagram M}

/-- The possible switches for the bank at a mark lie within radius `r` on its own side. -/
theorem bank_support_window (hD : D.Regular r) {f : Flag M} (hf : D.Mark f)
    {t : Tile M} (ht : t ∈ D.siteSupport r (.inl f)) :
    ∃ x y : ℤ, |x| < r ∧ 0 ≤ y ∧ y < r ∧ t = place f (x, y) := by
  change t ∈ D.strandSupport (fun S ↦ D.Over r S f) at ht
  obtain ⟨σ, S, hS, ho, g, hg, rfl⟩ := (mem_filter.mp ht).2
  obtain ⟨hs, a, b, ha, hb, hl, hr, hw, -⟩ := ho
  have eS := (strand_eq_iff hD.wall_opp hS).2 hl
  obtain ⟨n, hn⟩ := exists_runs (σ := σ) hD.wall_opp (.inl hw)
  obtain ⟨A, d, c, L, hA, -⟩ := exists_lifted σ (along_eq_lift f (-a)).symm
  have mem : ∀ j < n, run σ (along f (-a)) j ∈ S := by
    intro j hj
    rw [← eS]
    exact hn.mem_iff.2 ⟨j, hj, .inl rfl⟩
  have window : ∀ j < n, |(A j).1| < r ∧ |(A j).2| < r := by
    intro j hj
    have left := L.window hD.size hs mem hn.pos hj
    rw [hA, abs_lt, abs_lt] at left
    -- The left endpoint bounds x from above and the right one bounds it from below.
    obtain ⟨u, v, hu, hv, e⟩ := hs _ hr _ (mem j hj)
    rw [L.fst_eq, along_eq_lift] at e
    have hM := hD.size
    have right := place_near (f := f) (A := (b + 1, 0)) (A' := A j) e hu hv
      (by rw [← le_sub_iff_add_le, abs_le]; omega)
      (by rw [← le_sub_iff_add_le, abs_le]; omega)
    simp only [abs_lt] at right ⊢
    omega
  have above : ∀ j < n, 0 ≤ (A j).2 := by
    intro j hj
    induction j with
    | zero => simp [hA]
    | succ j ih =>
      have hj' : j < n := by omega
      have hy := ih hj'
      rw [(L.walk j).1, Prod.snd_add]
      by_contra! h
      have step : ∀ q : Fin 4, -1 ≤ (dir q).2 ∧ ((dir q).2 < 0 → q = 3) := by decide
      obtain ⟨hstep, hdown⟩ := step (ex (c j) (d j))
      have he := hdown (by omega)
      have hz : A j = ((A j).1, 0) := Prod.ext rfl (by simp only; omega)
      have hx := abs_lt.mp (window j hj').1
      have wall := hD.mark_tip f hf (A j).1 (by omega) (by omega)
      have free := hn.inner j hj
      rw [L.pass_eq, he, hz, ← along_eq_lift, wall] at free
      contradiction
  rw [← eS] at hg
  obtain ⟨j, hj, hgj⟩ := hn.mem_iff.1 hg
  obtain ⟨hx, hy⟩ := window j hj
  refine ⟨_, _, hx, above j hj, (abs_lt.mp hy).2, ?_⟩
  rcases hgj with rfl | rfl <;> exact L.fst_eq j

/-- The marked-bank part of `CollarRegions.contains`, with a radius of margin. -/
theorem bank_contains (hD : D.Regular r) {f : Flag M} (hf : D.Mark f) :
    D.siteSupport r (.inl f) ⊆ bankBox r f := by
  intro t ht
  obtain ⟨x, y, hx, hy, h, he⟩ := bank_support_window hD hf ht
  exact mem_filter.mpr ⟨mem_univ _, x, y, by omega, hy, by omega, he⟩

end StatMech.Tiles.Diagram
