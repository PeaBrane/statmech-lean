module

public import StatMech.FK.Tiles.BandCharge
public import StatMech.FK.Tiles.ChartLifts
import StatMech.FK.Tiles.NormalPerturbation
import Mathlib.Tactic.FinCases

/-!
# Fixed plane data under diagonal extraction

For a fixed cut and mesh, every relevant port eventually sees the same side of the
diagonal on growing tori. At the cut itself the edge test also looks across the side.
The union of the three parent supports and its reflection contains the child support.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace StatMech.Tiles.PlaneTrace
open Diagram

private def diagPort (c : ℤ) (p : Port) : Port :=
  (Seam.diagTiles [c] p.1, ![1, 0, 3, 2] p.2)

private theorem proj_diagPort (M : ℕ) (c : ℤ) (p : Port) :
    proj M (diagPort c p) = diagFlag c (proj M p) :=
  Prod.ext (Seam.lift_diagTiles M [c] p.1) rfl

private theorem diagPort_twice (c : ℤ) (p : Port) : diagPort c (diagPort c p) = p := by
  obtain ⟨x, a⟩ := p
  fin_cases a <;> simp [diagPort, Seam.diagTiles]

private def height (c : ℤ) (s : Bool) (p : Port) : ℤ :=
  if s then c - (p.1.2 - p.1.1) else p.1.2 - p.1.1 - c

private theorem bandHalf_proj {M : ℕ} [NeZero M] (he : Even M) (c : ℤ) (s : Bool) (p : Port)
    (hm : 2 * (height c s p).natAbs < M) :
    bandHalf c s (proj M p) ↔ 0 < height c s p := by
  let z := height c s p
  change 2 * z.natAbs < M at hm
  have hz : bandHeight (c : ZMod M) s (proj M p).1 = (z : ZMod M) := by
    cases s <;> simp [bandHeight, z, height, proj, tile]
  rw [bandHalf, hz]
  change _ ↔ 0 < z
  by_cases h : 0 ≤ z
  · have hv : ((z : ZMod M).val : ℤ) = z := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt h (by omega)]
    omega
  have em : M / 2 + M / 2 = M := by obtain ⟨m, e⟩ := he; omega
  have hs := Seam.half_iff (a := false) (u := ((z : ZMod M), 0)) (t := z) (c := 0)
    he false rfl (by omega) (by omega)
  simp only [Half, Seam.key, Bool.false_eq_true, ite_false, Int.cast_zero, sub_zero] at hs
  omega

open Classical in
private theorem same_band {M N : ℕ} {k : ZMod M} {l : ZMod N} {s : Bool}
    {P D E : Diagram M} {Q A B : Diagram N} {x : Flag M} {y : Flag N}
    (hp : SameData P Q x y) (hr : SameData P Q (diagFlag k x) (diagFlag l y))
    (hd : SameData D A x y) (hf : SameData E B (diagFlag k x) (diagFlag l y))
    (hh : bandHalf k s x ↔ bandHalf l s y)
    (hi : bandHalf k s (diagFlag k x) ↔ bandHalf l s (diagFlag l y))
    (he : bandEdge k s x ↔ bandEdge l s y) (t : Flag M → ℝ) (u : Flag N → ℝ) :
    SameData (bandChild k s P D E t) (bandChild l s Q A B u) x y := by
  let C := bandChild k s P D E t
  let G := bandChild l s Q A B u
  have hw : C.wall x = G.wall y := by
    simp only [C, G, bandChild, retag, copyWalls, hh, hi, hp.wall, hr.wall]
  have paint (h : C.wall x = true) : C.base x = G.base y ∧ C.high x = G.high y := by
    have h' := hw.symm.trans h
    simp only [C, G, bandChild, retag] at h h' ⊢
    rw [ite_eq_left h, ite_eq_left h']
    simp only [copyWalls] at h ⊢
    by_cases ha : bandHalf k s x
    · simp only [ite_eq_left ha, ite_eq_left (hh.mp ha)] at h ⊢
      exact ⟨hp.base h, hp.high h⟩
    simp only [ite_eq_right ha, ite_eq_right (mt hh.mpr ha)] at h ⊢
    split at h
    · exact ⟨hr.base h, hr.high h⟩
    contradiction
  refine ⟨hw, fun h ↦ (paint h).1, fun h ↦ (paint h).2, ?_, ?_⟩
  · simp only [bandChild, retag, copyWalls, bandString, he, hd.string, hf.string]
  simp only [bandChild, retag, copyWalls, bandSource, he, hd.source, hf.source]

variable {L : ℕ → ℕ} [∀ j, NeZero (L j)] {P D E : ∀ j, Diagram (L j)}
  {S U V : Finset Port}

/-- A diagonal norm child of three fixed diagrams has fixed data. The reference walls and
the two exterior terms may be chosen independently. Off-wall tags can vary with the period. -/
theorem FixedData.diagonal (hp : FixedData P S) (h : FixedData D U) (f : FixedData E V)
    (hg : Tendsto L atTop atTop) (he : ∀ j, Even (L j)) (c : ℤ) (s : Bool)
    (t : ∀ j, Flag (L j) → ℝ) :
    ∃ F, FixedData (fun j ↦ bandChild (c : ZMod (L j)) s (P j) (D j) (E j) (t j)) F := by
  let W := S ∪ U ∪ V
  let F := W ∪ W.image (diagPort c)
  have closed (p) (h : p ∈ F) : diagPort c p ∈ F := by
    rcases mem_union.mp h with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    rw [diagPort_twice]
    exact mem_union_left _ hq
  have hW : W ⊆ F := subset_union_left
  have hu : S ∪ U ⊆ F := subset_trans subset_union_left hW
  have hp' := hp.mono hg (subset_trans subset_union_left hu)
  have hd' := h.mono hg (subset_trans subset_union_right hu)
  have hf' := f.mono hg (subset_trans subset_union_right hW)
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [hp'.support, hd'.support, hf'.support] with j hj dj fj x hx
    have hy : diagFlag c x ∉ flags (L j) F := by
      intro hm
      obtain ⟨p, hq, e⟩ := mem_image.mp hm
      exact hx (mem_image.mpr ⟨_, closed p hq, by
        rw [proj_diagPort, e, diagFlag_involutive _ _]⟩)
    simp [bandChild, retag, copyWalls, bandSource, bandString, (hj x hx).1, (hj _ hy).1,
      (dj x hx).2.1, (dj x hx).2.2, (fj _ hy).2.1, (fj _ hy).2.2]
  have stable : ∀ᶠ j in atTop, ∀ p ∈ F,
      (bandHalf c s (proj (L j) p) ↔ 0 < height c s p) ∧
      (bandEdge c s (proj (L j) p) ↔ 0 < height c s p ∨ 0 < height c s (across p)) := by
    refine F.eventually_all.mpr fun p _ ↦ ?_
    filter_upwards [hg.eventually (eventually_gt_atTop (2 * (height c s p).natAbs)),
      hg.eventually (eventually_gt_atTop (2 * (height c s (across p)).natAbs))] with j ha hb
    have side := bandHalf_proj (he j) c s p ha
    rw [bandEdge, ← proj_across]
    exact ⟨side, or_congr side (bandHalf_proj (he j) c s _ hb)⟩
  filter_upwards [hp'.agree, hd'.agree, hf'.agree, stable] with i pi di fi si
  filter_upwards [pi, di, fi, stable] with j pj dj fj sj p hm
  have hr := pj _ (closed p hm)
  have hf := fj _ (closed p hm)
  have hi := (si _ (closed p hm)).1.trans (sj _ (closed p hm)).1.symm
  simp only [proj_diagPort] at hr hf hi
  exact same_band (pj p hm) hr (dj p hm) hf ((si p hm).1.trans (sj p hm).1.symm)
    hi ((si p hm).2.trans (sj p hm).2.symm) _ _

end StatMech.Tiles.PlaneTrace
