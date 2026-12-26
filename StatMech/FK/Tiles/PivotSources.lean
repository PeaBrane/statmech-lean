module

public import StatMech.FK.Tiles.LatticeRoot
public import StatMech.FK.Tiles.FrameTrace
public import StatMech.FK.Tiles.ProjectedBand
import Mathlib.Tactic.FinCases

/-!
# Physical sources at the selected stencil boxes

A box must contain a source determined by its own local choice. Changing the marked
step can remove the source at the default side with all other choices fixed. This
property survives restriction and both kinds of reflection. At a median the selected
box has an actual source in the removed band for every assignment.
-/

@[expose] public section
noncomputable section
open Classical
namespace StatMech.Tiles
open Diagram

namespace Diagram

variable {M r : ℕ} {ι : Type} {p : Boxes M ι}

/-- Each local choice specifies a flag and its source data, uniformly in the other choices.
Some choice leaves the default flag unmarked, even if the other choices change. -/
def SourceBox {α : Type} {m : ℕ} (v : Tile M) (D : α → Diagram M) (pick : α → Fin (m + 1)) :
    Prop :=
  ∃ (f : Fin (m + 1) → Flag M) (w : Fin (m + 1) → Bool × ℝ),
    (∀ j, Near 2 v (f j).1) ∧ (∀ x, (D x).source (f (pick x)) = some (w (pick x))) ∧
    ∃ j, ∀ x, pick x = j → (D x).source (f 0) = none

/-- Every box of the product carries its own movable source. -/
def Boxes.HasSources (p : Boxes M ι) : Prop :=
  ∀ i, SourceBox (p.center i) p.diagram (fun x ↦ x i)

theorem Boxes.HasSources.source (h : p.HasSources) (i : ι) (x : Assignment p.arity) :
    ∃ f : Flag M, Near 2 (p.center i) f.1 ∧ (p.diagram x).source f ≠ none := by
  obtain ⟨f, w, hn, hs, _⟩ := h i
  exact ⟨f (x i), hn _, by rw [hs]; simp⟩

/-- A product with even one such box cannot have an empty diagram as a term. -/
theorem Boxes.HasSources.ne_empty (h : p.HasSources) (i : ι) (x : Assignment p.arity) :
    p.diagram x ≠ empty M := by
  obtain ⟨f, _, hs⟩ := h.source i x
  intro e
  rw [e] at hs
  exact hs rfl

/-- The default mark can be removed by varying just this coordinate. -/
theorem Boxes.HasSources.changes (h : p.HasSources) (i : ι) (x : Assignment p.arity) :
    ∃ (j : Fin (p.arity i + 1)) (f : Flag M), Near 2 (p.center i) f.1 ∧
      (p.diagram (Function.update x i 0)).source f ≠ none ∧
      (p.diagram (Function.update x i j)).source f = none := by
  obtain ⟨f, w, hn, hs, j, hj⟩ := h i
  refine ⟨j, f 0, hn _, ?_, hj _ (Function.update_self ..)⟩
  have he := hs (Function.update x i 0)
  simp only [Function.update_self] at he
  simp [he]

private theorem SourceBox.transfer {α β : Type} {m : ℕ} {v u : Tile M}
    {D : α → Diagram M} {E : β → Diagram M} {a : α → Fin (m + 1)} {b : β → Fin (m + 1)}
    (h : SourceBox v D a) (back : β → α) (F : Flag M → Flag M) (W : Bool × ℝ → Bool × ℝ)
    (pick : ∀ x, a (back x) = b x)
    (near : ∀ f : Flag M, Near 2 v f.1 → Near 2 u (F f).1)
    (src : ∀ x (f : Flag M), Near 2 v f.1 → (E x).source (F f) =
      ((D (back x)).source f).map W) : SourceBox u E b := by
  obtain ⟨f, w, hn, hs, j, hj⟩ := h
  refine ⟨F ∘ f, W ∘ w, fun k ↦ near _ (hn k), ?_, j, ?_⟩
  · intro x
    simp only [Function.comp_apply, src x _ (hn _), ← pick x, hs, Option.map_some]
  intro x hx
  rw [Function.comp_apply, src x _ (hn 0), hj _ ((pick x).trans hx), Option.map_none]

theorem Boxes.HasSources.restrict (h : p.HasSources) (S : ι → Prop) :
    (p.restrict S).HasSources := by
  intro i
  refine (h i.val).transfer (p.extend S) id id ?_ (fun _ hn ↦ hn) ?_
  · intro x
    simp [extend, i.property]
    rfl
  intro x f _
  rw [Option.map_id]
  rfl

private theorem widen {R S : ℕ} {v w : Tile M} (le : R ≤ S) (h : Near R v w) : Near S v w := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  exact ⟨a, b, by omega, by omega, he⟩

private theorem near_opposite (f : Flag M) : Near 1 f.1 (opp f).1 := by
  have hd : ∀ d : Fin 4, |(dir d).1| ≤ 1 ∧ |(dir d).2| ≤ 1 := by decide
  exact ⟨_, _, (hd f.2).1, (hd f.2).2, rfl⟩

variable {v : Tile M} {l m : List ℤ} {c b : ℤ} {D : Diagram M} {f g : Flag M}

/-- The second marking does not overwrite the first. Both values occur on their specified
final sides with the angle and outgoing-arrow convention of the unreflected term. -/
theorem Apart.term_sources (ha : Apart r v l c m b) (D : Diagram M) (lam : ℝ) :
    (D.term lam v l c m b).source (lastSide v l c) = some (false, lam * c / 2) ∧
    (D.term lam v l c m b).source (lastSide v m b) = some (false, lam * b / 2) := by
  have h : ¬(lastSide v l c = lastSide v m b ∨ lastSide v l c = opp (lastSide v m b)) := by
    intro e
    apply ha.1
    rcases e with e | e <;> rw [e]
    · exact ⟨0, 0, by simp; omega, by simp; omega, by simp [move]⟩
    exact widen (by omega) (near_symm (near_opposite _))
  unfold lastSide at h
  simp [term, mark, lastSide, h]

private theorem lastSide_mem (v : Tile M) (l : List ℤ) (c : ℤ) :
    lastSide v l c ∈ sides v (l ++ [c]) := by
  induction l generalizing v with
  | nil => exact List.mem_cons_self
  | cons d l ih => exact List.mem_cons_of_mem _ (ih (pathEnd v [d]))

-- Moving a mark forward leaves its former side in the pure string, on neither source.
private theorem no_source (hs : ∀ x, D.source x = none) (hl : D.Leaves r v l c f)
    (hm : D.Leaves r v m b g) (ha : Apart r v l c m b) (lam : ℝ) {x : Flag M}
    (hx : x ∈ sides v l ∨ x ∈ sides v m) : (D.term lam v l c m b).source x = none := by
  have left : ¬(x = lastSide v l c ∨ x = opp (lastSide v l c)) := by
    rintro (rfl | rfl)
    · exact hx.elim hl.simple.1 ha.2.1.1
    exact hx.elim hl.simple.2 ha.2.1.2
  have right : ¬(x = lastSide v m b ∨ x = opp (lastSide v m b)) := by
    rintro (rfl | rfl)
    · exact hx.elim ha.2.2.1 hm.simple.1
    exact hx.elim ha.2.2.2 hm.simple.2
  unfold lastSide at left right
  simp only [term, mark, ite_eq_right right, ite_eq_right left, hs]

private theorem near_last (v : Tile M) (l : List ℤ) (c : ℤ) (i : Fin 2) :
    Near 2 (pathEnd v l) (lastSide v (l ++ List.replicate i c) c).1 := by
  refine near_add (r := 1) (s := 1) ?_ (near_sideAt le_rfl _ _)
  rw [pathEnd_append]
  fin_cases i
  · exact ⟨0, 0, by decide, by decide, by simp [pathEnd, move]⟩
  have hd : ∀ d : Fin 4, |(dir d).1| ≤ 1 ∧ |(dir d).2| ≤ 1 := by decide
  exact ⟨_, _, (hd (c : ZMod 4)).1, (hd (c : ZMod 4)).2, rfl⟩

open StencilBoxes in
/-- On the two explicit factors the sources are exactly the last steps of the chosen
paths. Switching from the first step to the second removes the default source. -/
theorem StencilBoxes.hasSources {a : Fin 2 → ℤ} (lam : ℝ) (hs : ∀ x, D.source x = none)
    (hl : ∀ e i : Fin 2, D.Leaves r v (l ++ List.replicate i (a e)) (a e) f)
    (hm : ∀ j : Fin 2, D.Leaves r v (m ++ List.replicate j b) b g)
    (ha : ∀ e i j : Fin 2, Apart r v (l ++ List.replicate i (a e)) (a e)
      (m ++ List.replicate j b) b) : (boxes D lam v l m a b).HasSources := by
  rintro (_ | _)
  · refine ⟨fun j : Fin 2 ↦ lastSide v (m ++ List.replicate j b) b,
      fun _ ↦ (false, lam * b / 2), near_last v m b, ?_, 1, ?_⟩
    · intro x
      exact ((ha (unpack (x true)).1 (unpack (x true)).2 (x false)).term_sources D lam).2
    intro x hx
    let z := unpack (x true)
    change (D.term lam v _ _ (m ++ List.replicate (x false) b) b).source
      (lastSide v (m ++ []) b) = none
    dsimp only at hx
    erw [hx, List.append_nil]
    exact no_source hs (hl z.1 z.2) (hm 1) (ha _ _ _) lam (.inr (lastSide_mem v m b))
  refine ⟨fun j : Fin 4 ↦ lastSide v (l ++ List.replicate (unpack j).2 (a (unpack j).1))
      (a (unpack j).1), fun j ↦ (false, lam * a (unpack j).1 / 2),
    fun j ↦ near_last v l _ (unpack j).2, ?_, 1, ?_⟩
  · intro x
    exact ((ha (unpack (x true)).1 (unpack (x true)).2 (x false)).term_sources D lam).1
  intro x hx
  change (D.term lam v (l ++ List.replicate (unpack (x true)).2 (a (unpack (x true)).1))
    (a (unpack (x true)).1) _ _).source (lastSide v (l ++ []) (a 0)) = none
  dsimp only at hx
  erw [hx, List.append_nil]
  exact no_source hs (hl 0 1) (hm (x false)) (ha _ _ _) lam (.inl (lastSide_mem v l (a 0)))

end Diagram

/-- Labeling the baseline leaves the physical sources of the initial stencil intact. -/
theorem TorusStencil.initial_sources (t : TorusStencil) (lam : ℝ) (G : ℝ → ℝ)
    (T R : Flag t.M → ℝ) {r : ℕ} {f g : Flag t.M} (hs : ∀ x, t.D.source x = none)
    (hl : ∀ e i : Fin 2, t.D.Leaves r t.v (t.l ++ List.replicate i (t.a e)) (t.a e) f)
    (hm : ∀ j : Fin 2, t.D.Leaves r t.v (t.m ++ List.replicate j t.b) t.b g)
    (ha : ∀ e i j : Fin 2, Apart r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
      (t.m ++ List.replicate j t.b) t.b) :
    (t.initial lam G T R).boxes.HasSources :=
  StencilBoxes.hasSources (D := t.D) lam hs hl hm ha

namespace Diagram.Boxes.HasSources

variable {M r : ℕ} [NeZero M] {ι : Type} {p : Boxes M ι} {a : Bool} {k : ZMod M}

private theorem double (h : p.HasSources) (he : Even M) (keep : Bool)
    (half : ∀ i (f : Flag M), Near 2 (p.center i) f.1 → (Half a k f.1 ↔ keep)) :
    (p.double keep a k).HasSources := by
  rintro (i | i)
  · refine (h i).transfer (fun x j ↦ x (.inl j)) id id (fun _ ↦ rfl) (fun _ hn ↦ hn) ?_
    intro x f hn
    have hf := half i f hn
    cases keep <;> simp [Boxes.double, Diagram.join, hf]
  refine (h i).transfer (fun x j ↦ x (.inr j)) (mirror a k) (fun w ↦ (!w.1, -w.2))
    (fun _ ↦ rfl) ?_ ?_
  · intro f hn
    rw [mirror_eq]
    exact near_mirrorTile a k hn
  intro x f hn
  have hf : Half a k (mirror a k f).1 ↔ ¬keep := by
    rw [mirror_eq]
    exact (half_mirrorTile he a k _).trans (not_congr (half i f hn))
  cases keep <;> simp [Boxes.double, Diagram.join, reflect, hf, mirror_mirror]

variable {B : BoxFrame M} {s : BoxFrame.Seam M}

/-- A margin for the centers suffices for the whole radius-two box. Each half uses
its own assignment, including when the original copy is on the right. -/
theorem child (h : B.boxes.HasSources) (he : Even M) (hm : B.boxes.Margin r s.1 s.2)
    (side : Bool) : (B.child s side).boxes.HasSources := by
  have half (i) (f : Flag M) (hn : Near 2 (B.boxes.center i) f.1) :
      Half s.1 s.2 f.1 ↔ B.boxes.inside s.1 s.2 i :=
    half_iff_of_near (hm i) (widen (by omega) hn)
  cases side
  · exact (h.restrict (B.boxes.inside s.1 s.2)).double he true fun i f hn ↦
      iff_of_true ((half _ f hn).mpr i.property) rfl
  exact (h.restrict fun i ↦ ¬B.boxes.inside s.1 s.2 i).double he false fun i f hn ↦
    iff_of_false (fun hf ↦ i.property ((half _ f hn).mp hf)) (by decide)

theorem node (h : B.boxes.HasSources) (he : Even M) {cut : List Bool → BoxFrame.Seam M}
    {hist : List Bool} (hc : BoxFrame.Trace.ClearPast B r cut hist) :
    (B.node cut hist).boxes.HasSources := by
  induction hist with
  | nil => exact h
  | cons side hist ih => exact (ih hc.1).child he hc.2.1 side

theorem follow (h : B.boxes.HasSources) (he : Even M) {empty : Comb M → Prop}
    {cs : List (BoxFrame.Seam M × Bool)} (hc : BoxFrame.Free r empty B cs) :
    (B.follow cs).boxes.HasSources := by
  induction cs generalizing B with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨s, side⟩ := c
    exact ih (h.child he hc.1.1 side) hc.2.2

end Diagram.Boxes.HasSources

namespace Diagram
open Inventory.Projected

variable {M r n : ℕ} [NeZero M] {B : BoxFrame M} {s : Bool}
  {U : Inventory.Projected} {t lo hi k : ℤ} {tags : List (FeatureLog M)}

/-- Physical source transport through the two independently assigned copies of an exterior.
The box test is on the retained side, while readiness supplies the torus size and parity. -/
theorem Boxes.HasSources.bandSide {a : ZMod M} (h : B.boxes.HasSources)
    (ready : B.BandReady a s tags r)
    (keep : ∀ i, bandHalf a s (B.boxes.center i, 0) → ∀ f : Flag M,
      Near 2 (B.boxes.center i) f.1 → bandEdge a s f) :
    (B.bandSide a s tags).boxes.HasSources := by
  have he : (B.exterior a s).HasSources := h.restrict _
  rintro (i | i)
  · refine (he i).transfer (fun x j ↦ x (.inl j)) id id (fun _ ↦ rfl) (fun _ hn ↦ hn) ?_
    intro x f hn
    have hf := keep i.val i.property f hn
    change bandSource a s _ _ f = _
    rw [bandSource, ite_eq_left hf, Option.map_id]
    rfl
  refine (he i).transfer (fun x j ↦ x (.inr j)) (diagFlag a) (fun w ↦ (!w.1, -w.2))
    (fun _ ↦ rfl) (fun _ hn ↦ near_diagCorner a hn) ?_
  intro x f hn
  have reg := ready.regular 0 0
  have hM : 4 ≤ M := by have := reg.size; have := reg.pos; omega
  have hf : ¬bandEdge a s (diagFlag a f) :=
    fun e ↦ (bandEdge_diagFlag hM reg.even a s f).mp e (keep i.val i.property f hn)
  change bandSource a s _ _ (diagFlag a f) = _
  rw [bandSource, ite_eq_right hf, diagFlag_involutive]

-- Apply the exterior collar with both endpoints set to the same cut, so either
-- orientation of either diagonal works, including for the pivot's own center.
private theorem center_exterior {v : Tile M} (band : U.LatticeBand n r t lo hi)
    (hk : k = lo ∨ k = hi) (hv : LatticeBand.CenterLift U n r lo hi v) :
    LatticeBand.Exterior 2 k k v := by
  obtain ⟨z, hz, hc, hs⟩ := hv
  have hp := band.pivot
  unfold LatticeBand.InChart at hc
  refine LatticeBand.exterior_of_lift hz le_rfl ?_ (by omega) (by omega)
  rcases hs with hs | ⟨b, hb⟩
  · have := band.solid z hs
    omega
  by_cases he : z = t
  · omega
  have := band.other z b hb he
  omega

/-- The existing diagonal hypotheses suffice for both actual norm children, with
arbitrary baseline tags and no extra box clearance assumption. -/
theorem BoxFrame.DiagonalModel.bandSide_sources (z : B.DiagonalModel U n r lo hi tags)
    (band : U.LatticeBand n r t lo hi) (hk : k = lo ∨ k = hi)
    (s : Bool) (ys : List (FeatureLog M)) (h : B.boxes.HasSources) :
    (B.bandSide k s ys).boxes.HasSources := by
  apply h.bandSide (z.ready band hk s ys)
  intro i hi f hf
  have hc : Near 2 (B.boxes.center i) (B.boxes.center i) :=
    ⟨0, 0, by decide, by decide, by simp [move]⟩
  left
  rcases center_exterior band hk (z.centers i) with h | h <;> cases s
  · exact ((h (_, 0) hc).2 hi).elim
  · exact (h f hf).1.mem_half
  · exact (h f hf).1.mem_half
  exact ((h (_, 0) hc).2 hi).elim

end Diagram

/-- The upper median singles out one actual box with the prescribed row and tag.
For each choice its source is independent of all other choices and lies on an edge
removed from both exterior products. -/
theorem AngularFamily.MedianBand.pivot_sources {ν : Type*} {F : AngularFamily ν} {p : ν}
    {d n r M : ℕ} [NeZero M] {U : Inventory.Projected} {c : Bool} {t lo hi : ℤ}
    {B : BoxFrame M} (h : F.MedianBand n r p d U t lo hi c) (hn : 0 < n)
    (z : B.CenterRows U n) (chart : ∀ i, Inventory.Projected.LatticeBand.InChart M r lo hi
      (z.row i)) (src : B.boxes.HasSources) (reg : ∀ q ∈ B.terms, q.2.Regular r) :
    ∃! i, z.row i = t ∧ z.tag i = c ∧
      ∀ j : Fin (B.boxes.arity i + 1), ∃ (f : Flag M) (w : Bool × ℝ),
        Near 2 (B.boxes.center i) f.1 ∧ ¬bandEdge lo true f ∧ ¬bandEdge hi false f ∧
        ∀ x : Assignment B.boxes.arity, x i = j →
          (B.boxes.diagram x).source f = some w ∧
          (B.boxes.diagram x).string f = 0 ∧ (B.boxes.diagram x).wall f = false := by
  obtain ⟨xs, ys, he, _⟩ := h.pivot
  obtain ⟨i, eqi, unique⟩ := z.covers.unique ((t : ℝ) / n, c) (by simp [he])
  have eq : (z.row i : ℝ) / n = (t : ℝ) / n := congrArg Prod.fst eqi
  have hr : z.row i = t := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    exact_mod_cast (div_left_inj₀ hn').mp eq
  refine ⟨i, ⟨hr, congrArg Prod.snd eqi, ?_⟩, ?_⟩
  · intro j
    obtain ⟨f, w, near, actual, _⟩ := src i
    have lift := z.lift i
    have room := chart i
    rw [hr] at lift room
    have off := h.band.pivot_collar lift room (f j) (widen (by omega) (near j))
    have other := h.band.pivot_collar lift room (opp (f j))
      (widen (by omega) (near_add (near j) (near_opposite _)))
    refine ⟨f j, w j, near j, fun e ↦ e.elim off.1.2 other.1.2,
      fun e ↦ e.elim off.2.2 other.2.2, ?_⟩
    rintro x rfl
    have mem : (B.boxes.productWeight x, B.boxes.diagram x) ∈ B.terms :=
      B.perm.mem_iff.mpr (List.mem_map.mpr ⟨x, by simp, rfl⟩)
    exact ⟨actual x, (reg _ mem).string_source _ (by dsimp; rw [actual]; simp)⟩
  rintro j ⟨rj, tj, _⟩
  apply unique
  simp [rj, tj]

end StatMech.Tiles
