module

public import StatMech.FK.Tiles.BranchPlacement
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# A unique diagonal inventory on a rounded branch

Fix the original labels, the reflection words of the selected grid and the guarded
levels. The central chart fixes the lifts of *all* survivors, including those that
contribute only to the protected set. A safe permutation is then unique. This lets
one test the physical interpretation on a single projected state per branch.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
open Diagram Diagram.BoxFrame Diagram.Inventory Diagram.Seam

namespace Diagram.BoxFrame.Readout

variable {M n d : ℕ} {frame : BoxFrame M} {ds : List (BoxFrame.Seam M × Bool)}
  {tag : frame.ι → Bool} {α : Type} {grid : Finset (α × Bool)} {words : ↥grid → List Bool}
  {e e' : ↥grid ↪ frame.Copies ds} {L L' : frame.Copies ds → ℤ × ℤ}
  {guards : Set ℝ} {gap gap' : ℝ} {U V : Projected}
  {realizes : ℕ → Comb M → Projected → Prop}

/-- The four identification tests in the exterior condition. The coordinate
bounds also apply to copies outside the image of the selected grid. -/
structure Aligned (tag : frame.ι → Bool) (words : ↥grid → List Bool)
    (e : ↥grid ↪ frame.Copies ds) (L : frame.Copies ds → ℤ × ℤ) : Prop where
  center : ∀ i, destination i = Diagram.Seam.lift M (L i)
  central : ∀ i v, 8 * |normal v (L i)| < (M : ℤ)
  kind : ∀ z, tag (e z).val.1 = z.val.2
  bits : ∀ z, List.ofFn (e z).val.2 = words z

private theorem central_eq {x y : ℤ} (h : (x : ZMod M) = (y : ZMod M))
    (hx : 8 * |x| < (M : ℤ)) (hy : 8 * |y| < (M : ℤ)) : x = y := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y M).mp h
  have lt : |y - x| < (M : ℤ) := (abs_sub _ _).trans_lt (by omega)
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd lt)).symm

/-- The labels and bits fix the embedding, while the torus centers and the
chart fix every lifted coordinate independently of the selection. -/
theorem Aligned.unique (h : Aligned tag words e L) (h' : Aligned tag words e' L')
    (inj : Function.Injective tag) : e = e' ∧ L = L' := by
  constructor
  · apply Function.Embedding.ext
    intro z
    exact Subtype.ext (Prod.ext (inj ((h.kind z).trans (h'.kind z).symm))
      (List.ofFn_injective ((h.bits z).trans (h'.bits z).symm)))
  funext i
  have eq := (h.center i).symm.trans (h'.center i)
  exact Prod.ext
    (central_eq (congrArg Prod.fst eq) (h.central i false) (h'.central i false))
    (central_eq (congrArg Prod.snd eq) (h.central i true) (h'.central i true))

/-- Safe permutations of the same selection agree even if certified at
different positive gaps. This identifies the indices before reading their labels. -/
theorem order_eq {ι : Type*} {A : Projected.Markers ι} {s t : List ι}
    (hs : s.Perm A.selected.toList) (ht : t.Perm A.selected.toList)
    (safe : (A.readout s A.time A.protectedLevels).Safe gap)
    (safe' : (A.readout t A.time A.protectedLevels).Safe gap') : s = t := by
  have increasing {w : List ι} {g : ℝ} (h : (A.readout w A.time A.protectedLevels).Safe g) :
      w.Pairwise (fun i j ↦ A.time i < A.time j) := by
    have p := h.gap
    rw [Projected.Markers.readout, List.pairwise_map] at p
    exact p.imp fun hij ↦ (lt_add_of_pos_right _ h.pos).trans_le hij
  exact (hs.trans ht.symm).eq_of_pairwise (fun _ _ _ _ a b ↦ (lt_asymm a b).elim)
    (increasing safe) (increasing safe')

/-- A possible initial state of median extraction from one rounded path.
The protected levels include the intercepts of all unselected survivors. -/
def Seed (tag : frame.ι → Bool) (ds : List (BoxFrame.Seam M × Bool))
    (words : ↥grid → List Bool) (guards : Set ℝ) (n : ℕ) (gap : ℝ) (U : Projected) : Prop :=
  ∃ (e : ↥grid ↪ frame.Copies ds) (L : frame.Copies ds → ℤ × ℤ),
    Aligned tag words e L ∧ ∃ order,
      let A := markers tag e L n guards
      List.Perm order A.selected.toList ∧ U = A.readout order A.time A.protectedLevels ∧ U.Safe gap

/-- Both the full ordered list with multiplicities and the protected set agree. -/
theorem Seed.unique (h : Seed tag ds words guards n gap U)
    (h' : Seed tag ds words guards n gap' V) (inj : Function.Injective tag) : U = V := by
  obtain ⟨e, L, m, s, hs, rfl, safe⟩ := h
  obtain ⟨e', L', m', t, ht, rfl, safe'⟩ := h'
  obtain ⟨rfl, rfl⟩ := m.unique m' inj
  rw [order_eq hs ht safe safe']

theorem Seed.onGrid (h : Seed tag ds words guards n gap U) : U.OnGrid n := by
  obtain ⟨e, L, _, s, _, rfl, _⟩ := h
  exact (markers tag e L n guards).readout_onGrid s L

/-- The margins of the rounded placement suffice for existence as well as
uniqueness. An empty grid gives the empty list with its full protected set. -/
theorem Aligned.existsUnique_seed (h : Aligned tag words e L) (inj : Function.Injective tag)
    (hg : 0 < gap)
    (apart : ∀ i j, i ≠ j → 2 * gap < |intercept n (L i) - intercept n (L j)|)
    (vacant : ∀ z, ∀ y ∈ guards, 2 * gap < |intercept n (L (e z)) - y|) :
    ∃! U, Seed tag ds words guards n gap U := by
  classical
  let A := markers tag e L n guards
  obtain ⟨s, hs⟩ := Projected.Markers.exists_stable_of_margins (A := A) hg (by
    intro i hi
    refine ⟨fun j _ ↦ apart i j, ?_⟩
    intro y hy
    rcases hy with hy | hy
    · obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hi
      exact vacant z y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact apart i j (fun eq ↦ (Finset.mem_sdiff.mp hj).2 (eq ▸ hi)))
  have seed : Seed tag ds words guards n gap (A.readout s A.time A.protectedLevels) :=
    ⟨e, L, h, s, hs.perm, rfl, hs.nominal⟩
  exact ⟨_, seed, fun _ k ↦ k.unique seed inj⟩

/-- With a safe seed in hand, the universal physical readout test for the
actual terminal frame is exactly the realization of that one state. -/
theorem Aligned.physical_iff (h : Aligned tag words e L) (inj : Function.Injective tag)
    (seed : Seed tag ds words guards n gap U) :
    Physical tag e L guards (frame.follow ds) n d gap realizes ↔
      realizes d (frame.follow ds).terms U := by
  obtain ⟨e', L', m, s, hs, rfl, safe⟩ := seed
  obtain ⟨rfl, rfl⟩ := h.unique m inj
  constructor
  · intro physical
    obtain ⟨b, hb⟩ := frame.trace_follow ds
    exact physical b (fun i ↦ (hb i).trans (h.center _)) s hs safe
  intro realized _ _ t ht safe'
  rwa [order_eq ht hs safe' safe]

/-- For a finite menu of rounded paths, each with its own chosen grid, guards and
depth, there are at most as many distinct seeds as paths. No uniform gap is needed. -/
theorem seed_count {ι : Type*} [Fintype ι] {β : ι → Type} {grids : ∀ i, Finset (β i × Bool)}
    (inj : Function.Injective tag) (cuts : ι → List (BoxFrame.Seam M × Bool))
    (bits : ∀ i, ↥(grids i) → List Bool) (levels : ι → Set ℝ) (depth : ι → ℕ) (n : ℕ) :
    (⋃ i, {p : ℕ × Projected | p.1 = depth i ∧
      ∃ g, Seed tag (cuts i) (bits i) (levels i) n g p.2}).encard ≤ Fintype.card ι := by
  refine (Set.encard_iUnion_le_of_fintype _).trans ?_
  have one (i : ι) : {p : ℕ × Projected | p.1 = depth i ∧
      ∃ g, Seed tag (cuts i) (bits i) (levels i) n g p.2}.encard ≤ 1 := by
    apply Set.encard_le_one_iff_subsingleton.mpr
    rintro p ⟨hp, g, h⟩ q ⟨hq, g', h'⟩
    exact Prod.ext (hp.trans hq.symm) (h.unique h' inj)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ one i)

end Diagram.BoxFrame.Readout

namespace TorusStencil.Pattern.GridHistories
open Fold Diagram.BoxFrame.Readout

variable {M n r : ℕ} {lam c₀ base X τ δ γ gap : ℝ} {T : Pattern lam c₀}
  {D : CellChart ℕ} {a p : ProbePair} {solid : ℝ → ℝ → Prop} {q : List Bool} {u : List ℕ}
  {frame : BoxFrame M} {ds : List (BoxFrame.Seam M × Bool)} {tag : frame.ι → Bool}
  {guards : Set ℝ} {U : Projected} {realizes : ℕ → Comb M → Projected → Prop}

/-- A single realization and one set of vacant guards suffice for all the lifts,
embeddings and safe orders quantified over by the exterior test. -/
theorem exterior_of_seed
    (H : T.GridHistories D base a p X (T.plan.menuTolerance T.plan.fixed.s) solid q u δ γ)
    (inj : Function.Injective tag) {e : ↥(T.grid p X u) ↪ frame.Copies ds}
    {L : frame.Copies ds → ℤ × ℤ}
    (h : Aligned tag (fun z ↦ List.ofFn (H.history z).row ++ List.ofFn (H.history z).column) e L)
    (vacant : ∀ z, ∀ y ∈ guards, 2 * gap < |intercept n (L (e z)) - y|)
    (seed : Seed tag ds (fun z ↦ List.ofFn (H.history z).row ++ List.ofFn (H.history z).column)
      guards n gap U)
    (physical : realizes T.plan.fixed.d (frame.follow ds).terms U) :
    Exterior H frame tag ds n r τ gap realizes := by
  intro L' e' center central _ kind bits _ _
  have m : Aligned tag (fun z ↦ List.ofFn (H.history z).row ++ List.ofFn (H.history z).column)
      e' L' := ⟨center, central, kind, bits⟩
  obtain ⟨rfl, rfl⟩ := h.unique m inj
  exact ⟨guards, vacant, (h.physical_iff inj seed).mpr physical⟩

end TorusStencil.Pattern.GridHistories
end StatMech.Tiles
