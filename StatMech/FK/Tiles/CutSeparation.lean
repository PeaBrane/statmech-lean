module

public import StatMech.FK.Tiles.SharedTargets
public import StatMech.FK.Tiles.SplitHistories
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Diagonal separation of the lifted copies on a terminal path

The active cuts on the path occur in the order of their global indices. A reflection
word on those cuts extends to a shared history with the same position, and its bits
can be recovered even if the side tests later discard the copy. Thus the diagonal
reserve for the shared cuts applies to all surviving lattice boxes before selection.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
open Diagram Diagram.BoxFrame Diagram.Seam

variable {d m n N M : ℕ}

private theorem position_fold (v r : Fin d → Bool) (c : Fin d → ℝ) (x : ℝ × ℝ) :
    AxisHistory.position v r c x = (List.finRange d).foldl
      (fun y i ↦ AxisHistory.step (v i) (r i) (c i) y) x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [AxisHistory.position, ih, List.finRange_succ_last, List.foldl_append, List.foldl_map]
    rfl

/-- Removing the inactive indices has no effect on the position. -/
theorem AxisHistory.position_active (v r active : Fin d → Bool) (c : Fin d → ℝ)
    (idx : Fin m → Fin d) (order : (List.finRange d).filter active = List.ofFn idx)
    (x : ℝ × ℝ) :
    position v (fun i ↦ active i && r i) c x = position (v ∘ idx) (r ∘ idx) (c ∘ idx) x := by
  have step_eq : (fun y i ↦ step (v i) (active i && r i) (c i) y) =
      fun y i ↦ if active i then step (v i) (r i) (c i) y else y := by
    funext y i
    cases active i <;> rfl
  rw [position_fold, step_eq, ← List.foldl_filter, order, List.ofFn_eq_map, List.foldl_map,
    position_fold]
  rfl

namespace TorusStencil.Pattern

variable {lam c₀ δ : ℝ} {T : Pattern lam c₀} {p : ProbePair} {c : T.CutVector}

/-- Filtering the global numbering by activity recovers the chronological path. -/
theorem active_indices (T : Pattern lam c₀) (l : T.plan.CutLeaf) :
    (List.finRange T.plan.cutKeys.card).filter (fun i ↦ (T.plan.sideOfCut l i).isSome) =
      (T.plan.cutPath l.val.1 l.val.2).map Prod.snd := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    ((List.pairwise_lt_finRange _).filter _)
    (List.pairwise_map.mpr (SlabPlan.cutPath_pairwise l.property))
  intro i
  rw [List.mem_filter, and_iff_right (List.mem_finRange i), Option.isSome_iff_exists]
  change (∃ b, T.plan.branchCuts.side l i = some b) ↔ _
  simp only [SlabPlan.branchCuts_side, List.mem_map]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨(b, i), hb, rfl⟩
  rintro ⟨⟨b, j⟩, hb, rfl⟩
  exact ⟨b, hb⟩

/-- A preliminary row and an end fold are both horizontal. Thus once the row
length and scaled coordinates agree, the axes in the split path agree as well. -/
theorem split_cutPath (l : T.plan.CutLeaf) (a : Fin m → ℤ) (b : Fin n → ℤ)
    (rows : m = l.val.1.length + T.plan.d)
    (scaled : (T.plan.cutPath l.val.1 l.val.2).map (fun e ↦ c e.2) =
      List.ofFn (fun t ↦ (N : ℝ)⁻¹ * Fin.append a b t)) :
    (T.plan.cutPath l.val.1 l.val.2).map (fun e ↦ (T.plan.branchCuts.vertical e.2, c e.2)) =
      List.ofFn (fun t ↦ (SplitHistories.axes m n t, (N : ℝ)⁻¹ * Fin.append a b t)) := by
  have axes (i : Fin (m + n)) : SplitHistories.axes m n i = decide (m ≤ i.val) := by
    cases i using Fin.addCases <;> simp [SplitHistories.axes]
  have flags : (T.plan.cutPath l.val.1 l.val.2).map (fun e ↦ T.plan.branchCuts.vertical e.2) =
      List.ofFn (SplitHistories.axes m n) := by
    apply List.ext_getElem
    · simpa only [List.length_map, List.length_ofFn] using congrArg List.length scaled
    intro i hi _
    rw [List.getElem_map, List.getElem_ofFn, axes]
    simp only [SlabPlan.cutPath]
    have len : (T.plan.rowIds l.val.1).length = l.val.1.length := by simp [SlabPlan.rowIds]
    by_cases h : i < l.val.1.length
    · rw [List.getElem_append_left (h.trans_eq len.symm)]
      simp only [SlabPlan.rowIds, List.getElem_map]
      have req := ((SlabPlan.rowIds_spec l.property).2 _
        (List.getElem_mem (h.trans_eq (Fold.RowPlan.steps_length _).symm))).1
      rw [SlabPlan.branchCuts_vertical req]
      simp [show ¬m ≤ i by omega]
    have h' : i - (T.plan.rowIds l.val.1).length < T.plan.terminalLength l.val.2 := by
      rw [List.length_map, SlabPlan.cutPath_length] at hi
      omega
    rw [List.getElem_append_right (len.le.trans (le_of_not_gt h)), List.getElem_map,
      List.getElem_range, SlabPlan.branchCuts_vertical (show T.plan.RequestsCut l.val.1
        (i - (T.plan.rowIds l.val.1).length + 1) from ⟨_, l.property, h'⟩)]
    exact decide_eq_decide.mpr (by omega)
  have eq := congrArg₂ List.zip flags scaled
  rw [List.zip_map', List.ofFn_eq_map, List.ofFn_eq_map, List.zip_map'] at eq
  exact eq.trans List.ofFn_eq_map.symm

/-- The separation of the shared coordinates holds for all local words. The path
records the axis and cut position, independently of the retained sides. -/
theorem Separated.local_words (sep : T.Separated p c δ) (l : T.plan.CutLeaf)
    (v : Fin d → Bool) (a : Fin d → ℝ)
    (path : (T.plan.cutPath l.val.1 l.val.2).map (fun e ↦ (T.plan.branchCuts.vertical e.2, c e.2)) =
      List.ofFn (fun i ↦ (v i, a i)))
    (i j : Bool) (r s : Fin d → Bool) (hne : (i, r) ≠ (j, s)) :
    δ < |AxisHistory.time v r a (p i) - AxisHistory.time v s a (p j)| := by
  let active := fun k ↦ (T.plan.sideOfCut l k).isSome
  let L := (List.finRange T.plan.cutKeys.card).filter active
  have hL : L = (T.plan.cutPath l.val.1 l.val.2).map Prod.snd := T.active_indices l
  have len : L.length = d := by
    rw [hL, List.length_map]
    simpa only [List.length_map, List.length_ofFn] using congrArg List.length path
  let idx : Fin d → Fin T.plan.cutKeys.card := fun t ↦ L.get (Fin.cast len.symm t)
  have order : L = List.ofFn idx := (List.ofFn_get L).symm.trans (List.ofFn_congr len _)
  have mono : StrictMono idx := List.pairwise_ofFn.mp (order ▸
    (show L.Pairwise (· < ·) from (List.pairwise_lt_finRange _).filter _))
  have live (t) : active (idx t) := by
    have mem : idx t ∈ L := order.symm ▸ List.mem_ofFn.mpr ⟨t, rfl⟩
    exact (List.mem_filter.mp mem).2
  have read : (fun t ↦ (T.plan.branchCuts.vertical (idx t), c (idx t))) =
      fun t ↦ (v t, a t) := by
    apply List.ofFn_injective
    rw [List.ofFn_comp' idx (fun k ↦ (T.plan.branchCuts.vertical k, c k)), ← order, hL,
      List.map_map]
    exact path
  have hv : T.plan.branchCuts.vertical ∘ idx = v :=
    funext fun t ↦ congrArg Prod.fst (congrFun read t)
  have hc : c ∘ idx = a := funext fun t ↦ congrArg Prod.snd (congrFun read t)
  let extend := fun w : Fin d → Bool ↦ Function.extend idx w (fun _ ↦ false)
  have restrict (w) : extend w ∘ idx = w := Function.extend_comp mono.injective _ _
  let copy := fun (b : Bool) (w : Fin d → Bool) ↦
    (show T.plan.CutCopy l from (b, fun k ↦ extend w k.val))
  have bits (b w) : T.plan.branchCuts.history l (copy b w) = fun k ↦ active k && extend w k := by
    funext k
    by_cases hk : (T.plan.sideOfCut l k).isSome <;>
      simp [BranchCuts.history, SlabPlan.branchCuts, copy, active, hk]
  have recover (b w) : T.plan.branchCuts.history l (copy b w) ∘ idx = w := by
    funext t
    simp only [bits, Function.comp_apply, live, Bool.true_and]
    exact congrFun (restrict w) t
  have ne : copy i r ≠ copy j s := by
    intro h
    apply hne
    have origin := congrArg Prod.fst h
    refine Prod.ext origin ?_
    exact (recover i r).symm.trans ((congrArg
      (fun z ↦ T.plan.branchCuts.history l z ∘ idx) h).trans (recover j s))
  have time (b w) : AxisHistory.time T.plan.branchCuts.vertical
      (T.plan.branchCuts.history l (copy b w)) c (p (copy b w).1) =
      AxisHistory.time v w a (p b) := by
    rw [bits, AxisHistory.time, AxisHistory.position_active _ _ _ _ idx order, hv, hc, restrict]
    rfl
  simpa only [time] using sep l _ _ ne

variable {ι : Type} {tag : ι → Bool} {x : ι → ℤ × ℤ}

private theorem intercept_axisTiles (v r : Fin d → Bool) (k : Fin d → ℤ) (u : ℤ × ℤ) :
    intercept N (axisTiles v r k u) =
      AxisHistory.time v r (fun t ↦ (N : ℝ)⁻¹ * k t) (scaledCenter (N : ℝ)⁻¹ u) := by
  rw [AxisHistory.time, ← scaledCenter_axisTiles]
  simp only [intercept, scaledCenter, Diagram.Seam.center, div_eq_mul_inv]
  ring

/-- Strict separation on the integer lattice, including words which fail a side test.
No choice of order or of a subset of the markers is needed. -/
theorem Separated.intercept_words (sep : T.Separated p c δ) (l : T.plan.CutLeaf)
    (htags : Function.Injective tag) (hp : ∀ i, p (tag i) = scaledCenter (N : ℝ)⁻¹ (x i))
    (v : Fin d → Bool) (k : Fin d → ℤ)
    (path : (T.plan.cutPath l.val.1 l.val.2).map (fun e ↦ (T.plan.branchCuts.vertical e.2, c e.2)) =
      List.ofFn (fun t ↦ (v t, (N : ℝ)⁻¹ * k t)))
    (i j : ι) (r s : Fin d → Bool) (hne : (i, r) ≠ (j, s)) :
    δ < |intercept N (axisTiles v r k (x i)) - intercept N (axisTiles v s k (x j))| := by
  rw [intercept_axisTiles, intercept_axisTiles, ← hp, ← hp]
  apply sep.local_words l v _ path
  intro eq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
  exact hne (Prod.ext (htags h₁) h₂)

variable {frame : BoxFrame M} {ds : List (BoxFrame.Seam M × Bool)}

/-- On an even torus, integer reflections give lifts of every actual surviving box.
The same strict diagonal reserve holds for every distinct pair of these lifts,
irrespective of which sides were retained. -/
theorem Separated.intercept_copies (sep : T.Separated p c δ) (l : T.plan.CutLeaf)
    (he : Even M) {tag : frame.ι → Bool} {x : frame.ι → ℤ × ℤ}
    (htags : Function.Injective tag) (hp : ∀ i, p (tag i) = scaledCenter (N : ℝ)⁻¹ (x i))
    (hx : ∀ i, frame.boxes.center i = Diagram.Seam.lift M (x i))
    (v lo ri : Fin d → Bool) (k : Fin d → ℤ)
    (path : (T.plan.cutPath l.val.1 l.val.2).map (fun e ↦ (T.plan.branchCuts.vertical e.2, c e.2)) =
      List.ofFn (fun t ↦ (v t, (N : ℝ)⁻¹ * k t)))
    (cuts : ds = List.ofFn (latticeCuts M v lo ri k)) :
    ∃ lift : frame.Copies ds → ℤ × ℤ, (∀ i, destination i = Diagram.Seam.lift M (lift i)) ∧
      ∀ i j, i ≠ j → δ < |intercept N (lift i) - intercept N (lift j)| := by
  have len : d = ds.length := by simp [cuts]
  subst d
  have read : ds.get = latticeCuts M v lo ri k :=
    List.ofFn_injective ((List.ofFn_get ds).trans cuts)
  refine ⟨fun i ↦ axisTiles v i.val.2 k (x i.val.1), ?_, ?_⟩
  · intro i
    rw [destination, hx, lift_axisTiles he v i.val.2 lo k]
    simp only [read, latticeCuts]
  intro i j hij
  exact sep.intercept_words l htags hp v k path _ _ _ _ fun h ↦ hij (Subtype.ext h)

/-- The same bound for a lift already fixed by a row and column construction. This
uses the chronological bits of each survivor, so the conclusion applies to that
specific lift even without uniqueness of representatives modulo the torus. -/
theorem Separated.intercept_split (sep : T.Separated p c δ) (l : T.plan.CutLeaf)
    {tag : frame.ι → Bool} {x : frame.ι → ℤ × ℤ}
    (htags : Function.Injective tag) (hp : ∀ i, p (tag i) = scaledCenter (N : ℝ)⁻¹ (x i))
    (a : Fin m → ℤ) (b : Fin n → ℤ)
    (path : (T.plan.cutPath l.val.1 l.val.2).map (fun e ↦ (T.plan.branchCuts.vertical e.2, c e.2)) =
      List.ofFn (fun t ↦ (SplitHistories.axes m n t, (N : ℝ)⁻¹ * Fin.append a b t)))
    (lift : frame.Copies ds → ℤ × ℤ)
    (bits : ∀ z, ∃ r s, List.ofFn z.val.2 = List.ofFn r ++ List.ofFn s ∧
      lift z = axisTiles (SplitHistories.axes m n) (Fin.append r s) (Fin.append a b) (x z.val.1)) :
    ∀ i j, i ≠ j → δ < |intercept N (lift i) - intercept N (lift j)| := by
  intro i j hij
  obtain ⟨r, s, hi, ei⟩ := bits i
  obtain ⟨t, u, hj, ej⟩ := bits j
  rw [ei, ej]
  apply sep.intercept_words l htags hp _ _ path
  intro eq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
  rw [← List.ofFn_fin_append, h₂] at hi
  rw [← List.ofFn_fin_append] at hj
  exact hij (Subtype.ext (Prod.ext h₁ (List.ofFn_injective (hi.trans hj.symm))))

end TorusStencil.Pattern
end StatMech.Tiles
