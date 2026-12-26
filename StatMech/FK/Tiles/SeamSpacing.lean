module

public import StatMech.FK.Tiles.CutSeparation
public import StatMech.FK.Tiles.FrameTrace
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spacing of horizontal seams along a cut path

Compare a marker reflected at a selected sublist of the intervening cuts with the
same marker reflected also at the two endpoints. Their intercept difference measures
twice the distance between the later seam and the image of the earlier one. Neither
word has to survive the side tests.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
open Diagram Diagram.BoxFrame Diagram.Seam

namespace AxisHistory

variable {d : ℕ} {v : Fin d → Bool} {c : Fin d → ℝ}

/-- Apply the selected mirrors in chronological order, with `true` for a vertical cut. -/
def reflectSubword (w : List (Bool × ℝ)) (x : ℝ × ℝ) : ℝ × ℝ :=
  w.foldl (fun y e ↦ step e.1 true e.2 y) x

private theorem select_bits {w : List (Bool × ℝ)}
    (hw : List.Sublist w (List.ofFn fun i ↦ (v i, c i))) :
    ∃ r : Fin d → Bool, ((List.finRange d).filter r).map (fun i ↦ (v i, c i)) = w := by
  rw [List.ofFn_eq_map] at hw
  obtain ⟨s, hs, rfl⟩ := List.sublist_map_iff.mp hw
  refine ⟨fun i ↦ decide (i ∈ s), congrArg (List.map _) ?_⟩
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    ((List.pairwise_lt_finRange _).filter _) ((List.pairwise_lt_finRange _).sublist hs)
  intro i
  simp

private theorem reflectSubword_bits (r : Fin d → Bool) (x : ℝ × ℝ) :
    reflectSubword (((List.finRange d).filter r).map (fun i ↦ (v i, c i))) x =
      position v r c x := by
  unfold reflectSubword
  rw [List.foldl_map, List.foldl_filter]
  have act : (fun (y : ℝ × ℝ) i ↦ if r i then step (v i) true (c i) y else y) =
      fun y i ↦ step (v i) (r i) (c i) y := by
    funext y i
    cases r i <;> rfl
  rw [act]
  clear act
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [position, List.finRange_succ_last, List.foldl_append, List.foldl_map]
    exact congrArg (step _ _ _) (ih (v := Fin.init v) (c := Fin.init c) (Fin.init r))

private theorem reflectSubword_snoc (w : List (Bool × ℝ)) (e : Bool × ℝ) (x : ℝ × ℝ) :
    reflectSubword (w ++ [e]) x = step e.1 true e.2 (reflectSubword w x) := by
  simp [reflectSubword, List.foldl_append]

private theorem endpoint_difference (w : List (Bool × ℝ)) (a b : ℝ) (x : ℝ × ℝ) :
    let y := reflectSubword ((false, a) :: (w ++ [(false, b)])) x
    let z := reflectSubword w x
    (y.2 - y.1) - (z.2 - z.1) = 2 * (b - (reflectSubword w (0, a)).2) := by
  have pair :
      (reflectSubword w (x.1, 2 * a - x.2)).1 = (reflectSubword w x).1 ∧
      (reflectSubword w (x.1, 2 * a - x.2)).2 + (reflectSubword w x).2 =
        2 * (reflectSubword w (0, a)).2 := by
    induction w using List.reverseRecOn with
    | nil => simp [reflectSubword]
    | append_singleton w e ih =>
      rcases e with ⟨(_ | _), t⟩ <;> simp only [reflectSubword_snoc, step, ite_true,
        Bool.false_eq_true, ite_false] <;> constructor <;> linarith
  have first : reflectSubword ((false, a) :: (w ++ [(false, b)])) x =
      reflectSubword (w ++ [(false, b)]) (x.1, 2 * a - x.2) := rfl
  dsimp only
  rw [first]
  simp only [reflectSubword_snoc, step, ite_true, Bool.false_eq_true, ite_false]
  linarith

/-- Separation of all words of one marker bounds the distance from a horizontal
seam to the image of any earlier horizontal seam through any intervening subword. -/
theorem seam_spacing {x : ℝ × ℝ} {δ a b : ℝ} {w : List (Bool × ℝ)}
    (sep : ∀ r s, r ≠ s → δ < |time v r c x - time v s c x|)
    (route : List.Sublist ((false, a) :: (w ++ [(false, b)])) (List.ofFn fun i ↦ (v i, c i))) :
    δ < 2 * |b - (reflectSubword w (0, a)).2| := by
  obtain ⟨r, hr⟩ := select_bits route
  obtain ⟨s, hs⟩ := select_bits (((List.sublist_append_left w [(false, b)]).cons
    (false, a)).trans route)
  have hne : r ≠ s := by
    rintro rfl
    have h := congrArg List.length (hr.symm.trans hs)
    simp at h
    omega
  have h := sep r s hne
  rw [time, time, ← reflectSubword_bits, ← reflectSubword_bits, hr, hs,
    endpoint_difference, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h
  exact h

end AxisHistory

namespace Diagram.BoxFrame.Trace

/-- A lifted line in the history convention, in units of mesh size `μ`. -/
def Line.scaledCut (μ : ℝ) (s : Line) : Bool × ℝ := (!s.axis, μ * s.coord)

/-- The distance of a reflected ordinate to a vertex line is the distance to the
pulled-back line. The integer trace lists the selected mirrors most recent first. -/
theorem scaledCut_distance (μ : ℝ) (w : List Line) (x : ℝ × ℝ) (b : ℤ) :
    |μ * b - (AxisHistory.reflectSubword (w.reverse.map (Line.scaledCut μ)) x).2| =
      |x.2 - μ * ↑(preimage true true w b)| := by
  induction w generalizing b with
  | nil => exact abs_sub_comm _ _
  | cons s w ih =>
    change _ = |x.2 - μ * ↑(preimage true true w (pull true true s b))|
    rw [← ih, List.reverse_cons, List.map_append, List.map_singleton,
      AxisHistory.reflectSubword_snoc]
    rcases s with ⟨(_ | _), lo, k⟩
    · rfl
    simp only [Line.scaledCut, AxisHistory.step, Bool.not_true, ite_true, Bool.false_eq_true,
      ite_false, pull, sub_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [← abs_neg]
    congr 1
    ring

end Diagram.BoxFrame.Trace

namespace TorusStencil.Pattern

variable {lam c₀ δ : ℝ} {T : Pattern lam c₀} {p : ProbePair} {c : T.CutVector}

/-- The shared reserve controls every pair of horizontal seams on a common route. -/
theorem Separated.seam_spacing (sep : T.Separated p c δ) (l : T.plan.CutLeaf)
    {a b : ℝ} {w : List (Bool × ℝ)}
    (route : List.Sublist ((false, a) :: (w ++ [(false, b)]))
      ((T.plan.cutPath l.val.1 l.val.2).map fun e ↦ (T.plan.branchCuts.vertical e.2, c e.2))) :
    δ < 2 * |b - (AxisHistory.reflectSubword w (0, a)).2| := by
  let cuts := (T.plan.cutPath l.val.1 l.val.2).map fun e ↦ (T.plan.branchCuts.vertical e.2, c e.2)
  have path : cuts = List.ofFn (fun i ↦ ((cuts.get i).1, (cuts.get i).2)) :=
    (List.ofFn_get cuts).symm
  change List.Sublist _ cuts at route
  rw [path] at route
  exact AxisHistory.seam_spacing
    (fun r s h ↦ sep.local_words l _ _ path false false r s fun e ↦ h (Prod.mk.inj e).2) route

variable {N M B d : ℕ} {a b : ℤ} {w : List Trace.Line}

/-- In lattice units the spacing is strictly greater than half the scaled reserve.
The earlier vertex line has ordinate `a` and the later one has ordinate `b`. -/
theorem Separated.seam_spacing_int (sep : T.Separated p c δ) (l : T.plan.CutLeaf)
    (hn : 0 < N)
    (route : List.Sublist ((false, (N : ℝ)⁻¹ * a) ::
      (w.reverse.map (Trace.Line.scaledCut (N : ℝ)⁻¹) ++ [(false, (N : ℝ)⁻¹ * b)]))
      ((T.plan.cutPath l.val.1 l.val.2).map fun e ↦ (T.plan.branchCuts.vertical e.2, c e.2))) :
    δ * N < 2 * (↑|a - Trace.preimage true true w b| : ℝ) := by
  have h := sep.seam_spacing l route
  rw [Trace.scaledCut_distance] at h
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  rw [← lt_div_iff₀ hN, mul_div_assoc, Int.cast_abs, Int.cast_sub, ← abs_of_pos hN,
    ← abs_div, sub_div, div_eq_inv_mul, div_eq_inv_mul]
  exact h

/-- A vertex on an earlier seam, reflected through any selected intervening mirrors,
passes the point clearance test at the later seam once its lift fits the chart. -/
theorem Separated.seam_image_away (sep : T.Separated p c δ) (l : T.plan.CutLeaf)
    (hn : 0 < N) (he : Even M) {u : Tile M} (hu : normal true u = (a : ZMod M))
    (chart : |a - Trace.preimage true true w 0| ≤ B) (mesh : 2 * d ≤ δ * N)
    (route : List.Sublist ((false, (N : ℝ)⁻¹ * a) ::
      (w.reverse.map (Trace.Line.scaledCut (N : ℝ)⁻¹) ++ [(false, (N : ℝ)⁻¹ * b)]))
      ((T.plan.cutPath l.val.1 l.val.2).map fun e ↦ (T.plan.branchCuts.vertical e.2, c e.2))) :
    Away true b B d (Trace.image true (w.map (Trace.Line.seam M)) u) := by
  apply Trace.RootAway.away _ he
  refine ⟨a, hu, chart, ?_⟩
  have h : (d : ℝ) ≤ ↑|a - Trace.preimage true true w b| := by
    linarith only [mesh, sep.seam_spacing_int l hn route]
  exact_mod_cast h

end TorusStencil.Pattern
end StatMech.Tiles
