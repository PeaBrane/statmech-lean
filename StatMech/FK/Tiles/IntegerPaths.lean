module

public import StatMech.FK.Tiles.MarkerHistories
public import StatMech.FK.Tiles.SplitHistories
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn

/-!
# Integer cuts for a rounded marker path

Read off the actual integer seams in the order of the two marker histories.
A preliminary row follows its chosen child, whereas each terminal row and
column keeps the prefix. The split into axes occurs after the end folds.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.TorusStencil.Pattern

open Fold Diagram Diagram.BoxFrame

variable {M n s : ℕ} {ε : ℝ} {c : List Bool → ℤ} {h : List Bool}
  {cs : List (BoxFrame.Seam M × Bool)}

private def rounded {α : Type} (n : ℕ) (ε : ℝ) (vertical : Bool) (pos : α → ℝ)
    (right : α → Bool) (e : α) (z : BoxFrame.Seam M × Bool) : Prop :=
  ∃ k : ℤ, |(k : ℝ) / n - pos e| ≤ ε ∧ z = (keep M (!vertical) k, right e)

private theorem vectors {α : Type} {xs : List α} {v : Bool} {pos : α → ℝ} {right : α → Bool}
    (f : List.Forall₂ (rounded n ε v pos right) xs cs) :
    ∃ a : Fin xs.length → ℤ, (∀ i, |(n : ℝ)⁻¹ * a i - pos (xs.get i)| ≤ ε) ∧
      cs = List.ofFn (latticeCuts M (fun _ ↦ v) (fun _ ↦ true) (fun i ↦ right (xs.get i)) a) := by
  have hs (i : Fin xs.length) := f.get i.isLt (i.isLt.trans_eq f.length_eq)
  unfold rounded at hs
  choose a ha he using hs
  refine ⟨a, fun i ↦ ?_, ?_⟩
  · rw [mul_comm, ← div_eq_mul_inv]
    exact ha i
  apply List.ext_getElem
  · rw [List.length_ofFn, f.length_eq]
  intro i hi _
  rw [List.getElem_ofFn]
  exact he ⟨i, hi.trans_eq f.length_eq.symm⟩

private theorem preliminary (R : RowPlan ℕ)
    (near : ∀ e ∈ RowPlan.steps h, |(c e.2 : ℝ) / n - R.seam e.2| ≤ ε) :
    List.Forall₂ (rounded n ε false Prod.snd (fun e ↦ !e.1))
      (R.rows h) (branchCuts (rowSeams M c) h) := by
  induction h with
  | nil => exact .nil
  | cons b h ih =>
    rw [R.rows_cons, branchCuts]
    refine List.rel_append (ih fun e he ↦ near e (by simp [RowPlan.steps, he])) ?_
    exact .cons ⟨c h, near (b, h) (by simp [RowPlan.steps]), by simp [rowSeams, seamAt, keep]⟩ .nil

private theorem terminal_blocks {es : List (Bool × ℝ)} {xs : List ℝ}
    (low : ∀ e ∈ es, e.1 = true)
    (f : Follows n ε (es ++ xs.map fun x ↦ (false, x)) cs) :
    ∃ rs ds, cs = rs ++ ds ∧
      List.Forall₂ (rounded n ε false Prod.snd (fun e ↦ !e.1)) es rs ∧
      List.Forall₂ (rounded n ε true id (fun _ ↦ false)) xs ds := by
  induction es generalizing cs with
  | nil =>
    refine ⟨[], cs, rfl, .nil, ?_⟩
    rw [Follows, List.nil_append, List.forall₂_map_left_iff] at f
    exact f
  | cons e es ih =>
    cases f with
    | cons hz ft =>
      obtain ⟨k, hk, rfl⟩ := hz
      obtain ⟨rs, ds, rfl, hr, hd⟩ := ih (fun t ht ↦ low t (List.mem_cons_of_mem _ ht)) ft
      refine ⟨_ :: rs, ds, rfl, .cons ⟨k, hk, ?_⟩ hr, hd⟩
      simp [low e List.mem_cons_self]

variable {lam c₀ : ℝ} (T : Pattern lam c₀) {D : CellChart ℕ} {base X : ℝ}
  {p : ProbePair} {u : List ℕ}

/-- The actual path has the two nominal lengths, the retained sides of the ideal
rows and columns, and the same coordinate error on both axes. The seam keys all
use the lower half first, even on preliminary steps taking the second child. -/
theorem integerPaths (ht : (T.rows D base).Realizes s) (hj : (h, u, none) ∈ T.plan.jobs)
    (near : CloseRows (T.rows D base) (T.rows D base).seam n ε c)
    (f : Follows n ε (T.terminal D base p X h u) cs) :
    let rows := T.markerRows D base h
    let cuts := T.markerCuts p X u
    ∃ right : Fin rows.length → Bool, ∃ a : Fin rows.length → ℤ, ∃ b : Fin cuts.length → ℤ,
      (∀ i, (true != right i) = (rows.get i).1) ∧
      (∀ i, |(n : ℝ)⁻¹ * a i - (rows.get i).2| ≤ ε) ∧
      (∀ i, |(n : ℝ)⁻¹ * b i - cuts.get i| ≤ ε) ∧
      branchCuts (rowSeams M c) h ++ cs =
        List.ofFn (latticeCuts M (SplitHistories.axes rows.length cuts.length)
          (Fin.append (fun _ ↦ true) (fun _ ↦ true)) (Fin.append right (fun _ ↦ false))
          (Fin.append a b)) := by
  let R := T.rows D base
  have close (e) (he : e ∈ RowPlan.steps h) : |(c e.2 : ℝ) / n - R.seam e.2| ≤ ε := by
    obtain ⟨w, j, hw⟩ := ht.ancestors (h, u, none) hj e he
    exact near (e.2, w, some j) hw
  obtain ⟨rs, ds, rfl, hr, hd⟩ := terminal_blocks
    (D.endRows_spec (R.base h) T.plan.d (R.cells h)).2 (xs := T.markerCuts p X u) f
  intro rows cuts
  obtain ⟨a, ha, ea⟩ := vectors (xs := rows) (cs := branchCuts (rowSeams M c) h ++ rs)
    (List.rel_append (preliminary (M := M) R close) hr)
  obtain ⟨b, hb, eb⟩ := vectors (xs := cuts) hd
  refine ⟨fun i ↦ !(rows.get i).1, a, b, ?_, ha, hb, ?_⟩
  · simp
  rw [SplitHistories.cuts, ← List.append_assoc, ea, eb]

end StatMech.Tiles.TorusStencil.Pattern
