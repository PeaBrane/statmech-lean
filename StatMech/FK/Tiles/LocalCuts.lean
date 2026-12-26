module

public import StatMech.FK.Tiles.CutSeparation
public import StatMech.FK.Tiles.MarkerHistories
import Mathlib.Data.List.Forall2

/-!
# Extending rounded cuts on one branch

Each branch uses distinct coordinates of the shared vector. A realization of the
rounded cuts on that branch therefore extends to the full menu without increasing
the rounding error. This lets the uniform separation margin apply to each path.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.TorusStencil.Pattern
open Fold

private theorem extend_coordinates {n d : ℕ} {μ ε : ℝ} (hε : 0 ≤ ε)
    {c : Fin n → ℝ} {xs : List (Bool × Fin n)} {k : Fin d → ℤ}
    (inj : Function.Injective fun i ↦ (xs.get i).2)
    (near : List.Forall₂ (fun x z ↦ |μ * (z : ℤ) - (x : ℝ)| ≤ ε)
      (xs.map fun x ↦ c x.2) (List.ofFn k)) :
    ∃ e : Fin n → ℝ, dist e c ≤ ε ∧
      (xs.map fun x ↦ e x.2) = List.ofFn (fun i ↦ μ * k i) := by
  have len : xs.length = d := by simpa only [List.length_map, List.length_ofFn] using near.length_eq
  subst d
  let key := fun i ↦ (xs.get i).2
  let v := fun i ↦ μ * k i
  let e := Function.extend key v c
  have he (i) : e (key i) = v i := inj.extend_apply v c i
  refine ⟨e, (dist_pi_le_iff hε).mpr ?_, ?_⟩
  · intro j
    by_cases hj : ∃ i, key i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [he, Real.dist_eq]
      rw [List.forall₂_map_left_iff] at near
      have h := near.get i.isLt (by simpa only [List.length_ofFn] using i.isLt)
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at h
      exact h
    rw [show e j = c j from Function.extend_apply' v c j hj, dist_self]
    exact hε
  apply List.ext_getElem
  · rw [List.length_map, List.length_ofFn]
  intro i hi _
  rw [List.getElem_map, List.getElem_ofFn]
  exact he ⟨i, by simpa only [List.length_map] using hi⟩

variable {lam c₀ : ℝ}

/-- On any requested leaf, a rounding of the shared row and terminal targets is
the restriction of a vector in the same closed ball. The axis flags agree with
the row and column decomposition of the integer path. -/
theorem extendRoundedCuts (T : Pattern lam c₀) (D : CellChart ℕ) (base : ℝ) (p : ProbePair)
    (X : ℝ) {c : T.CutVector} {h : List Bool} {u : List ℕ} (hu : (h, u, none) ∈ T.plan.jobs)
    {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (a : Fin (T.markerRows D base h).length → ℤ)
    (b : Fin (T.markerCuts p X u).length → ℤ)
    (near : List.Forall₂ (fun x k ↦ |(N : ℝ)⁻¹ * (k : ℤ) - (x : ℝ)| ≤ ε)
      (((RowPlan.steps h).map fun z ↦ T.sharedRow D base c z.2) ++
        (T.sharedPath c h u).map Prod.snd)
      (List.ofFn a ++ List.ofFn b)) :
    ∃ e : T.CutVector, dist e c ≤ ε ∧
      (T.plan.cutPath h u).map (fun z ↦ (T.plan.branchCuts.vertical z.2, e z.2)) =
        List.ofFn (fun t ↦ (SplitHistories.axes (T.markerRows D base h).length
          (T.markerCuts p X u).length t, (N : ℝ)⁻¹ * Fin.append a b t)) := by
  have coords := congrArg (List.map Prod.snd) (T.shared_cutPath D base c hu)
  simp only [List.map_map, List.map_append, Function.comp_def] at coords
  rw [← coords, ← List.ofFn_fin_append] at near
  obtain ⟨e, he, path⟩ := extend_coordinates hε (SlabPlan.cutPath_strictMono hu).injective near
  have rows : (T.markerRows D base h).length = h.length + T.plan.d := by
    simp only [markerRows, List.length_append, RowPlan.rows_length, (D.endRows_spec _ _ _).1]
  exact ⟨e, he, split_cutPath (T := T) (c := e) ⟨(h, u), hu⟩ a b rows path⟩

end StatMech.Tiles.TorusStencil.Pattern
