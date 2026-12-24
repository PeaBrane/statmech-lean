module

public import StatMech.FK.Tiles.Weights
import Mathlib.Tactic.Ring

/-!
# Mixed differences of two primitives

A primitive is a sum over the marked step of a path. The steps before the marked one carry a string
of angle `lam + π`.

* `stencil_eq`: Step 1 of [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534). In the
  mixed difference all terms marked on the common part of the paths cancel. Eight terms remain, and
  in each of them the strings before the marked step are complete.
* `pathString_append`, `pathString_eq_zero`: the string along a path.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

namespace Diagram

/-! ### Sums over the marked step -/

/-- The sum over the marked step of a path. -/
def stepSum {V : Type*} [AddCommMonoid V] (G : List ℤ → ℤ → V) (l : List ℤ) : V :=
  ∑ i : Fin l.length, G (l.take i) l[i]

section StepSum
variable {V : Type*} [AddCommMonoid V]

theorem stepSum_nil (G : List ℤ → ℤ → V) : stepSum G [] = 0 := Fin.sum_univ_zero _

theorem stepSum_cons (G : List ℤ → ℤ → V) (a : ℤ) (l : List ℤ) :
    stepSum G (a :: l) = G [] a + stepSum (fun t ↦ G (a :: t)) l :=
  Fin.sum_univ_succ (n := l.length) fun i ↦ G ((a :: l).take i) (a :: l)[i]

theorem stepSum_append (G : List ℤ → ℤ → V) (l m : List ℤ) :
    stepSum G (l ++ m) = stepSum G l + stepSum (fun t ↦ G (l ++ t)) m := by
  induction l generalizing G with
  | nil => simp only [List.nil_append, stepSum_nil, zero_add]
  | cons a l ih => simp only [List.cons_append, stepSum_cons, ih, add_assoc]

theorem stepSum_two (G : List ℤ → ℤ → V) (l : List ℤ) (a b : ℤ) :
    stepSum G (l ++ [a, b]) = stepSum G l + (G l a + G (l ++ [a]) b) := by
  rw [stepSum_append, stepSum_cons, stepSum_cons, stepSum_nil, add_zero, List.append_nil]

end StepSum

variable (lam : ℝ) (D : Diagram M)

section
variable [NeZero M]

/-- **Differences leave eight terms.** All terms marked on the common part of the paths cancel. -/
theorem stencil_eq (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ) (b : ℤ) :
    D.stencil lam v l m a b = Comb.value lam (D.stencilTerms lam v l m a b) := by
  obtain ⟨F, hF⟩ : ∃ F : List ℤ → ℤ → List ℤ → ℤ → ℂ,
      ∀ t c t' c', ((D.mark lam v t c).mark lam v t' c').value lam = F t c t' c' :=
    ⟨_, fun _ _ _ _ ↦ rfl⟩
  have h (l m : List ℤ) : D.twoPaths lam v l m = stepSum (fun t c ↦ stepSum (F t c) m) l := by
    simp only [twoPaths, stepSum, hF]
  have h2 : List.finRange 2 = [0, 1] := rfl
  simp only [stencil, stencilTerms, h, stepSum_two, h2, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, Comb.value, hF,
    List.sum_cons, List.sum_nil, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, List.replicate_zero,
    List.replicate_one, pow_zero, pow_one]
  ring

end

/-! ### Strings along a path -/

/-- One step from a corner. -/
def step (v : Tile M) (α : Fin 4) : Tile M := move v (dir α).1 (dir α).2

theorem pathEnd_append (v : Tile M) (l m : List ℤ) :
    pathEnd v (l ++ m) = pathEnd (pathEnd v l) m := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => exact ih (pathEnd v [a])

theorem pathString_append (θ : ℝ) (v : Tile M) (l m : List ℤ) (f : Flag M) :
    pathString θ v (l ++ m) f = pathString θ v l f + pathString θ (pathEnd v l) m f := by
  induction l generalizing v with
  | nil => simp [pathString, pathEnd]
  | cons a l ih =>
    rw [List.cons_append, pathString, pathString, ih,
      show pathEnd (pathEnd v [a]) l = pathEnd v (a :: l) from rfl]
    ring

theorem opp_eq_iff {f g : Flag M} : opp f = g ↔ f = opp g :=
  ⟨fun h ↦ by rw [← h, opp_opp], fun h ↦ by rw [h, opp_opp]⟩

theorem pathString_opp (θ : ℝ) (v : Tile M) (l : List ℤ) (f : Flag M) :
    pathString θ v l (opp f) = -pathString θ v l f := by
  induction l generalizing v with
  | nil => simp [pathString]
  | cons a l ih =>
    rw [pathString, pathString, ih]
    simp only [opp_eq_iff, opp_opp]
    ring

theorem pathString_take_eq_zero (θ : ℝ) {v : Tile M} {l : List ℤ} {f : Flag M}
    (h : ∀ i : Fin l.length, sideAt (pathEnd v (l.take i)) (l[i] : ZMod 4) ≠ f ∧
      sideAt (pathEnd v (l.take i)) (l[i] : ZMod 4) ≠ opp f) (n : ℕ) :
    pathString θ v (l.take n) f = 0 := by
  induction l generalizing v n with
  | nil => simp [pathString]
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have h0 : sideAt v (a : ZMod 4) ≠ f ∧ sideAt v (a : ZMod 4) ≠ opp f :=
        h ⟨0, Nat.succ_pos _⟩
      rw [List.take_succ_cons, pathString, ite_eq_right h0.1.symm,
        ite_eq_right fun h ↦ h0.2 (opp_eq_iff.2 h).symm,
        ih (v := pathEnd v [a]) fun i ↦ h i.succ]
      ring

theorem pathString_eq_zero (θ : ℝ) {v : Tile M} {l : List ℤ} {f : Flag M}
    (h : ∀ i : Fin l.length, sideAt (pathEnd v (l.take i)) (l[i] : ZMod 4) ≠ f ∧
      sideAt (pathEnd v (l.take i)) (l[i] : ZMod 4) ≠ opp f) : pathString θ v l f = 0 := by
  have := pathString_take_eq_zero θ h l.length
  rwa [List.take_length] at this

end Diagram
end StatMech.Tiles
