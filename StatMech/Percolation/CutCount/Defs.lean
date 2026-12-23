module

public import StatMech.CMR.Torus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Minimal cuts, spanning trees and cycles of `ℤ^d`

The definitions behind the count of minimal cuts through an edge of `ℤ^d` and the lower bound for
the number of spanning trees of its finite subgraphs. The cycle space of a subgraph is measured by
the least Gram determinant of an integral basis.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount

variable {V E : Type*} {d : ℕ}

/-- The number of spanning trees of a graph. -/
def treeCount (G : SimpleGraph V) : ℕ := Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

/-- The edges of `G` between `A` and its complement. -/
def boundary (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) :=
  {e | ∃ x ∈ A, ∃ y ∉ A, G.Adj x y ∧ e = s(x, y)}

/-- A finite minimal cut: all edges between two connected sides, finite in number. -/
def IsCut (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  ∃ A : Set V, (G.induce A).Connected ∧ (G.induce Aᶜ).Connected ∧ (C : Set (Sym2 V)) = boundary G A

/-- The cube `{0, …, n - 1}^d`. -/
def cube (d n : ℕ) : Set (Fin d → ℤ) := {x | ∀ i, 0 ≤ x i ∧ x i < n}

/-- The integral `h_d` of `log (2 d - 2 ∑ cos (2 π x_i))` over the unit cube. -/
def entropy (d : ℕ) : ℝ :=
  ∫ x in Set.Icc (0 : Fin d → ℝ) 1, log (2 * d - 2 * ∑ i, cos (2 * π * x i))

/-- The constant `κ_d = h_d / (d - 1)`. -/
def slope (d : ℕ) : ℝ := entropy d / (d - 1)

/-- `κ` bounds the number of spanning trees of every finite connected subgraph of `ℤ^d` from below
by the exponential of `κ` times the number of independent cycles. -/
def TreeBound (d : ℕ) (κ : ℝ) : Prop :=
  ∀ H : (grid d).Subgraph, H.verts.Finite → H.Connected →
    exp (κ * (H.edgeSet.ncard + 1 - H.verts.ncard)) ≤ treeCount H.coe

/-! ### Integral Gram determinants -/

/-- The Gram determinant of finitely many integral vectors with finite support. -/
def gramDet {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → E →₀ ℤ) : ℤ :=
  (Matrix.of fun i j ↦ (v i).sum fun e a ↦ a * v j e).det

/-- An integral vector as a rational one. -/
def toRat (v : E →₀ ℤ) : E →₀ ℚ := v.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero

/-- The least Gram determinant of an integral basis of a finite-dimensional rational space `U`: the
squared covolume of its lattice of integral vectors. -/
def gram (U : Submodule ℚ (E →₀ ℚ)) : ℕ :=
  sInf {k : ℕ | ∃ v : Fin (Module.finrank ℚ U) → E →₀ ℤ,
    LinearIndependent ℚ (fun i ↦ toRat (v i)) ∧ (∀ i, toRat (v i) ∈ U) ∧ (k : ℤ) = gramDet v}

/-! ### Cycles -/

/-- The edges of `ℤ^d`: `(x, i)` joins `x` to `x + unit i`. -/
abbrev Edge (d : ℕ) : Type := (Fin d → ℤ) × Fin d

/-- The rational cycles of a subgraph of `ℤ^d`: flows along its edges without sources. -/
def cycleSpace (H : (grid d).Subgraph) : Submodule ℚ (Edge d →₀ ℚ) where
  carrier := {f | (∀ e, f e ≠ 0 → H.Adj e.1 (e.1 + unit e.2)) ∧
    ∀ x, ∑ i, (f (x - unit i, i) - f (x, i)) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun e he ↦ ?_, fun x ↦ ?_⟩
    · by_cases h : f e = 0
      · exact hg e fun h' ↦ he (by simp [h, h'])
      · exact hf e h
    · have h : ∑ i, ((f + g) (x - unit i, i) - (f + g) (x, i)) =
          ∑ i, (f (x - unit i, i) - f (x, i)) + ∑ i, (g (x - unit i, i) - g (x, i)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by simp only [Finsupp.add_apply]; ring
      rw [h, hf' x, hg' x, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨fun e he ↦ hf e fun h ↦ he (by simp [h]), fun x ↦ ?_⟩
    have h : ∑ i, ((c • f) (x - unit i, i) - (c • f) (x, i)) =
        c * ∑ i, (f (x - unit i, i) - f (x, i)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by simp only [Finsupp.smul_apply, smul_eq_mul]; ring
    rw [h, hf' x, mul_zero]

end StatMech.CutCount
