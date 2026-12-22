module

public import StatMech.Percolation.Excess

/-!
# Internal clusters of an interval

The points of `{0, …, n - 1}` linked by open pairs inside this interval, the cells of the interval,
and what it means that a cluster fills a cell or that a configuration has few interfaces.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Config)
namespace StatMech.Excess

/-- The internal cluster of `x` in `{0, …, n - 1}`: the points linked to `x` by open pairs inside
this interval. -/
def internalCluster (n : ℕ) (ω : Config 1) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun y ↦ (interval n).Linked (openBonds (see 0 n ω)) x y

/-- The cell `i` of `{0, …, n - 1}` cut into `m` cells of equal length: the points `x` with
`i n ≤ m x < (i + 1) n`. -/
def cell (n m i : ℕ) : Finset (Fin n) :=
  univ.filter fun x ↦ i * n ≤ m * (x : ℕ) ∧ m * (x : ℕ) < (i + 1) * n

/-- The internal cluster of `x` contains at least the fraction `t` of the cell `i`. -/
def Fills (n m : ℕ) (t : ℝ) (ω : Config 1) (x : Fin n) (i : ℕ) : Prop :=
  t * (cell n m i).card ≤ (internalCluster n ω x ∩ cell n m i).card

/-- With at most `M` exceptions each, every one of the `m` cells is filled at density `t` by the
internal cluster of a chosen point, and the chosen points of neighboring cells lie in the same
internal cluster. -/
def FewInterfaces (n m M : ℕ) (t : ℝ) (ω : Config 1) : Prop :=
  ∃ f : ℕ → Fin n, ((range m).filter fun i ↦ ¬ Fills n m t ω (f i) i).card ≤ M ∧
    ((range (m - 1)).filter fun i ↦ f (i + 1) ∉ internalCluster n ω (f i)).card ≤ M

/-- Every point of the interval lies in exactly one of the `m` cells. -/
theorem existsUnique_mem_cell {n m : ℕ} (hm : 0 < m) (x : Fin n) :
    ∃! i, i < m ∧ x ∈ cell n m i := by
  have hn : 0 < n := x.pos
  refine ⟨m * x / n, ⟨Nat.div_lt_of_lt_mul ?_, ?_⟩, fun i hi ↦ ?_⟩
  · rw [mul_comm n m]
    exact Nat.mul_lt_mul_of_pos_left x.isLt hm
  · simp only [cell, mem_filter, mem_univ, true_and]
    exact ⟨Nat.div_mul_le_self _ _, by
      rw [Nat.succ_mul]; exact Nat.lt_div_mul_add hn⟩
  · simp only [cell, mem_filter, mem_univ, true_and] at hi
    exact (Nat.div_eq_of_lt_le hi.2.1 hi.2.2).symm

end StatMech.Excess
