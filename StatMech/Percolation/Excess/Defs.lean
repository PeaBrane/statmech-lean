module

public import StatMech.Percolation.Network
public import StatMech.Percolation.LongRange.Model
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The excess of a Poisson multigraph and percolation on the line

The excess of a finite multigraph is the number of edges minus the number of vertices plus the
number of components. On an interval of integers with independent Poisson edge numbers its mean is
`intervalExcess K N`, and `density K` is its growth per vertex. The percolation law on all of `ℤ`
with the same connection probabilities is `lineLaw K`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal
open Peapods.LongRange (Vertex Pair Config Connected InfiniteAt)
namespace StatMech.Excess

/-! ### Finite multigraphs -/

section Finite
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Independent Poisson numbers of parallel edges, with mean `u e` at the edge `e`. -/
def poissonLaw (u : E → ℝ≥0) : Measure (E → ℕ) := Measure.pi fun e ↦ poissonMeasure (u e)

instance (u : E → ℝ≥0) : IsProbabilityMeasure (poissonLaw u) := by
  unfold poissonLaw; infer_instance

/-- The edges that occur at least once. -/
def support (n : E → ℕ) : Finset E := Finset.univ.filter fun e ↦ n e ≠ 0

/-- The excess (cyclomatic number) of a multigraph in which the edge `e` occurs `n e` times:
number of edges, minus number of vertices, plus number of components. -/
def excess (G : Network V E) (n : E → ℕ) : ℝ :=
  ∑ e, (n e : ℝ) - Fintype.card V + G.count (support n)

/-- The expected excess when the edge numbers are independent Poisson variables of means `u`. -/
def meanExcess (G : Network V E) (u : E → ℝ≥0) : ℝ := ∫ n, excess G n ∂poissonLaw u

/-- The probability that `x` and `y` lie in one component of the Poisson multigraph. -/
def linkProb (G : Network V E) (u : E → ℝ≥0) (x y : V) : ℝ :=
  (poissonLaw u).real {n | G.Linked (support n) x y}

end Finite

/-! ### Intervals of the line -/

/-- The pairs `i < l` of an interval with `N` points. -/
abbrev IntervalEdge (N : ℕ) := {e : Fin N × Fin N // e.1 < e.2}

/-- The complete graph on an interval with `N` points. -/
def interval (N : ℕ) : Network (Fin N) (IntervalEdge N) := ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩

/-- The distance `l - i` of the pair `i < l`. -/
def separation {N : ℕ} (e : IntervalEdge N) : ℕ := (e.1.2 : ℕ) - (e.1.1 : ℕ)

/-- The rate `K (l - i)` of the pair `i < l`. The value `K 0` is never used. -/
def rate (K : ℕ → ℝ≥0) (N : ℕ) (e : IntervalEdge N) : ℝ≥0 := K (separation e)

/-- `q_K(N)`: the expected excess of the Poisson multigraph on an interval with `N` points. -/
def intervalExcess (K : ℕ → ℝ≥0) (N : ℕ) : ℝ := meanExcess (interval N) (rate K N)

/-- `p_K`: the excess per vertex, the supremum of the increments `q_K(N + 1) - q_K(N)`. -/
def density (K : ℕ → ℝ≥0) : ℝ := ⨆ N, (intervalExcess K (N + 1) - intervalExcess K N)

/-- `c_K(N) = N p_K - q_K(N)`. -/
def deficit (K : ℕ → ℝ≥0) (N : ℕ) : ℝ := N * density K - intervalExcess K N

/-! ### The whole line -/

/-- The probability `1 - exp (-r)` that a Poisson number of mean `r` is not zero. -/
def openProb (r : ℝ≥0) : Set.Icc (0 : ℝ) 1 :=
  ⟨Bond.activation r, Set.Ico_subset_Icc_self (Bond.activation_mem r.2)⟩

/-- The rate `K |x - y|` of the pair `{x, y}` of integers. -/
def pairRate (K : ℕ → ℝ≥0) : Pair 1 → ℝ≥0 :=
  Sym2.lift ⟨fun x y ↦ K (x 0 - y 0).natAbs, fun x y ↦ by
    dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩

/-- Percolation on `ℤ` in which `{x, y}` is open with probability `1 - exp (-K |x - y|)`. -/
def lineLaw (K : ℕ → ℝ≥0) : Measure (Config 1) :=
  OAI.ProductCylinder.law fun e ↦ openProb (pairRate K e)

instance (K : ℕ → ℝ≥0) : IsProbabilityMeasure (lineLaw K) := by
  unfold lineLaw; infer_instance

/-- `θ_K`: the probability that the cluster of `0` is infinite. -/
def theta (K : ℕ → ℝ≥0) : ℝ := (lineLaw K).real (InfiniteAt 0)

/-- `P_K(0 ↔ d)` on the whole line. -/
def lineLinkProb (K : ℕ → ℝ≥0) (d : ℕ) : ℝ :=
  (lineLaw K).real {ω | Connected ω 0 fun _ ↦ (d : ℤ)}

@[simp] theorem pairRate_mk (K : ℕ → ℝ≥0) (x y : Vertex 1) :
    pairRate K s(x, y) = K (x 0 - y 0).natAbs := rfl

/-! ### Agreement with the library's model -/

/-- The kernel of the library's long-range model on `ℤ` with weight `K |x|`. -/
def kernel (K : ℕ → ℝ≥0) (hK : Summable K) : Peapods.LongRange.Kernel 1 where
  J x := K (x 0).natAbs
  nonneg _ := NNReal.coe_nonneg _
  even x := by simp
  summable := by
    have h : Summable fun n : ℤ ↦ (K n.natAbs : ℝ) := by
      have hK' : Summable fun n : ℕ ↦ (K n : ℝ) := NNReal.summable_coe.mpr hK
      apply Summable.of_nat_of_neg <;> simpa using hK'
    exact h.comp_injective (i := fun x : Vertex 1 ↦ x 0) fun x y hxy ↦
      funext fun i ↦ by rwa [Subsingleton.elim i 0]

/-- At the rates `β K` the infinite-cluster density is that of the library's model at inverse
temperature `β`. -/
theorem theta_smul {K : ℕ → ℝ≥0} (hK : Summable K) (β : ℝ≥0) :
    theta (β • K) = (kernel K hK).theta β := by
  unfold theta Peapods.LongRange.Kernel.theta lineLaw Peapods.LongRange.Kernel.law
  congr 2
  funext e
  induction e using Sym2.ind with
  | _ x y =>
    apply Subtype.ext
    simp [openProb, Peapods.LongRange.Kernel.edgeProb, kernel]

end StatMech.Excess
