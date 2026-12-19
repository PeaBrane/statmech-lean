module

public import StatMech.RandomCurrent.BoxContinuity
import Mathlib.Tactic.FunProp

/-!
# Spontaneous magnetization

The infimum runs over a site in a finite cube. Translation and volume comparison
identify this directed infimum with the limit at the center of expanding odd cubes.
At any zero of the infimum, finite-volume continuity gives two-sided continuity.
-/
@[expose] public section
noncomputable section
open Filter Finset
open scoped Topology
namespace StatMech.RandomCurrent.Box

def center (n : ℕ) : Vertex (2 * n + 1) := fun _ => ⟨n, by omega⟩

abbrev PointedBox := Σ n, Vertex n

instance : Nonempty PointedBox := ⟨⟨1, center 0⟩⟩

def spontaneous (β : ℝ) : ℝ := ⨅ p : PointedBox, magnetization β p.2

variable {β K : ℝ}

theorem spontaneous_nonneg (hβ : 0 ≤ β) : 0 ≤ spontaneous β :=
  le_ciInf fun _ => magnetization_nonneg hβ _

theorem spontaneous_le (hβ : 0 ≤ β) {n : ℕ} (x : Vertex n) :
    spontaneous β ≤ magnetization β x :=
  ciInf_le (f := fun p : PointedBox => magnetization β p.2)
    ⟨0, by rintro _ ⟨p, rfl⟩; exact magnetization_nonneg hβ p.2⟩ ⟨n, x⟩

theorem spontaneous_eq_zero (hβ : 0 < β) (hK : 0 ≤ K) (hir : AxisBound β K) :
    spontaneous β = 0 :=
  uniform_lower_eq_zero hβ hK hir (spontaneous_nonneg hβ.le)
    (Eventually.of_forall fun _ => spontaneous_le hβ.le)

theorem continuous_magnetization {n : ℕ} (x : Vertex n) :
    Continuous (fun b => magnetization b x) := by
  simp_rw [magnetization_eq_expectation, expectation]
  have hw (σ : Vertex n → Bit) : Continuous (fun b => nearestWeight b (field n b) σ) := by
    unfold nearestWeight field
    fun_prop
  refine Continuous.div ?_ ?_ ?_
  · exact continuous_finsetSum _ fun σ _ => continuous_const.mul (hw σ)
  · exact continuous_finsetSum _ fun σ _ => hw σ
  · intro b
    exact (sum_pos (fun σ _ => Real.exp_pos _) univ_nonempty).ne'

theorem continuousAt_of_zero (hβ : 0 < β) (hzero : spontaneous β = 0) :
    ContinuousAt spontaneous β := by
  change Tendsto spontaneous (𝓝 β) (𝓝 (spontaneous β))
  rw [hzero]
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [lt_mem_nhds hβ] with t ht
    exact hb.trans_le (spontaneous_nonneg ht.le)
  · rw [← hzero] at hb
    obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt
      (f := fun p : PointedBox => magnetization β p.2) hb
    filter_upwards [lt_mem_nhds hβ, (continuous_magnetization p.2).continuousAt
      |>.eventually (gt_mem_nhds hp)] with t ht h
    exact (spontaneous_le ht.le p.2).trans_lt h

/-- The transition is continuous at any positive inverse temperature satisfying the
axial free bound, without any uniqueness hypothesis on infinite-volume currents. -/
theorem continuity_of_axisBound (hβ : 0 < β) (hK : 0 ≤ K) (hir : AxisBound β K) :
    spontaneous β = 0 ∧ ContinuousAt spontaneous β :=
  ⟨spontaneous_eq_zero hβ hK hir,
    continuousAt_of_zero hβ (spontaneous_eq_zero hβ hK hir)⟩

end StatMech.RandomCurrent.Box
