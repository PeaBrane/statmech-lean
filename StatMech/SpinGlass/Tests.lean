module

public import StatMech.SpinGlass.Observable
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Local Lipschitz tests determine the joint law

Bounded functions of finitely many couplings and spins that are Lipschitz in the couplings form an
algebra that separates configurations. Two finite measures that agree on them are equal.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset Function
open scoped BoundedContinuousFunction
namespace StatMech.SpinGlass

variable {ι : Type*} [AddCommGroup ι] {D : Finset ι}

theorem LocalLipschitz.continuous {f : Config D → ℝ} (h : LocalLipschitz f) : Continuous f := by
  obtain ⟨B, S, M, K, h⟩ := h.exists_isTest
  exact h.continuous

namespace LocalLipschitz

omit [AddCommGroup ι] in
private theorem dist_mono {B B' : Finset (ι × ↥D)} (h : B ⊆ B') (J J' : ι × ↥D → ℝ) :
    √(∑ e ∈ B, (J e - J' e) ^ 2) ≤ √(∑ e ∈ B', (J e - J' e) ^ 2) :=
  Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _)

omit [AddCommGroup ι] in
theorem const (c : ℝ) : LocalLipschitz fun _ : Config D ↦ c :=
  ⟨∅, ∅, |c|, 0, fun _ ↦ le_rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

omit [AddCommGroup ι] in
theorem add {f g : Config D → ℝ} (hf : LocalLipschitz f) (hg : LocalLipschitz g) :
    LocalLipschitz fun ω ↦ f ω + g ω := by
  classical
  obtain ⟨B, S, M, K, h1, h2, h3⟩ := hf
  obtain ⟨B', S', M', K', h1', h2', h3'⟩ := hg
  refine ⟨B ∪ B', S ∪ S', M + M', |K| + |K'|, fun ω ↦ (abs_add_le _ _).trans
    (add_le_add (h1 ω) (h1' ω)), fun J σ σ' h ↦ ?_, fun J J' σ ↦ ?_⟩
  · beta_reduce
    rw [h2 J σ σ' fun x hx ↦ h x (mem_union_left _ hx),
      h2' J σ σ' fun x hx ↦ h x (mem_union_right _ hx)]
  · have a1 := (h3 J J' σ).trans (mul_le_mul (le_abs_self K)
      (dist_mono (subset_union_left (s₂ := B')) J J') (Real.sqrt_nonneg _) (abs_nonneg K))
    have a2 := (h3' J J' σ).trans (mul_le_mul (le_abs_self K')
      (dist_mono (subset_union_right (s₁ := B)) J J') (Real.sqrt_nonneg _) (abs_nonneg K'))
    rw [add_mul, show f (J, σ) + g (J, σ) - (f (J', σ) + g (J', σ)) =
      f (J, σ) - f (J', σ) + (g (J, σ) - g (J', σ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add a1 a2)

omit [AddCommGroup ι] in
theorem mul {f g : Config D → ℝ} (hf : LocalLipschitz f) (hg : LocalLipschitz g) :
    LocalLipschitz fun ω ↦ f ω * g ω := by
  classical
  obtain ⟨B, S, M, K, h1, h2, h3⟩ := hf
  obtain ⟨B', S', M', K', h1', h2', h3'⟩ := hg
  have hM : 0 ≤ M := (abs_nonneg _).trans (h1 (0, plus))
  have hM' : 0 ≤ M' := (abs_nonneg _).trans (h1' (0, plus))
  refine ⟨B ∪ B', S ∪ S', M * M', M' * |K| + M * |K'|, fun ω ↦ ?_, fun J σ σ' h ↦ ?_,
    fun J J' σ ↦ ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (h1 ω) (h1' ω) (abs_nonneg _) hM
  · beta_reduce
    rw [h2 J σ σ' fun x hx ↦ h x (mem_union_left _ hx),
      h2' J σ σ' fun x hx ↦ h x (mem_union_right _ hx)]
  · have a1 := (h3 J J' σ).trans (mul_le_mul (le_abs_self K)
      (dist_mono (subset_union_left (s₂ := B')) J J') (Real.sqrt_nonneg _) (abs_nonneg K))
    have a2 := (h3' J J' σ).trans (mul_le_mul (le_abs_self K')
      (dist_mono (subset_union_right (s₁ := B)) J J') (Real.sqrt_nonneg _) (abs_nonneg K'))
    rw [show f (J, σ) * g (J, σ) - f (J', σ) * g (J', σ) =
      g (J, σ) * (f (J, σ) - f (J', σ)) + f (J', σ) * (g (J, σ) - g (J', σ)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul (h1' _) a1 (abs_nonneg _) hM')
      (mul_le_mul (h1 _) a2 (abs_nonneg _) hM)

omit [AddCommGroup ι] in
/-- One coupling, compared with a fixed value and cut off at distance one. -/
theorem coupling (e : ι × ↥D) (a : ℝ) : LocalLipschitz fun ω : Config D ↦ min 1 |ω.1 e - a| := by
  refine ⟨{e}, ∅, 1, 1, fun ω ↦ ?_, fun _ _ _ _ ↦ rfl, fun J J' σ ↦ ?_⟩
  · rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
    exact min_le_left _ _
  · rw [sum_singleton, Real.sqrt_sq_eq_abs, one_mul]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    congr 1
    ring

omit [AddCommGroup ι] in
/-- One spin. -/
theorem spin (x : ι) : LocalLipschitz fun ω : Config D ↦ if ω.2 x then (1 : ℝ) else 0 := by
  refine ⟨∅, {x}, 1, 0, fun ω ↦ ?_, fun J σ σ' h ↦ ?_, fun J J' σ ↦ by simp⟩
  · beta_reduce
    split <;> simp
  · simp only [h x (mem_singleton_self x)]

end LocalLipschitz

/-- The local Lipschitz tests as an algebra of bounded continuous functions. -/
def testAlgebra (D : Finset ι) : StarSubalgebra ℝ (Config D →ᵇ ℝ) where
  carrier := {g | LocalLipschitz g}
  mul_mem' hf hg := hf.mul hg
  add_mem' hf hg := hf.add hg
  algebraMap_mem' c := LocalLipschitz.const c
  star_mem' h := by simpa using h

theorem LocalLipschitz.exists_mem {f : Config D → ℝ} (h : LocalLipschitz f) :
    ∃ g ∈ testAlgebra D, ⇑g = f := by
  obtain ⟨_, _, M, _, h1, _⟩ := id h
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup f h.continuous M h1, h, rfl⟩

/-- Two finite measures that agree on all local Lipschitz tests are equal. -/
theorem ext_of_localLipschitz [Countable ι] {ν ν' : Measure (Config D)} [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (h : ∀ f, LocalLipschitz f → ∫ ω, f ω ∂ν = ∫ ω, f ω ∂ν') : ν = ν' := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace (ι → Bool) := inferInstance
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := testAlgebra D) ?_
    fun g hg ↦ h g hg
  intro ω ω' hne
  have key {f : Config D → ℝ} (hf : LocalLipschitz f) (hf' : f ω ≠ f ω') :
      ∃ k ∈ (fun g : C(Config D, ℝ) ↦ (g : Config D → ℝ)) ''
        ((testAlgebra D).map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ) :
          Set C(Config D, ℝ)), k ω ≠ k ω' := by
    obtain ⟨g, hg, rfl⟩ := hf.exists_mem
    exact ⟨g, ⟨g.toContinuousMap, ⟨g, hg, rfl⟩, rfl⟩, hf'⟩
  by_cases h1 : ω.1 = ω'.1
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp fun h2 : ω.2 = ω'.2 ↦ hne (Prod.ext h1 h2)
    refine key (.spin x) ?_
    revert hx
    cases ω.2 x <;> cases ω'.2 x <;> simp
  · obtain ⟨e, he⟩ := Function.ne_iff.mp h1
    refine key (.coupling e (ω'.1 e)) ?_
    rw [sub_self, abs_zero, min_eq_right zero_le_one]
    exact (lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr he))).ne'

end StatMech.SpinGlass
