module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.Real.Sqrt

/-!
# Approximation by the rescaling factors at large parameters

The functions `u / (1 + (u² - 1) w)` of `w ∈ [0, 1]` with `u ≥ 1` span a dense subspace of the
continuous functions. The closure of their span is an algebra because of the partial fractions of a
product, so the Stone–Weierstrass theorem applies.
-/

@[expose] public section
noncomputable section
open Set
namespace StatMech.IsingChain.ResponseApprox

/-- The factor by which the term of a zero at the position `w` changes when the hyperbolic tangent
of the field is multiplied by `u`. -/
def factor (u w : ℝ) : ℝ := u / (1 + (u ^ 2 - 1) * w)

theorem one_add_mul_pos (x : ℝ) (w : Icc (0 : ℝ) 1) : 0 < 1 + x ^ 2 * (w : ℝ) :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg x) w.2.1)

/-- The function `1 / (1 + x² w)` of `w ∈ [0, 1]`, continuous in `x` for the supremum norm. -/
def resolvent : C(ℝ, C(Icc (0 : ℝ) 1, ℝ)) :=
  ContinuousMap.curry ⟨fun p ↦ 1 / (1 + p.1 ^ 2 * (p.2 : ℝ)),
    continuous_const.div (by fun_prop) fun p ↦ (one_add_mul_pos p.1 p.2).ne'⟩

theorem resolvent_apply (x : ℝ) (w : Icc (0 : ℝ) 1) :
    resolvent x w = 1 / (1 + x ^ 2 * (w : ℝ)) := rfl

/-- The uniform limits of the linear combinations of the functions `resolvent x`. -/
def limits : Submodule ℝ C(Icc (0 : ℝ) 1, ℝ) :=
  (Submodule.span ℝ (range resolvent)).topologicalClosure

theorem isClosed_limits : IsClosed (limits : Set C(Icc (0 : ℝ) 1, ℝ)) :=
  Submodule.isClosed_topologicalClosure _

theorem resolvent_mem (x : ℝ) : resolvent x ∈ limits :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)

theorem resolvent_mul_mem (x y : ℝ) : resolvent x * resolvent y ∈ limits := by
  have hc : IsClosed {z | resolvent z * resolvent y ∈ limits} :=
    isClosed_limits.preimage ((map_continuous resolvent).mul continuous_const)
  have hd : Dense {z : ℝ | z ^ 2 ≠ y ^ 2} := by
    refine ((toFinite {y, -y}).countable.dense_compl ℝ).mono ?_
    intro z hz h
    exact hz (by simpa using sq_eq_sq_iff_eq_or_eq_neg.1 h)
  refine hc.closure_subset_iff.2 (fun z hz ↦ ?_) (hd x)
  have h : resolvent z * resolvent y =
      (z ^ 2 - y ^ 2)⁻¹ • (z ^ 2 • resolvent z - y ^ 2 • resolvent y) := by
    ext w
    have h₃ : z ^ 2 - y ^ 2 ≠ 0 := sub_ne_zero.2 hz
    have h₀ (v : ℝ) (h₁ : 1 + z ^ 2 * v ≠ 0) (h₂ : 1 + y ^ 2 * v ≠ 0) :
        1 / (1 + z ^ 2 * v) * (1 / (1 + y ^ 2 * v)) =
          (z ^ 2 - y ^ 2)⁻¹ * (z ^ 2 * (1 / (1 + z ^ 2 * v)) - y ^ 2 * (1 / (1 + y ^ 2 * v))) := by
      rw [div_mul_div_comm, mul_one_div, mul_one_div, div_sub_div _ _ h₁ h₂, inv_mul_eq_div,
        div_div, div_eq_div_iff (mul_ne_zero h₁ h₂) (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)]
      ring
    exact h₀ w (one_add_mul_pos z w).ne' (one_add_mul_pos y w).ne'
  rw [mem_ofPred, h]
  exact limits.smul_mem _
    (limits.sub_mem (limits.smul_mem _ (resolvent_mem z)) (limits.smul_mem _ (resolvent_mem y)))

theorem mul_mem {f g : C(Icc (0 : ℝ) 1, ℝ)} (hf : f ∈ limits) (hg : g ∈ limits) :
    f * g ∈ limits := by
  have h : f * g ∈ closure (limits : Set C(Icc (0 : ℝ) 1, ℝ)) := by
    refine map_mem_closure₂ continuous_mul hf hg fun a ha b hb ↦ ?_
    induction ha, hb using Submodule.span_induction₂ with
    | mem_mem _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact resolvent_mul_mem x y
    | zero_left => simp [limits.zero_mem]
    | zero_right => simp [limits.zero_mem]
    | add_left _ _ _ _ _ _ h₁ h₂ =>
      simpa only [add_mul, SetLike.mem_coe] using limits.add_mem h₁ h₂
    | add_right _ _ _ _ _ _ h₁ h₂ =>
      simpa only [mul_add, SetLike.mem_coe] using limits.add_mem h₁ h₂
    | smul_left _ _ _ _ _ h =>
      simpa only [smul_mul_assoc, SetLike.mem_coe] using limits.smul_mem _ h
    | smul_right _ _ _ _ _ h =>
      simpa only [mul_smul_comm, SetLike.mem_coe] using limits.smul_mem _ h
  rwa [isClosed_limits.closure_eq] at h

theorem limits_eq_top : limits = ⊤ := by
  have h₁ : (1 : C(Icc (0 : ℝ) 1, ℝ)) ∈ limits := by
    convert resolvent_mem 0
    ext w
    simp [resolvent_apply]
  let A : Subalgebra ℝ C(Icc (0 : ℝ) 1, ℝ) := limits.toSubalgebra h₁ fun _ _ ↦ mul_mem
  have hA : A.SeparatesPoints := by
    intro v w hvw
    refine ⟨_, ⟨resolvent 1, resolvent_mem 1, rfl⟩, fun h ↦ hvw (Subtype.ext ?_)⟩
    have hv := one_add_mul_pos 1 v
    have hw := one_add_mul_pos 1 w
    simp only [resolvent_apply] at h
    rw [div_eq_div_iff hv.ne' hw.ne'] at h
    linarith
  refine (Submodule.eq_top_iff').2 fun f ↦ ?_
  have h := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hA f
  exact isClosed_limits.closure_subset h

/-- For `t > 0` the function `factor t` is on `[0, 1]` a uniform limit of linear combinations of the
functions `factor u` with `u ≥ 1`. -/
theorem exists_approx {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ (s : Finset ℝ) (u c : ℝ → ℝ), (∀ x, 1 ≤ u x) ∧ ∀ w ∈ Icc (0 : ℝ) 1,
      |factor t w - ∑ x ∈ s, c x * factor (u x) w| ≤ ε := by
  have hpos (w : Icc (0 : ℝ) 1) : 0 < 1 + (t ^ 2 - 1) * (w : ℝ) := by
    nlinarith [w.2.1, w.2.2, mul_nonneg (sq_nonneg t) w.2.1, sq_pos_of_pos ht]
  let f : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun w ↦ factor t w,
    continuous_const.div (by fun_prop) fun w ↦ (hpos w).ne'⟩
  have hf : f ∈ limits := limits_eq_top ▸ Submodule.mem_top
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hg
  refine ⟨c.support, fun x ↦ √(1 + x ^ 2), fun x ↦ c x / √(1 + x ^ 2),
    fun x ↦ Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x]), fun w hw ↦ ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist (f := f) ⟨w, hw⟩).trans hfg.le
  rw [Real.dist_eq] at h
  convert h using 3
  rw [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : 0 < 1 + x ^ 2 := by positivity
  have h₁ : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  rw [ContinuousMap.smul_apply, resolvent_apply, factor, Real.sq_sqrt hx.le, add_sub_cancel_left,
    smul_eq_mul, div_mul_div_comm, mul_comm (c x), mul_div_mul_left _ _ h₁, mul_one_div]

end StatMech.IsingChain.ResponseApprox
