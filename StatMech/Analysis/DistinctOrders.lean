module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Monoid

/-! Linear independence from distinct leading orders at a puncture. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech

/-- Distinct integral leading orders with nonzero leading coefficients imply
linear independence as punctured germs, even if some orders are negative. -/
theorem independent_orders {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (m : ι → ℤ) (c : ι → ℂ)
    (hinj : Function.Injective m) (hc : ∀ i, c i ≠ 0)
    (ht : ∀ i, Tendsto (fun z : ℂ ↦ f i z / z ^ m i) (𝓝[≠] 0) (𝓝 (c i))) (a : ι → ℂ)
    (hz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∑ i, a i * f i z = 0) : ∀ i, a i = 0 := by
  classical
  intro k
  by_contra hk
  let s := Finset.univ.filter fun i ↦ a i ≠ 0
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image m hs
  have haj := (Finset.mem_filter.mp hj).2
  -- After dividing by the lowest surviving power, only the term at j has a nonzero limit.
  have hlim (i : ι) : Tendsto (fun z : ℂ ↦ a i * f i z / z ^ m j) (𝓝[≠] 0)
      (𝓝 (if i = j then a i * c i else 0)) := by
    by_cases h : i = j
    · subst i
      simpa only [ite_true, mul_div_assoc] using (ht j).const_mul (a j)
    rw [ite_eq_right h]
    by_cases ha : a i = 0
    · simp [ha]
    have hd : 0 < m i - m j := sub_pos.mpr <| lt_of_le_of_ne
      (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)) (hinj.ne (Ne.symm h))
    have hid : Tendsto id (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hp := hid.zpow₀ (m i - m j) (.inr hd.le)
    rw [zero_zpow _ hd.ne'] at hp
    have hi := ((ht i).mul hp).const_mul (a i)
    rw [mul_zero, mul_zero] at hi
    refine hi.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz'
    have hn : z ≠ 0 := hz'
    rw [id_eq, zpow_sub₀ hn, div_mul_div_cancel₀ (zpow_ne_zero _ hn), mul_div_assoc]
  have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hlim i)
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)] at hsum
  apply (mul_ne_zero haj (hc j))
  refine tendsto_nhds_unique (hsum.congr' ?_) (tendsto_const_nhds (x := (0 : ℂ)))
  filter_upwards [hz] with z h
  simp only [div_eq_mul_inv, ← Finset.sum_mul, h, zero_mul]

end StatMech
