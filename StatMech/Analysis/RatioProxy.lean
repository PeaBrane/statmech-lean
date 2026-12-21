module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Convergence from a family of relative approximations

At each sufficiently fine fixed scale the proxy converges. Its relative error bound tends
to zero as the scale is refined. The cutoff in the inner filter can depend on the scale.
-/

public section
open Filter Topology

namespace StatMech

/-- The observable and the fixed-scale limits converge to the same positive value.
One fixed scale bounds the observable. The resulting liminf then bounds the fixed-scale
limits on both sides, without any prior uniform bound on those limits. -/
theorem tendsto_of_ratio_proxy_filter {ι κ : Type*} {l : Filter ι} [l.NeBot]
    {L : Filter κ} [L.NeBot] {f : ι → ℝ} {g : κ → ι → ℝ} {c δ : κ → ℝ}
    (hd : Tendsto δ L (𝓝 0)) (hc : ∀ᶠ m in L, 0 < c m)
    (hg : ∀ᶠ m in L, Tendsto (g m) l (𝓝 (c m)))
    (he : ∀ᶠ m in L, ∀ᶠ i in l, |f i - g m i| ≤ δ m * g m i) :
    ∃ a : ℝ, 0 < a ∧ Tendsto f l (𝓝 a) ∧ Tendsto c L (𝓝 a) := by
  have hb : ∀ᶠ m in L, ∀ᶠ i in l,
      (1 - δ m) * g m i ≤ f i ∧ f i ≤ (1 + δ m) * g m i := by
    filter_upwards [he] with m hm
    filter_upwards [hm] with i hi
    obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp hi
    rw [one_sub_mul, one_add_mul]
    exact ⟨sub_le_comm.mp hl, sub_le_iff_le_add'.mp hu⟩
  obtain ⟨n, hn, bn⟩ := (hg.and hb).exists
  have hlow : l.IsBoundedUnder (· ≥ ·) f :=
    (hn.const_mul (1 - δ n)).isBoundedUnder_ge.mono_ge (bn.mono fun _ h ↦ h.1)
  have hupp : l.IsBoundedUnder (· ≤ ·) f :=
    (hn.const_mul (1 + δ n)).isBoundedUnder_le.mono_le (bn.mono fun _ h ↦ h.2)
  have hbounds : ∀ᶠ m in L,
      (1 - δ m) * c m ≤ liminf f l ∧ limsup f l ≤ (1 + δ m) * c m := by
    filter_upwards [hg, hb] with m hm bm
    have hlo := hm.const_mul (1 - δ m)
    have hup := hm.const_mul (1 + δ m)
    constructor
    · rw [← hlo.liminf_eq]
      exact liminf_le_liminf (bm.mono fun _ h ↦ h.1) hlo.isBoundedUnder_ge
        hupp.isCobounded_flip
    · rw [← hup.limsup_eq]
      exact limsup_le_limsup (bm.mono fun _ h ↦ h.2) hlow.isCobounded_flip
        hup.isBoundedUnder_le
  have hsub : Tendsto (fun m ↦ 1 - δ m) L (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hd
  have hadd : Tendsto (fun m ↦ 1 + δ m) L (𝓝 1) := by
    simpa using tendsto_const_nhds.add hd
  have hpos := hsub.eventually (lt_mem_nhds zero_lt_one)
  let a := liminf f l
  have hca : Tendsto c L (𝓝 a) := by
    have ha : Tendsto (fun _ : κ ↦ a) L (𝓝 a) := tendsto_const_nhds
    have hlo := ha.div hadd one_ne_zero
    have hup := ha.div hsub one_ne_zero
    rw [div_one] at hlo hup
    refine hlo.squeeze' hup ?_ ?_
    · filter_upwards [hbounds, hadd.eventually (lt_mem_nhds zero_lt_one)] with m hm hp
      exact (div_le_iff₀' hp).mpr ((liminf_le_limsup hupp hlow).trans hm.2)
    · filter_upwards [hbounds, hpos] with m hm hp
      exact (le_div_iff₀' hp).mpr hm.1
  obtain ⟨m, ⟨hm, hp⟩, hcm⟩ := ((hbounds.and hpos).and hc).exists
  refine ⟨a, (mul_pos hp hcm).trans_le hm.1, ?_, hca⟩
  apply tendsto_of_le_liminf_of_limsup_le le_rfl _ hupp hlow
  simpa using ge_of_tendsto (hadd.mul hca) (hbounds.mono fun _ h ↦ h.2)

/-- Relative approximations along a sequence of scales, with a separate inner limit
at each sufficiently large index. -/
theorem tendsto_of_ratio_proxy {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → ℝ} {g : ℕ → ι → ℝ} {c δ : ℕ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) (hc : ∀ᶠ m in atTop, 0 < c m)
    (hg : ∀ᶠ m in atTop, Tendsto (g m) l (𝓝 (c m)))
    (he : ∀ᶠ m in atTop, ∀ᶠ i in l, |f i - g m i| ≤ δ m * g m i) :
    ∃ a : ℝ, 0 < a ∧ Tendsto f l (𝓝 a) ∧ Tendsto c atTop (𝓝 a) :=
  tendsto_of_ratio_proxy_filter hd hc hg he

end StatMech
