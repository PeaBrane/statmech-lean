module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Strong right continuity of spectral cutoffs

If a nested family of closed spaces agrees at a cutoff with the intersection of
all larger spaces, its orthogonal projections converge strongly from the right.
-/
public section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech

/-- Approximate the residual by a vector killed by every sufficiently close projection. -/
theorem tendsto_projection_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : ℝ → Submodule ℂ H) [∀ a, (K a).HasOrthogonalProjection]
    (hm : Monotone K) (a : ℝ) (hi : ∀ x : H, (∀ b > a, x ∈ K b) → x ∈ K a) (x : H) :
    Tendsto (fun b ↦ (K b).starProjection x) (𝓝[>] a) (𝓝 ((K a).starProjection x)) := by
  let L : Set.Ioi a → Submodule ℂ H := fun b ↦ (K b)ᗮ
  have hL : Antitone L := fun _ _ h ↦ Submodule.orthogonal_le (hm h)
  have hle : (iSup L)ᗮ ≤ K a := by
    intro y hy
    apply hi y
    intro b hb
    have h : y ∈ (K b)ᗮᗮ := Submodule.orthogonal_le (le_iSup L ⟨b, hb⟩) hy
    rwa [Submodule.orthogonal_orthogonal] at h
  have hmem : x - (K a).starProjection x ∈ (iSup L).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.orthogonal_le hle (Submodule.sub_starProjection_mem_orthogonal x)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨y, hy, hxy⟩ := hmem ε hε
  obtain ⟨b, hb⟩ := (Submodule.mem_iSup_of_directed L hL.directed_le).mp hy
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds b.property)] with c hc hcb
  have hz : (K c).starProjection y = 0 :=
    (K c).starProjection_apply_eq_zero_iff.mpr (Submodule.orthogonal_le (hm hcb.le) hb)
  have hp : (K c).starProjection ((K a).starProjection x) = (K a).starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (hm (le_of_lt hc) ((K a).starProjection_apply_mem x))
  rw [dist_eq_norm] at hxy ⊢
  simpa only [map_sub, hz, hp, sub_zero] using
    ((K c).norm_starProjection_apply_le _).trans_lt hxy

end StatMech
