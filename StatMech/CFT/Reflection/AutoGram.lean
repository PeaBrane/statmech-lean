module

public import StatMech.CFT.Reflection.RatioGram
public import StatMech.CFT.Reflection.Substitution
public import StatMech.CFT.Reflection.RatioMaps

/-!
# Disk automorphisms preserve the pair Gram kernel

Small common translations avoid the origin in both charts. Passing to the
limit extends the reflected cross-ratio calculation to every distinct pair.
-/
public section
open Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace StatMech.ThreeState.OS
open ThermalPair

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {W : ℂ → ℂ → H}

/-- The translated pairs converge after substitution. Away from the limiting
parameter, both reflected images are eventually finite. -/
theorem unitPair_perturb {F : Correlations} (R : PairSpace F W K) {f : ℂ → ℂ}
    (hc : ∀ z, ‖z‖ < 1 → ContinuousAt f z)
    (hg : ∀ {x y : ℂ}, Good x y → Good (f x) (f y)) {x y : ℂ} (h : Good x y) :
    Tendsto (fun t ↦ unitPair W (f (x+t)) (f (y+t))) (𝓝[≠] (0 : ℂ))
      (𝓝 (unitPair W (f x) (f y))) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), Interior (f (x+t)) (f (y+t)) := by
  have ht (z : ℂ) (hz : ‖z‖ < 1) :
      Tendsto (fun t ↦ f (z+t)) (𝓝[≠] (0 : ℂ)) (𝓝 (f z)) := by
    apply (hc z hz).tendsto.comp (f := fun t ↦ z+t)
    simpa using ((tendsto_id (x := 𝓝 (0 : ℂ))).mono_left nhdsWithin_le_nhds).const_add z
  have hn (z : ℂ) (hz : ‖z‖ < 1) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f (z+t) ≠ 0 := by
    by_cases hf : f z = 0
    · filter_upwards [PairSpace.perturb z hz, self_mem_nhdsWithin] with t hzt ht'
      rw [← hf]
      exact (hg ⟨hzt.1, hz, add_ne_left.mpr ht'⟩).2.2
    exact (ht z hz).eventually_ne hf
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Good (f (x+t)) (f (y+t)) := by
    filter_upwards [PairSpace.perturb x h.1, PairSpace.perturb y h.2.1] with t hx hy
    exact hg ⟨hx.1, hy.1, (add_left_inj t).ne.mpr h.2.2⟩
  refine ⟨unitPair_tendsto R (ht x h.1) (ht y h.2.1) (hg h) hp, ?_⟩
  filter_upwards [hp, hn x h.1, hn y h.2.1] with t ht' hx hy
  exact ⟨ht'.1, ht'.2.1, ht'.2.2, hx, hy⟩

variable (I : SquareBox.ArmInput) (R : PairSpace I.F W K)
include R

private theorem map_inner {f : ℂ → ℂ} (hc : ∀ z, ‖z‖ < 1 → ContinuousAt f z)
    (hg : ∀ {x y : ℂ}, Good x y → Good (f x) (f y))
    (he : ∀ {x y u v : ℂ}, Good x y → Good u v →
      diskRatio (f x) (f y) (f u) (f v) = diskRatio x y u v)
    (x y u v : ℂ) (h : Good x y) (k : Good u v) :
    ⟪unitPair W (f x) (f y), unitPair W (f u) (f v)⟫_ℂ =
      ⟪unitPair W x y, unitPair W u v⟫_ℂ := by
  obtain ⟨hx, hx'⟩ := unitPair_perturb R hc hg h
  obtain ⟨hu, hu'⟩ := unitPair_perturb R hc hg k
  obtain ⟨hy, hy'⟩ := unitPair_perturb R (f := id) (fun _ _ ↦ continuousAt_id) (fun p ↦ p) h
  obtain ⟨hv, hv'⟩ := unitPair_perturb R (f := id) (fun _ _ ↦ continuousAt_id) (fun p ↦ p) k
  refine tendsto_nhds_unique_of_eventuallyEq (hx.inner hu) (hy.inner hv) ?_
  filter_upwards [hx', hu', hy', hv'] with t ha hb hd he'
  exact unitPair_inner_eq I R ha hb hd he'
    (he ⟨hd.left, hd.right, hd.ne⟩ ⟨he'.left, he'.right, he'.ne⟩)

/-- Centering a disk by a Möbius transformation preserves the pair Gram form. -/
theorem turn_inner {a : ℂ} (ha : ‖a‖ < 1) (x y u v : ℂ) (h : Good x y) (k : Good u v) :
    ⟪unitPair W (turn a x) (turn a y), unitPair W (turn a u) (turn a v)⟫_ℂ =
      ⟪unitPair W x y, unitPair W u v⟫_ℂ := by
  refine map_inner I R (f := turn a) ?_ (fun p ↦ p.turn_pair ha)
    (fun p q ↦ diskRatio_turn ha p.1 p.2.1 q.1 q.2.1) x y u v h k
  intro z hz
  exact (continuousAt_const.add continuousAt_id).div
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (turn_den ha hz)

/-- A common rotation preserves the pair Gram form. -/
theorem rot_inner {s : ℂ} (hs : ‖s‖ = 1) (x y u v : ℂ) (h : Good x y) (k : Good u v) :
    ⟪unitPair W (s*x) (s*y), unitPair W (s*u) (s*v)⟫_ℂ =
      ⟪unitPair W x y, unitPair W u v⟫_ℂ := by
  have hs' : s ≠ 0 := norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)
  exact map_inner I R (f := fun z ↦ s*z) (fun _ _ ↦ continuousAt_const.mul continuousAt_id)
    (fun p ↦ p.mul hs' hs.le) (fun _ _ ↦ diskRatio_rot hs _ _ _ _) x y u v h k

end StatMech.ThreeState.OS
