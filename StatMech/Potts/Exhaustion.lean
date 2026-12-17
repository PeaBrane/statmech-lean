module

public import StatMech.Potts.SpinScaling

/-!
# One finite-volume sequence for all separated spin correlations

The first index of a mesh family refines the lattice. The second exhausts space
at that fixed mesh. Only finitely many rounded locations in a growing window
need to be tested at each mesh. The window gives no bound on the size of the
continuum set mapped to one site.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState

variable {M : ℕ → ℕ → SpinMesh} {G : ℕ → Correlations} {F : Correlations}

/-- Discretization in finite windows. Each rounded site is represented by its
location in the plane. Once a volume contains the window, marking a point or
its representative gives the same vertex. Outside the window the site map is free. -/
structure SpinExhaustion (M : ℕ → ℕ → SpinMesh) where
  snap : ℕ → ℂ → ℂ
  window : ℕ → Finset ℂ
  covers : ∀ z, ∀ᶠ k in atTop, snap k z ∈ window k
  stable : ∀ k, ∀ᶠ r in atTop, ∀ z, snap k z ∈ window k →
    (M k r).site (snap k z) = (M k r).site z

/-- Pointwise limits of normalized moments. The inner limit need only exist
at sufficiently fine meshes for the specified separated tuple. -/
structure IteratedSpinLimit (M : ℕ → ℕ → SpinMesh) (G : ℕ → Correlations)
    (F : Correlations) : Prop where
  volume : ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    ∀ᶠ k in atTop, Tendsto (fun r ↦ (M k r).moment n s x) atTop (𝓝 (G k n s x))
  mesh : ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    Tendsto (fun k ↦ G k n s x) atTop (𝓝 (F n s x))

namespace SpinExhaustion

/-- Embed the integer lattice into the plane at mesh `1 / (k + 1)`. -/
def squarePoint (k : ℕ) (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℝ) / (k + 1 : ℝ) : ℝ) + ((p.2 : ℝ) / (k + 1 : ℝ) : ℝ) * Complex.I

/-- Lower left corner of the lattice cell of side `1 / (k + 1)` containing the point. -/
def squareSnap (k : ℕ) (z : ℂ) : ℂ :=
  squarePoint k (⌊(k + 1 : ℝ) * z.re⌋, ⌊(k + 1 : ℝ) * z.im⌋)

private theorem round_tendsto (t : ℝ) :
    Tendsto (fun k : ℕ ↦ (⌊(k + 1 : ℝ) * t⌋ : ℝ) / (k + 1 : ℝ)) atTop (𝓝 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun k : ℕ ↦ t - 1 / (k + 1 : ℝ)) atTop (𝓝 t) by
      simpa using (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith [Int.lt_floor_add_one ((k + 1 : ℝ) * t)]
  · rw [div_le_iff₀ (by positivity), mul_comm t]
    exact Int.floor_le _

/-- This choice gives lattice approximants of every prescribed point. -/
theorem squareSnap_tendsto (z : ℂ) : Tendsto (fun k ↦ squareSnap k z) atTop (𝓝 z) := by
  simpa only [squareSnap, squarePoint, Complex.re_add_im] using
    (round_tendsto z.re).ofReal.add ((round_tendsto z.im).ofReal.mul_const Complex.I)

/-- Distinct points in each fixed finite tuple eventually occupy distinct cells. -/
theorem squareSnap_injective {n : ℕ} {x : Fin n → ℂ} (hx : Function.Injective x) :
    ∀ᶠ k in atTop, Function.Injective (squareSnap k ∘ x) := by
  suffices ∀ᶠ k in atTop, ∀ i j, squareSnap k (x i) = squareSnap k (x j) → i = j from
    this.mono fun _ hk _ _ he ↦ hk _ _ he
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ ↦ hij
  have ht := (squareSnap_tendsto (x i)).sub (squareSnap_tendsto (x j))
  filter_upwards [ht.eventually_ne (sub_ne_zero.mpr (hx.ne hij))] with k hk he
  exact (hk (sub_eq_zero.mpr he)).elim

/-- A window of physical radius `k + 1` in the square lattice of mesh `1 / (k + 1)`. -/
def squareWindow (k : ℕ) : Finset ℂ := by
  classical
  let m := (k + 1 : ℤ) ^ 2
  exact (Finset.Icc (-m) m ×ˢ Finset.Icc (-m) m).image (squarePoint k)

private theorem floor_mem (t : ℝ) (k : ℕ) (ht : |t| ≤ (k : ℝ)) :
    ⌊(k + 1 : ℝ) * t⌋ ∈ Finset.Icc (-((k + 1 : ℤ) ^ 2)) ((k + 1 : ℤ) ^ 2) := by
  have h : |(k + 1 : ℝ) * t| ≤ (k + 1 : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (k + 1 : ℝ)), sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Finset.mem_Icc, Int.le_floor, ← Int.cast_le (R := ℝ)]
  push_cast
  exact ⟨(abs_le.mp h).1, (Int.floor_le _).trans (abs_le.mp h).2⟩

/-- For square rounding, only agreement of the actual site map with the
rounded representatives inside each sufficiently large volume remains. -/
def square (h : ∀ k, ∀ᶠ r in atTop, ∀ z, squareSnap k z ∈ squareWindow k →
    (M k r).site (squareSnap k z) = (M k r).site z) : SpinExhaustion M where
  snap := squareSnap
  window := squareWindow
  stable := h
  covers z := by
    classical
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z‖)] with k hk
    exact Finset.mem_image.mpr ⟨_, Finset.mem_product.mpr
      ⟨floor_mem _ _ ((Complex.abs_re_le_norm z).trans hk),
        floor_mem _ _ ((Complex.abs_im_le_norm z).trans hk)⟩, rfl⟩

variable (W : SpinExhaustion M)

/-- For a fixed mesh, approximate every convergent word through the mesh index.
No condition is imposed on a word without a volume limit. -/
private theorem finite_tests (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ n ∈ Finset.range (k + 1), ∀ (s : Fin n → Bool) (u : Fin n → W.window k)
      (y : ℂ), Tendsto (fun j ↦ (M k j).moment n s (fun i ↦ u i)) atTop (𝓝 y) →
        dist y ((M k r).moment n s (fun i ↦ u i)) < ε := by
  apply (eventually_all_finset _).mpr
  intro n _
  refine eventually_all.mpr fun s ↦ eventually_all.mpr fun u ↦ ?_
  let f := fun j ↦ (M k j).moment n s (fun i ↦ u i)
  by_cases h : ∃ y, Tendsto f atTop (𝓝 y)
  · obtain ⟨y, hy⟩ := h
    filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with r hr z hz
    rw [tendsto_nhds_unique hz hy, dist_comm]
    exact hr
  exact Eventually.of_forall fun _ y hy ↦ (h ⟨y, hy⟩).elim

/-- Finite tests control every tuple in the window because the site map,
and hence the entire normalized moment, agrees after rounding. -/
theorem window_estimate (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ n ≤ k, ∀ (s : Fin n → Bool) (x : Fin n → ℂ) (y : ℂ),
      (∀ i, W.snap k (x i) ∈ W.window k) →
      Tendsto (fun j ↦ (M k j).moment n s x) atTop (𝓝 y) →
      dist y ((M k r).moment n s x) < ε := by
  filter_upwards [W.stable k, W.finite_tests k hε] with r hr ht n hn s x y hx hy
  let u : Fin n → W.window k := fun i ↦ ⟨W.snap k (x i), hx i⟩
  have he (j : ℕ) (hj : ∀ z, W.snap k z ∈ W.window k →
      (M k j).site (W.snap k z) = (M k j).site z) :
      (M k j).moment n s x = (M k j).moment n s (fun i ↦ u i) := by
    have hs : (M k j).site ∘ x = (M k j).site ∘ (fun i ↦ (u i : ℂ)) :=
      funext fun i ↦ (hj _ (hx i)).symm
    rw [SpinMesh.moment, SpinMesh.moment, hs]
  rw [he r hr]
  exact ht n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) s u y
    (hy.congr' ((W.stable k).mono he))

include W in
/-- A single growing volume threshold works for all separated configurations,
all orders and every subsequent choice of larger volumes. -/
theorem threshold (h : IteratedSpinLimit M G F) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧
      ∀ r : ℕ → ℕ, (∀ᶠ k in atTop, R k ≤ r k) → SpinLimit (fun k ↦ M k (r k)) F := by
  have he (k : ℕ) := eventually_atTop.mp
    ((eventually_ge_atTop k).and (W.window_estimate k (ε := 1 / (k + 1 : ℝ)) (by positivity)))
  choose R hR using he
  refine ⟨R, tendsto_atTop_mono (fun k ↦ (hR k _ le_rfl).1) tendsto_id, ?_⟩
  intro r hr n s x hx
  apply (h.mesh s x hx).congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [hr, eventually_ge_atTop n, h.volume s x hx,
    eventually_all.mpr (fun i ↦ W.covers (x i))] with k hk hn hy hw
  exact ((hR k _ hk).2 n hn s x _ hw hy).le

end SpinExhaustion

/-- The normalized opposite-charge spin limit is the FK connection limit. -/
theorem SpinLimit.pairScaling_of_two {L : ℕ → SpinMesh} (h : SpinLimit L F)
    (h₂ : ∀ x y : ℂ, x ≠ y → F 2 ![true,false] ![x,y] = ↑(‖x - y‖ ^ ((-4 : ℝ) / 15))) :
    PairScaling L := by
  intro x y hxy
  have hp := h.balanced ![true,false] (Matrix.injective_pair_iff_ne.mpr hxy)
  have hs : (![true,false] : Fin 2 → Bool) 0 ≠ ![true,false] 1 := by decide
  simp only [fun k ↦ (L k).pair _ ![x,y] hs, h₂ x y hxy, Complex.ofReal_re] at hp
  exact hp

/-- In particular the two-point convention of the spin hierarchy suffices. -/
theorem SpinLimit.pairScaling {L : ℕ → SpinMesh} (h : SpinLimit L F) (hb : SpinBase F) :
    PairScaling L := by
  apply h.pairScaling_of_two
  intro x y hxy
  rw [hb.two _ _ (Matrix.injective_pair_iff_ne.mpr hxy)]
  simp

/-- One diagonal witnesses both the full spin hierarchy and its FK pair scaling. -/
theorem SpinExhaustion.diagonal (W : SpinExhaustion M) (h : IteratedSpinLimit M G F)
    (hb : SpinBase F) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ SpinLimit (fun k ↦ M k (r k)) F ∧
      PairScaling (fun k ↦ M k (r k)) := by
  obtain ⟨R, hR, ht⟩ := W.threshold h
  have hl : SpinLimit (fun k ↦ M k (R k)) F := ht R (Eventually.of_forall fun _ ↦ le_rfl)
  exact ⟨R, hR, hl, hl.pairScaling hb⟩

end StatMech.ThreeState
