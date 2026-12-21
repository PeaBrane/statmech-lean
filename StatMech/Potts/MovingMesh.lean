module

public import StatMech.Potts.ArmNormalization
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Moving marked sites and uniform limits on separated tuples

The square mesh uses the lower-left corner of each cell. The marks may move across cell
boundaries while the mesh is refined. We pass from the moving-site limit in `ArmInput` to
uniform convergence of infinite-volume moments on every compact set of distinct tuples,
both in the paper's field units and in the exact unit-pair convention.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState

/-- A continuous pointwise limit already gives the fixed-pair oscillation condition.
The mesh cutoff here may depend on both observations. -/
theorem MeshLimit.meshBounds {B : ℕ → Correlations} {F : Correlations} (h : MeshLimit B F)
    (hc : ContinuousSpins F) : MeshBounds B := by
  have ht (p : Observation) : Tendsto (fun k ↦ observe (B k) p) atTop (𝓝 (observe F p)) :=
    h p.2.1 _ p.2.2.property
  have ho : Continuous (observe F) :=
    continuous_sigma_iff.mpr fun _ ↦ continuous_prod_of_discrete_left.mpr fun s ↦
      continuousOn_iff_continuous_domRestrict.mp (hc s)
  constructor
  · intro p
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (ht p)).exists_norm_le
    exact ⟨C, fun k ↦ hC _ (Set.mem_range_self k)⟩
  intro p ε hε
  filter_upwards [Metric.tendsto_nhds.mp (ho.tendsto p) ε hε] with q hq
  exact ((ht q).dist (ht p)).eventually (gt_mem_nhds hq)

namespace SquareBox
open SpinExhaustion

variable {n : ℕ}

private theorem isOpen_separated : IsOpen {x : Fin n → ℂ | Function.Injective x} := by
  refine isOpen_iff_mem_nhds.mpr fun x (hx : Function.Injective x) ↦ ?_
  suffices ∀ᶠ y in 𝓝 x, ∀ i j, y i = y j → i = j from
    this.mono fun _ hy _ _ he ↦ hy _ _ he
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ ↦ hij
  have ht := ((continuous_apply i).sub (continuous_apply j)).tendsto x
  filter_upwards [ht.eventually_ne (sub_ne_zero.mpr (hx.ne hij))] with y hy he
  exact (hy (sub_eq_zero.mpr he)).elim

/-- Testing every moving tuple and cofinal mesh sequence is equivalent to continuity of the
limit and uniform convergence on separated compacts. The mesh functions may jump. -/
theorem moving_iff_uniform_on_compacts (B : ℕ → (Fin n → ℂ) → ℂ) (f : (Fin n → ℂ) → ℂ) :
    (∀ x, Function.Injective x → ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∀ y : ℕ → Fin n → ℂ, Tendsto y atTop (𝓝 x) →
        Tendsto (fun j ↦ B (k j) (y j)) atTop (𝓝 (f x))) ↔
    ContinuousOn f {x | Function.Injective x} ∧
      ∀ K, K ⊆ {x | Function.Injective x} → IsCompact K → TendstoUniformlyOn B f atTop K := by
  have ho := isOpen_separated (n := n)
  rw [← tendstoLocallyUniformlyOn_iff_forall_isCompact ho,
    ho.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  constructor
  · intro h
    have ht (x : Fin n → ℂ) (hx : Function.Injective x) :
        Tendsto (fun u : ℕ × (Fin n → ℂ) ↦ B u.1 u.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
      tendsto_iff_seq_tendsto.mpr fun _ hu ↦ h x hx _ hu.fst _ hu.snd
    -- First fix a nearby tuple, then pass to its own pointwise limit.
    have hf : ContinuousOn f {x | Function.Injective x} := by
      refine ho.continuousOn_iff.mpr fun x hx ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hb := Metric.tendsto_nhds.mp (ht x hx) _ (half_pos hε)
      filter_upwards [ho.mem_nhds hx, (eventually_swap_iff.mp hb).curry] with y hy he
      have hy' := h y hy id tendsto_id (fun _ ↦ y) tendsto_const_nhds
      exact lt_of_le_of_lt (le_of_tendsto (hy'.dist tendsto_const_nhds)
        (he.mono fun _ hi ↦ hi.le)) (half_lt_self hε)
    refine ⟨hf, fun x hx ↦ ?_⟩
    have hl := (hf.continuousAt (ho.mem_nhds hx)).tendsto.comp
      (tendsto_snd (f := atTop (α := ℕ)))
    exact (hl.prodMk_nhds (ht x hx)).mono_right (nhds_le_uniformity _)
  rintro ⟨hf, h⟩ x hx k hk y hy
  exact ((hf.continuousAt (ho.mem_nhds hx)).tendsto.comp hy).congr_uniformity
    ((h x hx).comp (hk.prodMk hy))

private theorem moving_floor {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {u : ℕ → ℝ} {x : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun j ↦ (⌊(k j + 1 : ℝ) * u j⌋ : ℝ) / (k j + 1 : ℝ)) atTop (𝓝 x) := by
  have hl := hu.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun j ↦ ?_) (fun j ↦ ?_)
  · simp only [Function.comp_apply]
    rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith [Int.lt_floor_add_one ((k j + 1 : ℝ) * u j)]
  · rw [div_le_iff₀ (by positivity), mul_comm (u j)]
    exact Int.floor_le _

/-- Rounding preserves limits even when the marked tuple changes at every step. -/
theorem moving_snap {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {y : ℕ → Fin n → ℂ} {x : Fin n → ℂ} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun j ↦ squareSnap (k j) ∘ y j) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hi := tendsto_pi_nhds.mp hy i
  have hr := moving_floor hk ((Complex.continuous_re.tendsto _).comp hi)
  have hm := moving_floor hk ((Complex.continuous_im.tendsto _).comp hi)
  simpa only [Function.comp_apply, squareSnap, squarePoint, Complex.re_add_im] using
    hr.ofReal.add (hm.ofReal.mul_const Complex.I)

/-- A single mesh cutoff prevents collisions of rounded marks throughout the compact. -/
theorem separated_snap_on_compact {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hsep : K ⊆ {x | Function.Injective x}) :
    ∀ᶠ k in atTop, ∀ x ∈ K, Function.Injective (squareSnap k ∘ x) := by
  by_contra h
  have bad (j : ℕ) : ∃ k ≥ j, ∃ y ∈ K, ¬Function.Injective (squareSnap k ∘ y) := by
    by_contra! hn
    exact h (eventually_atTop.mpr ⟨j, hn⟩)
  choose k hk y hy hbad using bad
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hK.tendsto_subseq hy
  have hs := moving_snap (ht.comp hφ.tendsto_atTop) hlim
  obtain ⟨j, hj⟩ := (hs.eventually (isOpen_separated.mem_nhds (hsep hx))).exists
  exact hbad (φ j) hj

variable {a : ℕ → ℝ} {ha : ∀ k, 0 < a k} {s : Fin n → Bool} {f : (Fin n → ℂ) → ℂ}

/-- The fixed-mesh infinite-volume moment depends only on the cells of the marked points. -/
theorem volume_snap (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (k : ℕ) (s : Fin n → Bool)
    (x : Fin n → ℂ) :
    volumeLimit (mesh a ha k) n s (squareSnap k ∘ x) = volumeLimit (mesh a ha k) n s x := by
  apply congrArg (limUnder atTop)
  funext r
  have hs : site k r ∘ (squareSnap k ∘ x) = site k r ∘ x := funext fun i ↦ site_snap k r (x i)
  simp only [SpinMesh.moment, mesh, hs]

/-- For the square-lattice volume limits, the moving tests can be restricted to actual
lattice sites. No separation is required until the limiting tuple. -/
theorem lattice_iff_uniform_on_compacts (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (s : Fin n → Bool)
    (f : (Fin n → ℂ) → ℂ) :
    (∀ x, Function.Injective x → ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∀ p : ℕ → Fin n → ℤ × ℤ, Tendsto (fun j ↦ squarePoint (k j) ∘ p j) atTop (𝓝 x) →
        Tendsto (fun j ↦ volumeLimit (mesh a ha (k j)) n s (squarePoint (k j) ∘ p j))
          atTop (𝓝 (f x))) ↔
    ContinuousOn f {x | Function.Injective x} ∧
      ∀ K, K ⊆ {x | Function.Injective x} → IsCompact K →
        TendstoUniformlyOn (fun k ↦ volumeLimit (mesh a ha k) n s) f atTop K := by
  rw [← moving_iff_uniform_on_compacts]
  constructor
  · intro h x hx k hk y hy
    have ht := h x hx k hk (fun j ↦ cell (k j) ∘ y j) (moving_snap hk hy)
    exact ht.congr' (Eventually.of_forall fun j ↦ volume_snap a ha (k j) s (y j))
  exact fun h x hx k hk _ hp ↦ h x hx k hk _ hp

/-- A single bound covers every mesh, including the initial meshes on which sites may
coincide. For these meshes use the finite-volume probability bound before taking the limit. -/
theorem bound_on_compact {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hu : TendstoUniformlyOn (fun k ↦ volumeLimit (mesh a ha k) n s) f atTop K) :
    ∃ C : ℝ, ∀ k, ∀ x ∈ K, ‖volumeLimit (mesh a ha k) n s x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos)
  obtain ⟨D, hD⟩ := ((Set.finite_Iio N).image (fun k ↦ a k ^ n)).bddAbove
  refine ⟨max (C + 1) D, fun k x hx ↦ ?_⟩
  rcases le_or_gt N k with hk | hk
  · have he := hN k hk x hx
    rw [dist_comm] at he
    exact le_max_of_le_left ((norm_le_norm_add_const_of_dist_le he.le).trans
      (add_le_add_left (hC x hx) _))
  apply le_max_of_le_right
  apply le_trans _ (hD ⟨k, hk, rfl⟩)
  apply le_of_tendsto' ((nested a ha k).tendsto s x).norm
  intro r
  have hm := (mesh a ha k r).moment_re_le s x
  rw [SpinMesh.moment_eq, Complex.ofReal_re] at hm
  rw [SpinMesh.moment_eq, Complex.norm_real, Real.norm_of_nonneg
    ((mesh a ha k r).event_nonneg _ _)]
  exact hm

/-- Asymptotic equicontinuity with one mesh cutoff for *all* nearby pairs in the compact.
In particular, jumps caused by cell boundaries vanish uniformly there. -/
theorem oscillation_on_compact {B : ℕ → (Fin n → ℂ) → ℂ} {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hu : TendstoUniformlyOn B f atTop K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ k in atTop, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (B k x) (B k y) < ε := by
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf) _ hp
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hp] with k hk x hx y hy hxy
  have h₁ := hk x hx
  rw [dist_comm] at h₁
  exact lt_of_le_of_lt (dist_triangle4 (B k x) (f x) (f y) (B k y))
    (by linarith [hk y hy, hd x hx y hy hxy])

namespace ArmInput

variable (A : ArmInput)

/-- Uniform convergence in the paper's one-arm units on every separated compact. -/
theorem uniform_on_compact (s : Fin n → Bool) (K : Set (Fin n → ℂ)) (hK : IsCompact K)
    (hsep : K ⊆ {x | Function.Injective x}) :
    TendstoUniformlyOn (fun k ↦ volumeLimit (mesh A.paperScale A.paperScale_pos k) n s)
      (A.F n s) atTop K := by
  refine ((lattice_iff_uniform_on_compacts _ _ s (A.F n s)).mp ?_).2 K hsep hK
  intro x hx k hk p hp
  rw [A.F_eq]
  refine ((A.point s x hx k hk p hp).const_smul _).congr' (Eventually.of_forall fun j ↦ ?_)
  dsimp only
  rw [volume_scale A.paperScale A.paperScale_pos, smul_smul, ← mul_pow, paperScale, mul_inv]

/-- The exact unit-pair convention has the same uniform limit. -/
theorem normalized_uniform_on_compact (s : Fin n → Bool) (K : Set (Fin n → ℂ))
    (hK : IsCompact K) (hsep : K ⊆ {x | Function.Injective x}) :
    TendstoUniformlyOn (fun k ↦ volumeLimit (normalized k) n s) (A.F n s) atTop K :=
  ((lattice_iff_uniform_on_compacts unitScale unitScale_pos s (A.F n s)).mp
    (A.normalized_point s)).2 K hsep hK

/-- The paper's mesh limit allows moving continuum marks before rounding. -/
theorem moving (s : Fin n → Bool) (x : Fin n → ℂ) (hx : Function.Injective x)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (y : ℕ → Fin n → ℂ) (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun j ↦ volumeLimit (mesh A.paperScale A.paperScale_pos (k j)) n s (y j))
      atTop (𝓝 (A.F n s x)) :=
  (moving_iff_uniform_on_compacts _ _).mpr
    ⟨A.continuous s, fun K hs hc ↦ A.uniform_on_compact s K hc hs⟩ x hx k hk y hy

include A in
/-- The fixed-pair estimates used in the separate compactness criterion. -/
theorem normalized_meshBounds : MeshBounds (fun k ↦ volumeLimit (normalized k)) :=
  MeshLimit.meshBounds A.limit.mesh A.continuous

end ArmInput
end SquareBox
end StatMech.ThreeState
