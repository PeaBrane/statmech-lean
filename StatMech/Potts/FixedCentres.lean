module

public import StatMech.Potts.BallScaling
public import StatMech.Potts.MovingMesh
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Moving FK balls from convergence at fixed centres

The radius comparison of T6 §4.3, applied to the ball event of Lemma 2Q(b).
At each fixed continuum tuple, convergence at the lower-left lattice approximants
is needed only on a dense set of radii. At a continuity radius we can then move
both the lattice marks and the radii. The mesh cutoff may depend on the two
comparison radii, chosen before taking the mesh limit.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState.SquareBox
open SpinExhaustion

variable {n : ℕ}

/-- Convert the lattice comparison to distances in the rescaled plane. -/
theorem ballHit_le_of_scaled_dist {k : ℕ} (B : Setoid (Fin n)) {p q : Fin n → ℤ × ℤ}
    {r s : Fin n → ℝ}
    (h : ∀ i, r i + dist (squarePoint k (p i)) (squarePoint k (q i)) ≤ s i) :
    ballHit k B p r ≤ ballHit k B q s := by
  have hk : 0 < (k + 1 : ℝ) := by positivity
  have scale (z : ℤ × ℤ) : squarePoint 0 z = (k + 1 : ℝ) • squarePoint k z := by
    apply Complex.ext <;>
      simp only [squarePoint, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, add_zero, zero_add, Nat.cast_zero, div_one,
        mul_div_cancel₀ _ hk.ne']
  apply ballHit_le_of_dist
  intro i
  rw [scale, scale, dist_smul₀, Real.norm_of_nonneg hk.le, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h i) hk.le

namespace BallData

variable {D : BallData} {B : Setoid (Fin n)} {x : Fin n → ℂ} {r : Fin n → ℝ}

/-- The mesh limit at one radius vector with just one choice of lattice marks. -/
def FixedCentreLimit (D : BallData) (B : Setoid (Fin n)) (x : Fin n → ℂ) (r : Fin n → ℝ) : Prop :=
  Tendsto (fun k ↦ ballHit k B (cell k ∘ x) r) atTop (𝓝 (D.hits B x r))

-- A nearby convergence radius can be chosen strictly on the desired side in *every*
-- coordinate. Strict order on the function space alone would not ensure this.
private theorem exists_nearby {S : Set (Fin n → ℝ)} (hd : ∀ᶠ u in 𝓝 r, u ∈ closure S)
    (U : Fin n → Set ℝ) (ho : ∀ i, IsOpen (U i)) (hr : ∀ i, r i ∈ closure (U i))
    {P : (Fin n → ℝ) → Prop} (hp : ∀ᶠ u in 𝓝 r, P u) :
    ∃ u ∈ S, (∀ i, u i ∈ U i) ∧ P u := by
  have hU : IsOpen (Set.pi Set.univ U) := isOpen_set_pi Set.finite_univ fun i _ ↦ ho i
  have h : r ∈ closure (Set.pi Set.univ U) := mem_closure_pi.mpr fun i _ ↦ hr i
  obtain ⟨u, hu, hdu, hpu⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (hd.and hp.eventually_nhds)).exists
  have hv : u ∈ closure (Set.pi Set.univ U ∩ S) := hU.inter_closure ⟨hu, hdu⟩
  obtain ⟨v, ⟨hvU, hvS⟩, hpv⟩ := ((mem_closure_iff_frequently.mp hv).and_eventually hpu).exists
  exact ⟨v, hvS, fun i ↦ hvU i (Set.mem_univ _), hpv⟩

/-- At a continuity radius, locally dense fixed-centre limits suffice for a joint
limit in the mesh, all lattice marks and the whole vector of radii. -/
theorem tendsto_ballHit_of_fixedCentres {α : Type*} {l : Filter α} {t : α → Marks n}
    {s : α → Fin n → ℝ} (ht : Tendsto t l (approaching x)) (hs : Tendsto s l (𝓝 r))
    (hc : ContinuousAt (D.hits B x) r)
    (hd : ∀ᶠ u in 𝓝 r, u ∈ closure {v | D.FixedCentreLimit B x v}) :
    Tendsto (fun a ↦ ballHit (t a).1 B (t a).2 (s a)) l (𝓝 (D.hits B x r)) := by
  have hk : Tendsto (fun a ↦ (t a).1) l atTop :=
    tendsto_comap_iff.mp (tendsto_inf.mp ht).1
  have hx : Tendsto (fun a ↦ squarePoint (t a).1 ∘ (t a).2) l (𝓝 x) :=
    tendsto_comap_iff.mp (tendsto_inf.mp ht).2
  have hdist (i : Fin n) : Tendsto (fun a ↦ dist (squarePoint (t a).1 (cell (t a).1 (x i)))
      (squarePoint (t a).1 ((t a).2 i))) l (𝓝 0) := by
    have h := ((squareSnap_tendsto (x i)).comp hk).dist (hx.apply_nhds i)
    rw [dist_self] at h
    exact h
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨u, hu, hlt, hbu⟩ := exists_nearby hd (fun i ↦ Set.Iio (r i))
      (fun _ ↦ isOpen_Iio) (fun i ↦ by simp [closure_Iio]) (hc.eventually (lt_mem_nhds hb))
    have hi : ∀ᶠ a in l, ∀ i, u i + dist (squarePoint (t a).1 (cell (t a).1 (x i)))
        (squarePoint (t a).1 ((t a).2 i)) ≤ s a i := by
      refine eventually_all.mpr fun i ↦ ?_
      exact (((hdist i).const_add (u i)).eventually_lt (hs.apply_nhds i)
        (by rw [add_zero]; exact hlt i)).mono fun _ h ↦ h.le
    filter_upwards [((show D.FixedCentreLimit B x u from hu).comp hk).eventually
      (lt_mem_nhds hbu), hi] with a ha hie
    exact ha.trans_le (ballHit_le_of_scaled_dist B hie)
  intro b hb
  obtain ⟨u, hu, hgt, hub⟩ := exists_nearby hd (fun i ↦ Set.Ioi (r i))
    (fun _ ↦ isOpen_Ioi) (fun i ↦ by simp [closure_Ioi]) (hc.eventually (gt_mem_nhds hb))
  have hi : ∀ᶠ a in l, ∀ i, s a i + dist (squarePoint (t a).1 ((t a).2 i))
      (squarePoint (t a).1 (cell (t a).1 (x i))) ≤ u i := by
    refine eventually_all.mpr fun i ↦ ?_
    have h := (hs.apply_nhds i).add (hdist i)
    rw [add_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (show r i < u i from hgt i))] with a ha
    rw [dist_comm]
    exact ha.le
  filter_upwards [((show D.FixedCentreLimit B x u from hu).comp hk).eventually
    (gt_mem_nhds hub), hi] with a ha hie
  exact (ballHit_le_of_scaled_dist B hie).trans_lt ha

/-- T6 §4.3 on a compact family of balls. Any uniformly approximating choice of lattice
sites works. The dense mesh limits upgrade continuity in the radii to joint continuity. -/
theorem uniform_ballHit_of_fixedCentres {K : Set ((Fin n → ℂ) × (Fin n → ℝ))}
    (hK : IsCompact K) (hc : ∀ z ∈ K, ContinuousAt (D.hits B z.1) z.2)
    (hd : ∀ z ∈ K, ∀ᶠ u in 𝓝 z.2, u ∈ closure {v | D.FixedCentreLimit B z.1 v})
    (p : ℕ → ((Fin n → ℂ) × (Fin n → ℝ)) → Fin n → ℤ × ℤ)
    (hp : TendstoUniformlyOn (fun k z ↦ squarePoint k ∘ p k z) Prod.fst atTop K) :
    ContinuousOn (fun z ↦ D.hits B z.1 z.2) K ∧
      TendstoUniformlyOn (fun k z ↦ ballHit k B (p k z) z.2)
        (fun z ↦ D.hits B z.1 z.2) atTop K := by
  let f (z : (Fin n → ℂ) × (Fin n → ℝ)) := D.hits B z.1 z.2
  let g (k : ℕ) (z : (Fin n → ℂ) × (Fin n → ℝ)) := ballHit k B (p k z) z.2
  have ht (z) (hz : z ∈ K) :
      Tendsto (fun a : ℕ × _ ↦ g a.1 a.2) (atTop ×ˢ 𝓝[K] z) (𝓝 (f z)) := by
    have he : Tendsto Prod.snd (atTop (α := ℕ) ×ˢ 𝓝[K] z) (𝓝 z) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have hm := tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hp.tendstoLocallyUniformlyOn z hz
    apply tendsto_ballHit_of_fixedCentres (t := fun a ↦ (a.1, p a.1 a.2))
      _ he.snd_nhds (hc z hz) (hd z hz)
    exact tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_fst,
      tendsto_comap_iff.mpr (he.fst_nhds.congr_uniformity hm)⟩
  have hf : ContinuousOn f K := by
    intro z hz
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hb := Metric.tendsto_nhds.mp (ht z hz) _ (half_pos hε)
    filter_upwards [eventually_mem_nhdsWithin, (eventually_swap_iff.mp hb).curry] with y hy he
    have hpair : Tendsto (fun k : ℕ ↦ (k, y)) atTop (atTop ×ˢ 𝓝[K] y) :=
      tendsto_id.prodMk (tendsto_const_nhdsWithin hy)
    have hy' := (ht y hy).comp hpair
    exact lt_of_le_of_lt (le_of_tendsto (hy'.dist tendsto_const_nhds)
      (he.mono fun _ hi ↦ hi.le)) (half_lt_self hε)
  refine ⟨hf, (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp ?_⟩
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun z hz ↦ ?_
  have hl := (hf z hz).tendsto.comp (tendsto_snd (f := atTop (α := ℕ)))
  exact (hl.prodMk_nhds (ht z hz)).mono_right (nhds_le_uniformity _)

/-- Positive radii whose closed balls are pairwise disjoint. -/
def AdmissibleRadii (x : Fin n → ℂ) (r : Fin n → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ i j, i ≠ j → r i + r j < dist (x i) (x j)

theorem AdmissibleRadii.injective (hr : AdmissibleRadii x r) : Function.Injective x := by
  intro i j hij
  by_contra h
  exact dist_pos.mp ((add_pos (hr.1 i) (hr.1 j)).trans (hr.2 i j h)) hij

theorem AdmissibleRadii.eventually (hr : AdmissibleRadii x r) :
    ∀ᶠ u in 𝓝 r, AdmissibleRadii x u := by
  refine Eventually.and (eventually_all.mpr fun i ↦
    ((continuous_apply i).tendsto r).eventually (lt_mem_nhds (hr.1 i))) ?_
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h ↦ (h hij).elim
  have h := ((continuous_apply i).add (continuous_apply j)).tendsto r
  exact (h.eventually (gt_mem_nhds (hr.2 i j hij))).mono fun _ hu _ ↦ hu

theorem eventually_admissibleRadii (D : BallData) (hx : Function.Injective x)
    {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    ∀ᶠ j in atTop, AdmissibleRadii x (fun i ↦ s i * D.ρ j) := by
  have hp : ∀ᶠ j in atTop, 0 < D.ρ j := D.small.eventually eventually_mem_nhdsWithin
  refine Eventually.and (hp.mono fun _ hj i ↦ mul_pos (hs i) hj) ?_
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun k ↦ ?_
  by_cases hik : i = k
  · exact Eventually.of_forall fun _ h ↦ (h hik).elim
  have h0 := D.small.mono_right nhdsWithin_le_nhds
  have h := (h0.const_mul (s i)).add (h0.const_mul (s k))
  rw [mul_zero, mul_zero, zero_add] at h
  exact (h.eventually (gt_mem_nhds (dist_pos.mpr (hx.ne hik)))).mono fun _ hu _ ↦ hu

/-- Fixed-centre inputs for the ball part of the scaling argument.
Only the radii tested downstream need continuity and strict positivity. -/
structure FixedCentres (D : BallData) : Prop where
  dense : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B →
    ∀ x, Function.Injective x → ∀ r, AdmissibleRadii x r →
      r ∈ closure {u | D.FixedCentreLimit B x u}
  regular : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B →
    ∀ x, Function.Injective x → ∀ s : Fin n → ℝ, (∀ i, 0 < s i) →
    ∀ᶠ j in atTop,
      let r := fun i ↦ s i * D.ρ j
      0 < D.hits B x r ∧ ContinuousAt (D.hits B x) r

/-- The `fixedBall` field of `BallData.Estimates`, with arbitrary moving lattice sites. -/
theorem FixedCentres.fixedBall (H : D.FixedCentres) {n : ℕ} (B : Setoid (Fin n))
    (hB : NoSingleton B) (x : Fin n → ℂ) (hx : Function.Injective x)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    ∀ᶠ j in atTop,
      let r := fun i ↦ s i * D.ρ j
      0 < D.hits B x r ∧ Tendsto (fun t : Marks n ↦ ballHit t.1 B t.2 r)
        (approaching x) (𝓝 (D.hits B x r)) := by
  filter_upwards [H.regular B hB x hx s hs, D.eventually_admissibleRadii hx hs] with j hj hr
  exact ⟨hj.1, tendsto_ballHit_of_fixedCentres (t := id) tendsto_id tendsto_const_nhds
    hj.2 (hr.eventually.mono fun u hu ↦ H.dense B hB x hx u hu)⟩

/-- The canonical floor approximants converge uniformly on compact families of
admissible balls at which the continuum probabilities are continuous in the radii. -/
theorem FixedCentres.uniform (H : D.FixedCentres) (B : Setoid (Fin n)) (hB : NoSingleton B)
    {K : Set ((Fin n → ℂ) × (Fin n → ℝ))} (hK : IsCompact K)
    (hr : ∀ z ∈ K, AdmissibleRadii z.1 z.2) (hc : ∀ z ∈ K, ContinuousAt (D.hits B z.1) z.2) :
    ContinuousOn (fun z ↦ D.hits B z.1 z.2) K ∧
      TendstoUniformlyOn (fun k z ↦ ballHit k B (cell k ∘ z.1) z.2)
        (fun z ↦ D.hits B z.1 z.2) atTop K := by
  refine uniform_ballHit_of_fixedCentres hK hc ?_ (fun k z ↦ cell k ∘ z.1) ?_
  · intro z hz
    exact (hr z hz).eventually.mono fun u hu ↦ H.dense B hB z.1 hu.injective u hu
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp ?_
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun z _ ↦ ?_
  refine tendsto_iff_seq_tendsto.mpr fun a ha ↦ ?_
  have hx := (ha.snd.mono_right nhdsWithin_le_nhds).fst_nhds
  exact (hx.prodMk_nhds (moving_snap ha.fst hx)).mono_right (nhds_le_uniformity _)

end BallData
end StatMech.ThreeState.SquareBox
