module

public import StatMech.CFT.Reflection.WordMaps
public import StatMech.CFT.Reflection.Strong
public import StatMech.CFT.RadialCalculus

/-!
# Radial spectrum on the full reflected word space

The one-word bound and reflection symmetry give a contraction on arbitrary sums
of words, even of different lengths. Continuity of the disk vectors then gives the
strongly continuous semigroup and its spectral cutoffs, as in §3 of the Potts paper.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.ThreeState.OS

variable (A : SquareBox.ArmInput) (G : GramSpace (gram A.F)) {n : ℕ}

private theorem radVec_mul (s : Fin n → Bool) (x : DiskSites n) (r t : ℝ)
    (hr : 0 < r) (hr' : r < 1) (ht : 0 < t) (ht' : t < 1) :
    radVec A G s x (r * t) =
      (↑((t ^ ((2 : ℝ) / 15)) ^ n) : ℂ) • radVec A G s (dilSites x t ht ht') r := by
  have hrt := (mul_le_of_le_one_right hr.le ht'.le).trans_lt hr'
  have he : dilSites x (r * t) (mul_pos hr ht) hrt =
      dilSites (dilSites x t ht ht') r hr hr' := by
    apply Subtype.ext
    funext i
    simp only [dilSites, Complex.ofReal_mul, mul_assoc]
  rw [radVec_eq A G s x (mul_pos hr ht) hrt, he, radVec_eq A G s _ hr hr', smul_smul,
    Real.mul_rpow hr.le ht.le, mul_pow, Complex.ofReal_mul, mul_comm]

private theorem radVec_limit (s : Fin n → Bool) (x y : DiskSites n)
    {l : Filter ℝ} {u : ℝ} (hu : 0 < u) (hl : Tendsto id l (𝓝 u))
    (hp : ∀ᶠ r in l, r ∈ Set.Ioo (0 : ℝ) 1) (hy : ∀ i, y.val i = u * x.val i) :
    Tendsto (radVec A G s x) l (𝓝 ((↑((u ^ ((2 : ℝ) / 15)) ^ n) : ℂ) • diskVec A G s y)) := by
  let z (r : ℝ) := if h : 0 < r ∧ r < 1 then dilSites x r h.1 h.2 else x
  have hz : Tendsto z l (𝓝 y) := by
    refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i ↦ ?_)
    rw [hy i]
    refine (hl.ofReal.mul_const (x.val i)).congr' ?_
    filter_upwards [hp] with r hr
    change 0 < r ∧ r < 1 at hr
    simp only [z, dite_eq_left hr, dilSites, id_eq]
  have hv := ((continuous_diskVec A G s).tendsto _).comp hz
  refine (((hl.rpow_const (Or.inl hu.ne')).pow n).ofReal.smul hv).congr' ?_
  filter_upwards [hp] with r hr
  change 0 < r ∧ r < 1 at hr
  simp only [Function.comp_apply, z, dite_eq_left hr, id_eq, radVec_eq A G s x hr.1 hr.2]

variable (hb : ∀ {n : ℕ} (s : Fin n → Bool) (x : DiskSites n) (r : ℝ), 0 < r → r < 1 →
    ‖radVec A G s x r‖ ≤ ‖diskVec A G s x‖)
  (hs : ∀ {n m : ℕ} (s : Fin n → Bool) (t : Fin m → Bool) (x : DiskSites n)
    (y : DiskSites m) (r : ℝ), 0 < r → r < 1 →
      ⟪radVec A G s x r, diskVec A G t y⟫_ℂ = ⟪diskVec A G s x, radVec A G t y r⟫_ℂ)

include hb hs

private theorem word_contraction (r : ℝ) :
    ∃ T : G.H →L[ℂ] G.H, ‖T‖ ≤ 1 ∧ (0 < r → r < 1 →
      ∀ {n : ℕ} (s : Fin n → Bool) (x : DiskSites n), T (diskVec A G s x) = radVec A G s x r) := by
  by_cases hr : 0 < r ∧ r < 1
  · let X := Σ n : ℕ, (Fin n → Bool) × DiskSites n
    let v (p : X) := diskVec A G p.2.1 p.2.2
    let d (t : ℝ) (p : X) := radVec A G p.2.1 p.2.2 t
    have hd : Dense (Submodule.span ℂ (Set.range v) : Set G.H) := by
      apply (diskVec_total A G).mono
      apply Submodule.span_mono
      rintro _ ⟨n, s, x, rfl⟩
      exact ⟨⟨n, s, x⟩, rfl⟩
    have hsq (u : ℝ) (hu : 0 < u) (hu' : u < 1) (p q : X) :
        ⟪d u p, d u q⟫_ℂ = ⟪v p, d (u * u) q⟫_ℂ := by
      dsimp only [d, v]
      rw [radVec_eq A G q.2.1 q.2.2 hu hu', inner_smul_right, hs _ _ _ _ u hu hu',
        radVec_mul A G _ _ u u hu hu' hu hu', inner_smul_right]
    have bound (p : X) : ∃ C : ℝ, ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖d u p‖ ≤ C := by
      refine ⟨‖v p‖, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with u hu hu'
      exact hb _ _ _ hu hu'
    obtain ⟨T, hT, he⟩ := gram_contraction v d hd hsq bound r hr.1 hr.2
    exact ⟨T, hT, fun _ _ {_} s x ↦ he ⟨_, s, x⟩⟩
  exact ⟨0, by simp, fun h h' ↦ (hr ⟨h, h'⟩).elim⟩

/-- The geometric dilations of disk words extend to positive contractions on the
whole spin space. The spectral windows belong to this same action. -/
theorem word_spectrum :
    ∃ S : RadialGap.Spectrum G.H,
      (∀ {n : ℕ} (s : Fin n → Bool) (x : DiskSites n) (r : ℝ), 0 < r → r < 1 →
        S.D r (diskVec A G s x) = radVec A G s x r) ∧
      (∀ r, 0 < r → r < 1 → (S.D r).IsPositive) ∧ (∀ r, ‖S.D r‖ ≤ 1) ∧
      (∀ r t, 0 < r → r < 1 → 0 < t → t < 1 → S.D (r * t) = (S.D r).comp (S.D t)) ∧
      (∀ w, ContinuousOn (fun r ↦ S.D r w) (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ w, Tendsto (fun r ↦ S.D r w) (𝓝[<] 1) (𝓝 w)) := by
  choose D hD he using word_contraction A G hb hs
  have hm (r t : ℝ) (hr : 0 < r) (hr' : r < 1) (ht : 0 < t) (ht' : t < 1) :
      D (r * t) = (D r).comp (D t) := by
    apply ContinuousLinearMap.ext_on (diskVec_total A G)
    rintro _ ⟨n, s, x, rfl⟩
    rw [he _ (mul_pos hr ht) ((mul_le_of_le_one_right hr.le ht'.le).trans_lt hr'),
      radVec_mul A G s x r t hr hr' ht ht', ContinuousLinearMap.comp_apply,
      he t ht ht', radVec_eq A G s x ht ht', map_smul, he r hr hr']
  have hadj (r : ℝ) (hr : 0 < r) (hr' : r < 1) : (D r).adjoint = D r := by
    apply ContinuousLinearMap.ext_on (diskVec_total A G)
    rintro _ ⟨n, s, x, rfl⟩
    have h : innerSL ℂ ((D r).adjoint (diskVec A G s x)) = innerSL ℂ (D r (diskVec A G s x)) := by
      apply ContinuousLinearMap.ext_on (diskVec_total A G)
      rintro _ ⟨m, t, y, rfl⟩
      rw [innerSL_apply_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
        he r hr hr', he r hr hr', hs s t x y r hr hr']
    exact ext_inner_right ℂ fun w ↦ DFunLike.congr_fun h w
  have hpos (r : ℝ) (hr : 0 < r) (hr' : r < 1) : (D r).IsPositive := by
    have hu := Real.sqrt_pos.mpr hr
    have hu' : Real.sqrt r < 1 := by simpa using Real.sqrt_lt_sqrt hr.le hr'
    have hp := ContinuousLinearMap.isPositive_adjoint_comp_self (D (Real.sqrt r))
    rwa [hadj _ hu hu', ← hm _ _ hu hu' hu hu', Real.mul_self_sqrt hr.le] at hp
  have hc (w : G.H) : ContinuousOn (fun r ↦ D r w) (Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    refine ThermalPair.PairSpace.tendsto_of_total (diskVec_total A G) D (.of_forall hD)
      (D u) (hD u) ?_ w
    rintro _ ⟨n, s, x, rfl⟩
    rw [he u hu.1 hu.2, radVec_eq A G s x hu.1 hu.2]
    refine (radVec_limit A G s x (dilSites x u hu.1 hu.2) hu.1
      (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin (fun _ ↦ rfl)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (he r hr.1 hr.2 s x).symm
  refine ⟨RadialGap.Spectrum.ofSemigroup D hpos hm hc, fun {_} s x r hr hr' ↦ he r hr hr' s x,
    hpos, hD, hm, hc, ?_⟩
  intro w
  refine ThermalPair.PairSpace.tendsto_of_total (diskVec_total A G) D (.of_forall hD)
    (ContinuousLinearMap.id ℂ G.H) ContinuousLinearMap.norm_id_le ?_ w
  rintro _ ⟨n, s, x, rfl⟩
  have hp : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin
  have hlim := radVec_limit A G s x x zero_lt_one
    (tendsto_id.mono_left nhdsWithin_le_nhds) hp (fun _ ↦ by simp)
  rw [Real.one_rpow, one_pow, Complex.ofReal_one, one_smul] at hlim
  exact hlim.congr' (hp.mono fun r hr ↦ (he r hr.1 hr.2 s x).symm)

end StatMech.ThreeState.OS
