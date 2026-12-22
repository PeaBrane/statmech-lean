module

public import StatMech.SpinGlass.Existence
public import StatMech.SpinGlass.Flat
public import StatMech.SpinGlass.Spatial

/-!
# One spin sample of the Edwards–Anderson model

The Edwards–Anderson model on `ℤ^d` has independent even couplings on the nearest-neighbor bonds and
no external field. Draw the couplings and then one spin configuration from an infinite-volume Gibbs
measure that may depend on all of them. Translation invariance determines the joint law, and
spatial averages of one sample concentrate uniformly over the boundary conditions. The results hold
for every even coupling law with a log-concave density. The rate is `L ^ (-1 / 2)` for Gaussian
couplings and `L ^ (-1 / 4)` in general.

Both results are about one sample. Neither says that the Gibbs measure at fixed couplings is
unique, and neither says anything about two replicas drawn with the same couplings. In particular
they do not decide whether there is spin-glass order.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function Filter
open StatMech.LogConcave
open scoped Topology
namespace StatMech.SpinGlass

variable {d : ℕ}

/-- Cubes have asymptotically small boundary. -/
theorem cube_foelner (hd : 0 < d) : Ergodic.IsFinsetFoelner (cube d) atTop where
  nonempty := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [← card_pos, card_cube]
    exact pow_pos hL d
  boundary g := by
    have h0 (L : ℕ) : 0 ≤ Ergodic.boundaryRatio (cube d L) g := by
      unfold Ergodic.boundaryRatio
      positivity
    have h1 : ∀ᶠ L : ℕ in atTop, Ergodic.boundaryRatio (cube d L) g ≤ 2 * size g / L := by
      filter_upwards [eventually_gt_atTop 0] with L hL
      have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      have e1 : #((cube d L).image (· + g) \ cube d L) ≤ size g * L ^ (d - 1) := by
        refine (card_le_card (t := {x ∈ cube d L | x + g ∉ cube d L}.image (· + g))
          fun y hy ↦ ?_).trans (card_image_le.trans (card_missing_le L g))
        obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hx, hn⟩)
      have e2 : #(cube d L \ (cube d L).image (· + g)) ≤ size g * L ^ (d - 1) := by
        rw [← size_neg g]
        refine (card_le_card fun y hy ↦ ?_).trans (card_missing_le L (-g))
        obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
        refine mem_filter.mpr ⟨hy, fun h ↦ hn (mem_image.mpr ⟨_, h, neg_add_cancel_right y g⟩)⟩
      have e1' : (#((cube d L).image (· + g) \ cube d L) : ℝ) ≤ size g * (L : ℝ) ^ (d - 1) := by
        exact_mod_cast e1
      have e2' : (#(cube d L \ (cube d L).image (· + g)) : ℝ) ≤ size g * (L : ℝ) ^ (d - 1) := by
        exact_mod_cast e2
      have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
      unfold Ergodic.boundaryRatio
      rw [card_cube, Nat.cast_pow, hpow]
      refine (mul_le_mul_of_nonneg_left (add_le_add e1' e2') (by positivity)).trans_eq ?_
      field_simp
      ring
    exact squeeze_zero' (.of_forall h0) h1 (tendsto_const_div_atTop_nhds_zero_nat _)

section General

variable {D : Finset (Fin d → ℤ)} {γ : Measure ℝ} [IsProbabilityMeasure γ] {p : ℝ → ℝ} {ρ : ℝ}

/-- The rate `L ^ (-1 / 2)` for couplings of positive curvature, in the form used below. -/
private theorem rate_of_curvature (hd : 0 < d) (hp : IsLaw γ p ρ) (hρ : 0 < ρ)
    (hγ : γ.map (fun x ↦ -x) = γ) {f : Config D → ℝ} {B : Finset ((Fin d → ℤ) × ↥D)}
    {S : Finset (Fin d → ℤ)} {M K : ℝ} (hf : IsTest f B S M K) (β : ℝ) {L : ℕ} (hL : 0 < L)
    (hS : 2 * ∑ y ∈ S, size y ≤ L) :
    ∃ c : ℝ, ∫ J, ⨆ τ, pinned β (cube d L)
        (fun ω ↦ |average f (anchors S L) ω - c|) J τ ∂(disorder D γ) ≤
      (∑ a ∈ D, 2 * size a + 1 + (#B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2)) /
        (L : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact ⟨_, hf.cube_dev_le hd hp hρ hγ β hL hS⟩

/-- **One stationary law, positive curvature.** The bond directions form any finite set. The
couplings are independent, with an even law whose density has curvature `ρ > 0`. Exactly one joint
law of the couplings and one spin configuration satisfies the Gibbs specification and is invariant
under translations. It does not follow that the Gibbs measure at fixed couplings is unique. -/
theorem existsUnique_stationary_of_curvature (hd : 0 < d) (D : Finset (Fin d → ℤ))
    (hp : IsLaw γ p ρ) (hρ : 0 < ρ) (hγ : γ.map (fun x ↦ -x) = γ) (β : ℝ) :
    ∃! ν : ProbabilityMeasure (Config D), IsGibbs γ β (ν : Measure (Config D)) ∧
      IsStationary (ν : Measure (Config D)) := by
  obtain ⟨ν, h, hs⟩ := exists_stationary D γ β (cube_foelner hd)
  refine ⟨ν, ⟨h, hs⟩, fun ν' ⟨h', hs'⟩ ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  exact IsGibbs.unique_of_rate hd one_half_pos
    (fun hf ↦ ⟨_, fun _ hL hS ↦ rate_of_curvature hd hp hρ hγ hf β hL hS⟩) h' hs' h hs

/-- **One stationary law, general case.** The bond directions form any finite set. The couplings are
independent with any even law that has a log-concave density, for example a Gaussian, Laplace or
symmetric uniform law. Exactly one joint law of the couplings and one spin configuration satisfies
the Gibbs specification and is invariant under translations. It does not follow that the Gibbs
measure at fixed couplings is unique. -/
theorem existsUnique_stationary_of_logConcave (hd : 0 < d) (D : Finset (Fin d → ℤ))
    (hp : IsLaw γ p 0) (hγ : γ.map (fun x ↦ -x) = γ) (β : ℝ) :
    ∃! ν : ProbabilityMeasure (Config D), IsGibbs γ β (ν : Measure (Config D)) ∧
      IsStationary (ν : Measure (Config D)) := by
  obtain ⟨ν, h, hs⟩ := exists_stationary D γ β (cube_foelner hd)
  refine ⟨ν, ⟨h, hs⟩, fun ν' ⟨h', hs'⟩ ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  exact IsGibbs.unique_of_rate hd (by norm_num : (0 : ℝ) < 1 / 4)
    (fun hf ↦ ⟨_, fun _ hL hS ↦ hf.exists_cube_dev_le hd hp hγ β hL hS⟩) h' hs' h hs

/-- **Spatial concentration, positive curvature.** The couplings are independent, with an even law
whose density has curvature `ρ > 0`. The disorder mean of the largest pinned deviation of a spatial
average from the stationary mean is at most `C / √L`, with `C` independent of the temperature. The
statement concerns one sample. -/
theorem spatial_concentration_of_curvature (hd : 0 < d) (hp : IsLaw γ p ρ) (hρ : 0 < ρ)
    (hγ : γ.map (fun x ↦ -x) = γ) {f : Config D → ℝ} (hf : LocalLipschitz f) :
    ∃ C : ℝ, ∀ (β : ℝ) (ν : Measure (Config D)), IsGibbs γ β ν → IsStationary ν →
      ∀ L : ℕ, 0 < L →
        Integrable (fun J ↦ ⨆ τ, pinned β (cube d L)
          (fun ω ↦ |average f (cube d L) ω - ∫ η, f η ∂ν|) J τ) (disorder D γ) ∧
        ∫ J, ⨆ τ, pinned β (cube d L)
          (fun ω ↦ |average f (cube d L) ω - ∫ η, f η ∂ν|) J τ ∂(disorder D γ) ≤ C / √L := by
  obtain ⟨B, S, M, K, hf⟩ := hf.exists_isTest
  simp only [Real.sqrt_eq_rpow]
  exact ⟨_, fun β ν h hs L hL ↦ hf.spatial_rate hd (by norm_num) (by positivity)
    (fun _ hL hS ↦ rate_of_curvature hd hp hρ hγ hf β hL hS) h hs hL⟩

/-- **Spatial concentration, general case.** For independent couplings with any even law that has a
log-concave density, the disorder mean of the largest pinned deviation of a spatial average from the
stationary mean is at most `C / L ^ (1 / 4)`, with `C` independent of the temperature. The statement
concerns one sample. -/
theorem spatial_concentration_of_logConcave (hd : 0 < d) (hp : IsLaw γ p 0)
    (hγ : γ.map (fun x ↦ -x) = γ) {f : Config D → ℝ} (hf : LocalLipschitz f) :
    ∃ C : ℝ, ∀ (β : ℝ) (ν : Measure (Config D)), IsGibbs γ β ν → IsStationary ν →
      ∀ L : ℕ, 0 < L →
        Integrable (fun J ↦ ⨆ τ, pinned β (cube d L)
          (fun ω ↦ |average f (cube d L) ω - ∫ η, f η ∂ν|) J τ) (disorder D γ) ∧
        ∫ J, ⨆ τ, pinned β (cube d L)
          (fun ω ↦ |average f (cube d L) ω - ∫ η, f η ∂ν|) J τ ∂(disorder D γ) ≤
            C / (L : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨B, S, M, K, hf⟩ := hf.exists_isTest
  have hm : 0 ≤ ∫ x, x ^ 4 ∂γ := integral_nonneg fun x ↦ by positivity
  exact ⟨_, fun β ν h hs L hL ↦ hf.spatial_rate hd (by norm_num) (by positivity)
    (fun _ hL hS ↦ hf.exists_cube_dev_le hd hp hγ β hL hS) h hs hL⟩

end General

/-- The standard Gaussian law is even. -/
theorem gaussian_even : (gaussianReal 0 1).map (fun x ↦ -x) = gaussianReal 0 1 := by
  rw [gaussianReal_map_neg, neg_zero]

/-- **Existence and uniqueness of the stationary one-sample law.** Take the Edwards–Anderson model
on `ℤ^d`, `d ≥ 1`, with independent standard Gaussian couplings, no external field and any real
inverse temperature `β`, in particular any `0 ≤ β < ∞`. Exactly one joint law of the couplings and
one spin configuration satisfies the Gibbs specification and is invariant under translations.

This is a statement about the joint law of the disorder and a single sample. It does not say that
the Gibbs measure at fixed couplings is unique, and it says nothing about two replicas drawn with
the same couplings, so it does not decide whether there is spin-glass order. -/
theorem existsUnique_stationary (hd : 0 < d) (β : ℝ) :
    ∃! ν : ProbabilityMeasure (Config (nearest d)),
      IsGibbs (gaussianReal 0 1) β (ν : Measure (Config (nearest d))) ∧
        IsStationary (ν : Measure (Config (nearest d))) :=
  existsUnique_stationary_of_curvature hd _ isLaw_gaussian one_pos gaussian_even β

/-- **Spatial concentration of one sample, uniformly over the boundary.** Take independent standard
Gaussian couplings on `ℤ^d`, `d ≥ 1`, and a bounded local function `f` that is Lipschitz in the
couplings. Then the average of its translates over a cube of side `L` is within `C / √L` of one
deterministic number in mean absolute value. The number is the expectation of `f` under any
stationary law `ν` that satisfies the Gibbs specification. The maximum over all pinned boundary
conditions `τ` is taken inside the disorder average, so the boundary may be chosen after seeing all
of the couplings. The constant `C` depends on `d` and `f` alone and not on the temperature.

This is a statement about one sample. It says nothing about uniqueness of the Gibbs measure at fixed
couplings, and nothing about two replicas drawn with the same couplings. -/
theorem spatial_concentration (hd : 0 < d) {f : Config (nearest d) → ℝ} (hf : LocalLipschitz f) :
    ∃ C : ℝ, ∀ (β : ℝ) (ν : Measure (Config (nearest d))), IsGibbs (gaussianReal 0 1) β ν →
      IsStationary ν → ∀ L : ℕ, 0 < L →
        Integrable (fun J ↦ ⨆ τ, pinned β (cube d L)
          (fun ω ↦ |average f (cube d L) ω - ∫ η, f η ∂ν|) J τ)
          (disorder (nearest d) (gaussianReal 0 1)) ∧
        ∫ J, ⨆ τ, pinned β (cube d L)
          (fun ω ↦ |average f (cube d L) ω - ∫ η, f η ∂ν|) J τ
          ∂(disorder (nearest d) (gaussianReal 0 1)) ≤ C / √L :=
  spatial_concentration_of_curvature hd isLaw_gaussian one_pos gaussian_even hf

/-- **Gaussian tail at finite volume.** Let `f` be bounded by `M` and depend on the couplings of the
bonds in `B`, with Lipschitz constant `K`, and on the spins in `S`, where `S` contains both ends of
every bond in `B`. Average its translates over a nonempty finite set `I` whose translates of `S` all
lie in `Λ`. Let `b` be the number of sites outside `Λ` that share a bond with `Λ`. Then, with
probability measured first over the couplings and then over the pinned Gibbs law, and with the worst
boundary chosen after seeing the couplings, a deviation larger than `u` from the deterministic
center has probability at most `2 ^ (b + 1) * exp (-|I| u² / (2 v))`, where
`v = |B| K² + |S|² M²`. The bound does not depend on the temperature. It concerns one sample. -/
theorem pinned_tail {ι : Type*} [AddCommGroup ι] [DecidableEq ι] [Countable ι] {D : Finset ι}
    {f : Config D → ℝ} {B : Finset (ι × ↥D)} {S : Finset ι} {M K : ℝ} (hM : ∀ ω, |f ω| ≤ M)
    (hS : ∀ J σ σ', (∀ x ∈ S, σ x = σ' x) → f (J, σ) = f (J, σ'))
    (hK : ∀ J J' σ, |f (J, σ) - f (J', σ)| ≤ K * √(∑ e ∈ B, (J e - J' e) ^ 2))
    (hB : ∀ e ∈ B, e.1 ∈ S ∧ e.1 + e.2.val ∈ S)
    (β : ℝ) (Λ I : Finset ι) (hI : I.Nonempty) (hIΛ : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ)
    (hv : 0 < #B * K ^ 2 + (#S : ℝ) ^ 2 * M ^ 2) {u : ℝ} (hu : 0 < u) :
    Integrable (fun J ↦ ⨆ τ, pinned β Λ ({ω | u < |average f I ω -
        ∫ J', pinned β Λ (average f I) J' (fun _ ↦ false)
          ∂(disorder D (gaussianReal 0 1))|}.indicator 1) J τ) (disorder D (gaussianReal 0 1)) ∧
    ∫ J, ⨆ τ, pinned β Λ ({ω | u < |average f I ω -
        ∫ J', pinned β Λ (average f I) J' (fun _ ↦ false)
          ∂(disorder D (gaussianReal 0 1))|}.indicator 1) J τ ∂(disorder D (gaussianReal 0 1)) ≤
      2 ^ (#((D.biUnion fun a ↦ Λ.image (· + a) ∪ Λ.image (· - a)) \ Λ) + 1) *
        Real.exp (-(#I * u ^ 2 / (2 * (#B * K ^ 2 + (#S : ℝ) ^ 2 * M ^ 2)))) := by
  have h := (IsTest.mk hM hS hK hB).integral_iSup_tail_le isLaw_gaussian one_pos gaussian_even
    hIΛ hI β (by rwa [div_one]) hu
  rwa [div_one] at h

end StatMech.SpinGlass
