module

public import StatMech.Potts.Exhaustion
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Set

/-!
# Free volume limits for three-state Potts spins

Embed a finite network in a larger one. Giving the new edges zero activity makes the
extra spins independent and uniform. Their multiplicity cancels in the normalized law.
Turning on the new edges then increases all character moments. For a fixed finite list of
insertions, this comparison applies as soon as their locations stabilize in the exhaustion.
-/
@[expose] public section
noncomputable section
open Classical Finset Filter Topology

namespace StatMech.ThreeState

namespace SpinMesh

/-- An inclusion of networks at fixed normalization, allowing larger bond activities. -/
structure Extension (M N : SpinMesh) where
  vert : M.V ↪ N.V
  edge : M.E ↪ N.E
  src : ∀ e, N.net.src (edge e) = vert (M.net.src e)
  dst : ∀ e, N.net.dst (edge e) = vert (M.net.dst e)
  activity : ∀ e, M.v e ≤ N.v (edge e)
  scale : M.scale = N.scale

namespace Extension

private theorem sum_fst {A B C F : Type} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid F] [Module ℝ F] (e : B ≃ A × C) (f : A → F) :
    ∑ b, f (e b).1 = (Fintype.card C : ℝ) • ∑ a, f a := by
  have h := e.sum_comp (fun p ↦ f p.1)
  rw [Fintype.sum_prod_type_right] at h
  simpa only [sum_const, card_univ, Nat.cast_smul_eq_nsmul] using h

private theorem expect_fst {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty C]
    (μ : Weight A) (ν : Weight B) (e : B ≃ A × C) (hm : ∀ b, ν.mass b = μ.mass (e b).1)
    (f : A → ℂ) : ν.expect (fun b ↦ f (e b).1) = μ.expect f := by
  have hc : (Fintype.card C : ℝ) ≠ 0 := by positivity
  have ht : ν.total = (Fintype.card C : ℝ) * μ.total := by
    simp only [Weight.total, hm, sum_fst e μ.mass, smul_eq_mul]
  unfold Weight.expect
  simp only [hm, ht]
  rw [sum_fst e (fun a ↦ μ.mass a • f a), smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hc, mul_one]

variable {M N : SpinMesh} (i : M.Extension N)

/-- Copy the old interactions, leaving all other edges inactive. -/
def padded : N.E → ℝ := Function.extend i.edge M.v 0

theorem padded_edge (e : M.E) : i.padded (i.edge e) = M.v e :=
  i.edge.injective.extend_apply _ _ _

private theorem padded_out {e : N.E} (h : ¬∃ d, i.edge d = e) : i.padded e = 0 :=
  Function.extend_apply' _ _ _ h

theorem padded_nonneg (e : N.E) : 0 ≤ i.padded e := by
  by_cases h : ∃ d, i.edge d = e
  · obtain ⟨d, rfl⟩ := h
    rw [i.padded_edge]
    exact M.nonneg d
  exact (i.padded_out h).ge

theorem padded_le : i.padded ≤ N.v := by
  intro e
  by_cases h : ∃ d, i.edge d = e
  · obtain ⟨d, rfl⟩ := h
    rw [i.padded_edge]
    exact i.activity d
  rw [i.padded_out h]
  exact N.nonneg e

theorem padded_mass {C : Type*} (σ : N.V → C) :
    N.net.spinMass i.padded σ = M.net.spinMass M.v (σ ∘ i.vert) := by
  unfold Network.spinMass
  rw [← prod_subset (subset_univ (univ.map i.edge)) ?_, prod_map]
  · simp only [i.src, i.dst, i.padded_edge, Function.comp_apply]
  intro e _ he
  have h : ¬∃ d, i.edge d = e := by simpa using he
  simp [i.padded_out h]

/-- At zero activity on the new bonds, restriction recovers the old Potts law exactly. -/
theorem padded_expect {C : Type} [Fintype C] [Nonempty C] (f : (M.V → C) → ℂ) :
    (N.net.potts i.padded i.padded_nonneg C).expect (fun σ ↦ f (σ ∘ i.vert)) =
      (M.net.potts M.v M.nonneg C).expect f := by
  let S := Set.range i.vert
  let j : M.V ⊕ ↥(Sᶜ) ≃ N.V :=
    (Equiv.sumCongr (Equiv.ofInjective i.vert i.vert.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl S)
  let e := (j.symm.arrowCongr (Equiv.refl C)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  exact expect_fst _ _ e i.padded_mass f

/-- Free boundary comparison for every clock word whose marks respect the inclusion. -/
theorem moment_mono {n : ℕ} (s : Fin n → Bool) (x y : Fin n → ℂ)
    (hx : ∀ j, i.vert (M.site (x j)) = N.site (y j)) :
    (M.moment n s x).re ≤ (N.moment n s y).re := by
  have h := N.net.multipoint_mono i.padded_nonneg i.padded_le
    (ZMod.isPrimitive_stdAddChar 3) (N.site ∘ y) (clock ∘ s)
  have he : spinWord ZMod.stdAddChar (N.site ∘ y) (clock ∘ s) =
      fun σ ↦ spinWord ZMod.stdAddChar (M.site ∘ x) (clock ∘ s) (σ ∘ i.vert) := by
    funext σ
    simp only [spinWord, Function.comp_apply, hx]
  rw [he, i.padded_expect, ← he] at h
  simp only [moment, Complex.smul_re, smul_eq_mul, i.scale]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg N.pos.le _)

end Extension

theorem moment_re_le (M : SpinMesh) {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    (M.moment n s x).re ≤ M.scale ^ n := by
  rw [M.moment_eq, Complex.ofReal_re, event]
  apply mul_le_of_le_one_right (pow_nonneg M.pos.le _)
  let μ := M.net.fk M.v M.nonneg 3 (by norm_num)
  refine le_trans (b := μ.expect (fun _ ↦ (1 : ℝ))) ?_ (μ.expect_const _).le
  exact μ.expect_mono fun _ ↦ by split <;> simp

end SpinMesh

/-- The site map need only respect the embeddings eventually, separately at each location. -/
structure NestedSpinMeshes (M : ℕ → SpinMesh) where
  step : ∀ r, (M r).Extension (M (r + 1))
  stable : ∀ z, ∀ᶠ r in atTop, (step r).vert ((M r).site z) = (M (r + 1)).site z

/-- The infinite-volume correlations at a single mesh. -/
def volumeLimit (M : ℕ → SpinMesh) : Correlations := fun n s x ↦
  limUnder atTop (fun r ↦ (M r).moment n s x)

namespace NestedSpinMeshes

variable {M : ℕ → SpinMesh} (h : NestedSpinMeshes M)
include h

theorem scale_eq (r : ℕ) : (M r).scale = (M 0).scale := by
  induction r with
  | zero => rfl
  | succ r ih => exact (h.step r).scale.symm.trans ih

/-- Free volume convergence holds even for coincident points. -/
theorem tendsto {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    Tendsto (fun r ↦ (M r).moment n s x) atTop (𝓝 (volumeLimit M n s x)) := by
  let f (r : ℕ) := (M r).moment n s x |>.re
  have hstep : ∀ᶠ r in atTop, f r ≤ f (r + 1) := by
    filter_upwards [eventually_all.mpr (fun j ↦ h.stable (x j))] with r hr
    exact (h.step r).moment_mono s x x hr
  obtain ⟨k, hk⟩ := eventually_atTop.1 hstep
  have hb : BddAbove (f '' Set.Ici k) := by
    refine ⟨(M 0).scale ^ n, ?_⟩
    rintro _ ⟨r, _, rfl⟩
    rw [← h.scale_eq r]
    exact (M r).moment_re_le s x
  have ht := Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici
    (monotoneOn_nat_Ici_of_le_succ hk) hb
  apply tendsto_nhds_limUnder
  refine ⟨_, ht.ofReal.congr' (Eventually.of_forall fun r ↦ ?_)⟩
  simp only [f, SpinMesh.moment_eq, Complex.ofReal_re]

theorem spinLimit : SpinLimit M (volumeLimit M) :=
  fun s x _ ↦ h.tendsto s x

theorem tendsto_re {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    Tendsto (fun r ↦ ((M r).moment n s x).re) atTop (𝓝 (volumeLimit M n s x).re) :=
  (Complex.continuous_re.tendsto _).comp (h.tendsto s x)

theorem real {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    ↑(volumeLimit M n s x).re = volumeLimit M n s x := by
  apply tendsto_nhds_unique (h.tendsto_re s x).ofReal
  simpa only [SpinMesh.moment_eq, Complex.ofReal_re] using h.tendsto s x

variable {N : ℕ → SpinMesh} (g : NestedSpinMeshes N) {n : ℕ}
include g

/-- Directed comparison of two exhaustions. Only the marked sites must be identified. -/
theorem volumeLimit_le (s : Fin n → Bool) (x y : Fin n → ℂ)
    (hxy : ∀ᶠ r in atTop, ∀ᶠ t in atTop, ∃ i : (M r).Extension (N t),
      ∀ j, i.vert ((M r).site (x j)) = (N t).site (y j)) :
    (volumeLimit M n s x).re ≤ (volumeLimit N n s y).re := by
  apply le_of_tendsto (h.tendsto_re s x)
  filter_upwards [hxy] with r hr
  apply ge_of_tendsto (g.tendsto_re s y)
  filter_upwards [hr] with t ht
  obtain ⟨i, hi⟩ := ht
  exact i.moment_mono s x y hi

/-- Mutually cofinal free exhaustions give the same infinite-volume moment. -/
theorem volumeLimit_eq (s : Fin n → Bool) (x y : Fin n → ℂ)
    (hxy : ∀ᶠ r in atTop, ∀ᶠ t in atTop, ∃ i : (M r).Extension (N t),
      ∀ j, i.vert ((M r).site (x j)) = (N t).site (y j))
    (hyx : ∀ᶠ t in atTop, ∀ᶠ r in atTop, ∃ i : (N t).Extension (M r),
      ∀ j, i.vert ((N t).site (y j)) = (M r).site (x j)) :
    volumeLimit M n s x = volumeLimit N n s y := by
  rw [← h.real s x, ← g.real s y]
  exact congrArg Complex.ofReal
    (le_antisymm (h.volumeLimit_le g s x y hxy) (g.volumeLimit_le h s y x hyx))

end NestedSpinMeshes

/-- In a nested exhaustion, the continuum mesh limit is the only remaining limit. -/
theorem IteratedSpinLimit.of_nested {M : ℕ → ℕ → SpinMesh} {F : Correlations}
    (h : ∀ k, NestedSpinMeshes (M k))
    (hm : ∀ {n} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
      Tendsto (fun k ↦ volumeLimit (M k) n s x) atTop (𝓝 (F n s x))) :
    IteratedSpinLimit M (fun k ↦ volumeLimit (M k)) F where
  volume s x _ := Eventually.of_forall fun k ↦ (h k).tendsto s x
  mesh := hm

end StatMech.ThreeState
