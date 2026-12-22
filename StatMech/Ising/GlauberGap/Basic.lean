module

public import StatMech.Ising.Binary
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Random-scan heat-bath dynamics of the Ising model and its spectral gap.

The dynamics is the average over the vertices of the conditional expectations given the other
spins, for a positive weight on spin configurations. The general facts are self-adjointness for the
weighted inner product and two ways to bound the second largest eigenvalue. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Glauber

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The Gibbs weight `exp (∑ J_e σ σ + ∑ H_v σ_v)` of the Ising model with couplings `J` on the
bonds and fields `H` on the vertices. The value `false` is the spin `1`. -/
def weight (G : Network V E) (J : E → ℝ) (H : V → ℝ) (σ : V → Bool) : ℝ :=
  exp (∑ e, J e * (Tilt.sign (σ (G.src e)) * Tilt.sign (σ (G.dst e))) + ∑ v, H v * Tilt.sign (σ v))

/-- The configuration with the spin at `v` reversed. -/
def flip (v : V) (σ : V → Bool) : V → Bool := Function.update σ v (!σ v)

/-- One step of random-scan heat-bath dynamics: choose a vertex uniformly and draw its spin from
the Gibbs measure given the other spins. -/
def heatBath (G : Network V E) (J : E → ℝ) (H : V → ℝ) :
    ((V → Bool) → ℝ) →ₗ[ℝ] ((V → Bool) → ℝ) where
  toFun f σ := (Fintype.card V : ℝ)⁻¹ * ∑ v,
    (weight G J H σ * f σ + weight G J H (flip v σ) * f (flip v σ)) /
      (weight G J H σ + weight G J H (flip v σ))
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply]
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun v _ ↦ by ring
  map_smul' a f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    refine (congrArg _ ?_).trans (mul_left_comm _ a _)
    rw [mul_sum]
    exact sum_congr rfl fun v _ ↦ by ring

/-- The second largest eigenvalue, counted with multiplicity: the largest eigenvalue on functions
of mean zero under the Gibbs measure. -/
def secondEigenvalue (G : Network V E) (J : E → ℝ) (H : V → ℝ) : ℝ :=
  sSup {t | ∃ f : (V → Bool) → ℝ, f ≠ 0 ∧ ∑ σ, weight G J H σ * f σ = 0 ∧
    heatBath G J H f = t • f}

/-- The spectral gap of the heat-bath dynamics. -/
def gap (G : Network V E) (J : E → ℝ) (H : V → ℝ) : ℝ := 1 - secondEigenvalue G J H

omit [DecidableEq V] in
theorem weight_pos (G : Network V E) (J : E → ℝ) (H : V → ℝ) (σ : V → Bool) :
    0 < weight G J H σ :=
  exp_pos _

omit [Fintype V] in
theorem flip_flip (v : V) (σ : V → Bool) : flip v (flip v σ) = σ := by
  simp [flip, Function.update_idem, Function.update_eq_self]

theorem sum_flip (v : V) (g : (V → Bool) → ℝ) : ∑ σ, g (flip v σ) = ∑ σ, g σ :=
  Equiv.sum_comp (Function.Involutive.toPerm (flip v) (flip_flip v)) g

/-- The conditional expectation of `f` given all spins except the one at `v`, for the weight `W`. -/
def cond (W : (V → Bool) → ℝ) (v : V) : ((V → Bool) → ℝ) →ₗ[ℝ] ((V → Bool) → ℝ) where
  toFun f σ := (W σ * f σ + W (flip v σ) * f (flip v σ)) / (W σ + W (flip v σ))
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply]
    ring
  map_smul' a f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [Fintype V] in
theorem cond_apply (W : (V → Bool) → ℝ) (v : V) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    cond W v f σ = (W σ * f σ + W (flip v σ) * f (flip v σ)) / (W σ + W (flip v σ)) :=
  rfl

/-- The average of the single-site conditional expectations. -/
def scan (W : (V → Bool) → ℝ) : ((V → Bool) → ℝ) →ₗ[ℝ] ((V → Bool) → ℝ) :=
  (Fintype.card V : ℝ)⁻¹ • ∑ v, cond W v

theorem scan_apply (W f : (V → Bool) → ℝ) (σ : V → Bool) :
    scan W f σ = (Fintype.card V : ℝ)⁻¹ * ∑ v, cond W v f σ := by
  simp [scan]

theorem heatBath_eq_scan (G : Network V E) (J : E → ℝ) (H : V → ℝ) :
    heatBath G J H = scan (weight G J H) :=
  LinearMap.ext fun f ↦ funext fun σ ↦ (scan_apply (weight G J H) f σ).symm

/-- The eigenvalues of `scan W` on functions of mean zero. -/
def meanZeroEigenvalues (W : (V → Bool) → ℝ) : Set ℝ :=
  {t | ∃ f : (V → Bool) → ℝ, f ≠ 0 ∧ ∑ σ, W σ * f σ = 0 ∧ scan W f = t • f}

theorem secondEigenvalue_eq (G : Network V E) (J : E → ℝ) (H : V → ℝ) :
    secondEigenvalue G J H = sSup (meanZeroEigenvalues (weight G J H)) := by
  simp only [secondEigenvalue, meanZeroEigenvalues, heatBath_eq_scan]

theorem bddAbove_meanZeroEigenvalues (W : (V → Bool) → ℝ) : BddAbove (meanZeroEigenvalues W) :=
  ((Module.End.finite_hasEigenvalue (scan W)).subset fun t ht ↦ by
    obtain ⟨f, hf, _, h⟩ := ht
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr h, hf⟩).bddAbove

/-- Only the ratios of the weights matter. -/
theorem meanZeroEigenvalues_const_mul {κ : ℝ} (hκ : κ ≠ 0) (W : (V → Bool) → ℝ) :
    meanZeroEigenvalues (fun σ ↦ κ * W σ) = meanZeroEigenvalues W := by
  have hc : ∀ v : V, cond (fun σ ↦ κ * W σ) v = cond W v := fun v ↦
    LinearMap.ext fun f ↦ funext fun σ ↦ by
      simp only [cond_apply]
      rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add, mul_div_mul_left _ _ hκ]
  have hs : scan (fun σ : V → Bool ↦ κ * W σ) = scan W := by simp only [scan, hc]
  ext t
  simp only [meanZeroEigenvalues, hs, mul_assoc, ← mul_sum, mul_eq_zero, hκ, false_or]

section Positive

variable {W : (V → Bool) → ℝ} (hW : ∀ σ, 0 < W σ)

omit [Fintype V] in
theorem cond_flip (v : V) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    cond W v f (flip v σ) = cond W v f σ := by
  simp only [cond_apply, flip_flip]
  rw [add_comm (W (flip v σ) * _), add_comm (W (flip v σ))]

include hW

omit [Fintype V] in
theorem cond_of_invariant {v : V} {g : (V → Bool) → ℝ} (hg : ∀ σ, g (flip v σ) = g σ) :
    cond W v g = g := by
  funext σ
  have h := add_pos (hW σ) (hW (flip v σ))
  rw [cond_apply, hg, ← add_mul, mul_div_cancel_left₀ _ h.ne']

omit [Fintype V] in
theorem cond_cond (v : V) (f : (V → Bool) → ℝ) : cond W v (cond W v f) = cond W v f :=
  cond_of_invariant hW (cond_flip v f)

/-- Pairing with a function that does not depend on the spin at `v`. -/
theorem sum_mul_cond (v : V) {h : (V → Bool) → ℝ} (hh : ∀ σ, h (flip v σ) = h σ)
    (f : (V → Bool) → ℝ) : ∑ σ, W σ * h σ * cond W v f σ = ∑ σ, W σ * h σ * f σ := by
  have key : ∀ σ,
      W σ * h σ * cond W v f σ + W (flip v σ) * h (flip v σ) * cond W v f (flip v σ) =
        W σ * h σ * f σ + W (flip v σ) * h (flip v σ) * f (flip v σ) := by
    intro σ
    have := (add_pos (hW σ) (hW (flip v σ))).ne'
    rw [hh, cond_flip, cond_apply]
    field_simp
  have hs := sum_congr rfl fun σ (_ : σ ∈ univ) ↦ key σ
  have h1 := sum_flip v fun σ ↦ W σ * h σ * cond W v f σ
  have h2 := sum_flip v fun σ ↦ W σ * h σ * f σ
  simp only [sum_add_distrib] at hs h1 h2
  linarith

theorem sum_cond_mul_self (v : V) (f : (V → Bool) → ℝ) :
    ∑ σ, W σ * f σ * cond W v f σ = ∑ σ, W σ * cond W v f σ ^ 2 := by
  have h := sum_mul_cond hW v (cond_flip (W := W) v f) f
  calc ∑ σ, W σ * f σ * cond W v f σ
      = ∑ σ, W σ * cond W v f σ * f σ := sum_congr rfl fun σ _ ↦ by ring
    _ = ∑ σ, W σ * cond W v f σ * cond W v f σ := h.symm
    _ = ∑ σ, W σ * cond W v f σ ^ 2 := sum_congr rfl fun σ _ ↦ by ring

/-- A conditional expectation is a contraction. -/
theorem sum_cond_sq_le (v : V) (f : (V → Bool) → ℝ) :
    ∑ σ, W σ * cond W v f σ ^ 2 ≤ ∑ σ, W σ * f σ ^ 2 := by
  have h0 : 0 ≤ ∑ σ, W σ * (f σ - cond W v f σ) ^ 2 :=
    sum_nonneg fun σ _ ↦ mul_nonneg (hW σ).le (sq_nonneg _)
  have h1 : ∑ σ, W σ * (f σ - cond W v f σ) ^ 2 = ∑ σ, W σ * f σ ^ 2 -
      2 * ∑ σ, W σ * f σ * cond W v f σ + ∑ σ, W σ * cond W v f σ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ ↦ by ring
  rw [h1, sum_cond_mul_self hW] at h0
  linarith

theorem sum_cond_symm (v : V) (f g : (V → Bool) → ℝ) :
    ∑ σ, W σ * cond W v f σ * g σ = ∑ σ, W σ * f σ * cond W v g σ := by
  have h1 := sum_mul_cond hW v (cond_flip (W := W) v f) g
  have h2 := sum_mul_cond hW v (cond_flip (W := W) v g) f
  calc ∑ σ, W σ * cond W v f σ * g σ
      = ∑ σ, W σ * cond W v f σ * cond W v g σ := h1.symm
    _ = ∑ σ, W σ * cond W v g σ * cond W v f σ := sum_congr rfl fun σ _ ↦ by ring
    _ = ∑ σ, W σ * cond W v g σ * f σ := h2
    _ = ∑ σ, W σ * f σ * cond W v g σ := sum_congr rfl fun σ _ ↦ by ring

omit hW in
theorem sum_mul_scan (f g : (V → Bool) → ℝ) :
    ∑ σ, W σ * f σ * scan W g σ =
      (Fintype.card V : ℝ)⁻¹ * ∑ v, ∑ σ, W σ * f σ * cond W v g σ := by
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun σ _ ↦ by rw [scan_apply, ← mul_sum univ _ (W σ * f σ)]; ring

theorem sum_scan_symm (f g : (V → Bool) → ℝ) :
    ∑ σ, W σ * scan W f σ * g σ = ∑ σ, W σ * f σ * scan W g σ := by
  have h : ∑ σ, W σ * scan W f σ * g σ = ∑ σ, W σ * g σ * scan W f σ :=
    sum_congr rfl fun σ _ ↦ by ring
  rw [h, sum_mul_scan, sum_mul_scan]
  congr 1
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← sum_cond_symm hW]
  exact sum_congr rfl fun σ _ ↦ by ring

theorem scan_one [Nonempty V] : scan W 1 = (1 : (V → Bool) → ℝ) := by
  funext σ
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : ∀ v : V, cond W v 1 = 1 := fun v ↦ cond_of_invariant hW fun _ ↦ rfl
  simp [scan_apply, h, hn]

theorem sum_scan [Nonempty V] (f : (V → Bool) → ℝ) :
    ∑ σ, W σ * scan W f σ = ∑ σ, W σ * f σ := by
  have h := sum_scan_symm hW 1 f
  rw [scan_one hW] at h
  simpa using h.symm

/-- An upper bound on the Rayleigh quotient on mean-zero functions bounds the eigenvalues. -/
theorem le_of_mem_meanZeroEigenvalues {c : ℝ}
    (hc : ∀ f : (V → Bool) → ℝ, ∑ σ, W σ * f σ = 0 →
      ∑ σ, W σ * f σ * scan W f σ ≤ c * ∑ σ, W σ * f σ ^ 2)
    {t : ℝ} (ht : t ∈ meanZeroEigenvalues W) : t ≤ c := by
  obtain ⟨f, hf, h0, h⟩ := ht
  have hpos : 0 < ∑ σ, W σ * f σ ^ 2 := by
    obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hf
    exact sum_pos' (fun τ _ ↦ mul_nonneg (hW τ).le (sq_nonneg _))
      ⟨σ, mem_univ _, mul_pos (hW σ) (sq_pos_of_ne_zero hσ)⟩
  have heq : ∑ σ, W σ * f σ * scan W f σ = t * ∑ σ, W σ * f σ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [h, Pi.smul_apply, smul_eq_mul]
    ring
  exact le_of_mul_le_mul_right (heq ▸ hc f h0) hpos

/-- A mean-zero test function with a large Rayleigh quotient forces a large eigenvalue. -/
theorem exists_lt_mem_meanZeroEigenvalues [Nonempty V] {c : ℝ} {g : (V → Bool) → ℝ}
    (hg : ∑ σ, W σ * g σ = 0) (hc : c * ∑ σ, W σ * g σ ^ 2 < ∑ σ, W σ * g σ * scan W g σ) :
    ∃ t ∈ meanZeroEigenvalues W, c < t := by
  have hs : ∀ σ, √(W σ) ≠ 0 := fun σ ↦ (sqrt_pos.mpr (hW σ)).ne'
  let U : ((V → Bool) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (V → Bool) :=
    { toFun := fun f ↦ WithLp.toLp 2 fun σ ↦ √(W σ) * f σ
      invFun := fun x σ ↦ x σ / √(W σ)
      map_add' := fun f g ↦ by
        ext σ
        simp [mul_add]
      map_smul' := fun a f ↦ by
        ext σ
        simp [mul_left_comm]
      left_inv := fun f ↦ funext fun σ ↦ mul_div_cancel_left₀ _ (hs σ)
      right_inv := fun x ↦ by
        ext σ
        exact mul_div_cancel₀ _ (hs σ) }
  have hU : ∀ f h, inner ℝ (U f) (U h) = ∑ σ, W σ * f σ * h σ := by
    intro f h
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun σ _ ↦ ?_
    change (√(W σ) * h σ) * (√(W σ) * f σ) = W σ * f σ * h σ
    linear_combination f σ * h σ * mul_self_sqrt (hW σ).le
  let T := U.toLinearMap ∘ₗ scan W ∘ₗ U.symm.toLinearMap
  have hTU : ∀ f, T (U f) = U (scan W f) := fun f ↦ by simp [T]
  have hT : T.IsSymmetric := by
    intro x y
    obtain ⟨f, rfl⟩ := U.surjective x
    obtain ⟨h, rfl⟩ := U.surjective y
    rw [hTU, hTU, hU, hU, sum_scan_symm hW]
  let K := (ℝ ∙ U 1)ᗮ
  have hK : ∀ f, U f ∈ K ↔ ∑ σ, W σ * f σ = 0 := fun f ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hU]
    simp
  have hTK : ∀ x ∈ K, T x ∈ K := by
    intro x hx
    obtain ⟨f, rfl⟩ := U.surjective x
    rw [hTU, hK, sum_scan hW]
    exact (hK f).mp hx
  have hS : (T.restrict hTK).IsSymmetric := hT.restrict_invariant hTK
  let b := hS.eigenvectorBasis rfl
  let x : K := ⟨U g, (hK g).mpr hg⟩
  have hex : ∃ i, c < hS.eigenvalues rfl i := by
    by_contra! hle
    have hxx : inner ℝ x x = ∑ σ, W σ * g σ ^ 2 := by
      change inner ℝ (U g) (U g) = _
      rw [hU]
      exact sum_congr rfl fun σ _ ↦ by ring
    have hxSx : inner ℝ x (T.restrict hTK x) = ∑ σ, W σ * g σ * scan W g σ := by
      change inner ℝ (U g) (T (U g)) = _
      rw [hTU, hU]
    have hterm : ∀ i, inner ℝ (b i) (T.restrict hTK x) =
        hS.eigenvalues rfl i * inner ℝ (b i) x := fun i ↦ by
      rw [← hS (b i) x, hS.apply_eigenvectorBasis, inner_smul_left]
      simp [b]
    have hbound : inner ℝ x (T.restrict hTK x) ≤ c * inner ℝ x x := by
      rw [← b.sum_inner_mul_inner x (T.restrict hTK x), ← b.sum_inner_mul_inner x x, mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      rw [hterm, real_inner_comm (b i) x, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (hle i) (mul_self_nonneg _)
    rw [hxSx, hxx] at hbound
    exact absurd hbound (not_le.mpr hc)
  obtain ⟨i, hi⟩ := hex
  have hb : U (U.symm (b i)) = (b i : EuclideanSpace ℝ (V → Bool)) := U.apply_symm_apply _
  refine ⟨_, ⟨U.symm (b i), ?_, ?_, ?_⟩, hi⟩
  · intro h
    have h0 : (b i : EuclideanSpace ℝ (V → Bool)) = 0 := by rw [← hb, h, map_zero]
    exact b.orthonormal.ne_zero i (Subtype.ext h0)
  · rw [← hK, hb]
    exact (b i).2
  · apply U.injective
    rw [← hTU, map_smul, hb]
    exact congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)

end Positive

/-- Sanity check: the dynamics preserves the mean under the Gibbs measure. -/
theorem sum_weight_heatBath [Nonempty V] (G : Network V E) (J : E → ℝ) (H : V → ℝ)
    (f : (V → Bool) → ℝ) :
    ∑ σ, weight G J H σ * heatBath G J H f σ = ∑ σ, weight G J H σ * f σ := by
  rw [heatBath_eq_scan]
  exact sum_scan (weight_pos G J H) f

end StatMech.Glauber
