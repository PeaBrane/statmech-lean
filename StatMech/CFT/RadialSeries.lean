module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Damped radial expansions

The convergence step of (7.7). A label has two nonnegative descendant levels and one
of finitely many primary sectors. The geometric majorant needs only a uniform bound
on individual components, regardless of the dimensions of the joint eigenspaces.
The spectral support and action of dilation and rotation are inputs.
-/
@[expose] public section
noncomputable section
namespace StatMech.RadialSeries

variable {S ι H : Type*} {ρ C : ℝ}

/-- All angles and all positive radii up to a fixed cutoff. -/
def strip (ρ : ℝ) : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.1 ≤ ρ}

/-- Joint energy and spin at the two descendant levels. -/
def joint (h j : S → ℝ) (a : S × ℕ × ℕ) : ℝ × ℝ :=
  (h a.1 + a.2.1 + a.2.2, j a.1 + a.2.1 - a.2.2)

/-- Radial dilation and rotation on a single eigenspace. -/
def factor (e j : ℝ) (x : ℝ × ℝ) : ℂ :=
  ↑(x.1 ^ e) * Complex.exp (↑(j * x.2) * Complex.I)

theorem norm_factor {x : ℝ × ℝ} (hx : 0 < x.1) (e j : ℝ) :
    ‖factor e j x‖ = x.1 ^ e := by
  rw [factor, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]

/-- The majorant is a product of two geometric series, repeated once per sector. -/
theorem summable_majorant [Finite S] (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (C : ℝ) :
    Summable (fun a : S × ℕ × ℕ ↦ (ρ ^ a.2.1 * ρ ^ a.2.2) * C) := by
  have hg := summable_geometric_of_lt_one hρ hρ'
  have hp := hg.mul_of_nonneg hg (fun n ↦ pow_nonneg hρ n) (fun n ↦ pow_nonneg hρ n)
  have hs : Summable (fun _ : S ↦ (1 : ℝ)) := Summable.of_finite
  have ht := hs.mul_of_nonneg hp (fun _ ↦ zero_le_one)
    (fun a ↦ mul_nonneg (pow_nonneg hρ a.1) (pow_nonneg hρ a.2))
  simpa only [one_mul] using ht.mul_right C

section Components

variable [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {E J : ι → ℝ} {v : ι → H}

def term (E J : ι → ℝ) (v : ι → H) (i : ι) (x : ℝ × ℝ) : H :=
  factor (E i) (J i) x • v i

theorem norm_term_le {x : ℝ × ℝ} (hx : x ∈ strip ρ) (hρ : ρ < 1) (i : ι)
    {m n : ℕ} (he : (m : ℝ) + n ≤ E i) (hv : ‖v i‖ ≤ C) :
    ‖term E J v i x‖ ≤ (ρ ^ m * ρ ^ n) * C := by
  rw [term, norm_smul, norm_factor hx.1]
  have h₀ := hx.1.le.trans hx.2
  have hpow : x.1 ^ E i ≤ ρ ^ m * ρ ^ n := by
    refine (Real.rpow_le_rpow_of_exponent_ge hx.1 (hx.2.trans hρ.le) he).trans ?_
    rw [Real.rpow_add hx.1, Real.rpow_natCast, Real.rpow_natCast]
    exact mul_le_mul (pow_le_pow_left₀ hx.1.le hx.2 m) (pow_le_pow_left₀ hx.1.le hx.2 n)
      (pow_nonneg hx.1.le n) (pow_nonneg h₀ m)
  exact mul_le_mul hpow hv (norm_nonneg _) (mul_nonneg (pow_nonneg h₀ m) (pow_nonneg h₀ n))

/-- Uniform convergence of both the vector series and the series of norms. Finite
partial sums are ordered by inclusion, so no choice of enumeration is involved. -/
theorem uniform [Finite S] [CompleteSpace H] (hρ : 0 < ρ) (hρ' : ρ < 1)
    (k : ι ↪ S × ℕ × ℕ) (he : ∀ i, ((k i).2.1 : ℝ) + (k i).2.2 ≤ E i)
    (hv : ∀ i, ‖v i‖ ≤ C) (J : ι → ℝ) :
    SummableUniformlyOn (term E J v) (strip ρ) ∧
      SummableUniformlyOn (fun i x ↦ ‖term E J v i x‖) (strip ρ) := by
  have hu := (summable_majorant (S := S) hρ.le hρ' C).comp_injective k.injective
  have hm := fun i x (hx : x ∈ strip ρ) ↦
    norm_term_le (J := J) hx hρ' i (he i) (hv i)
  constructor
  · exact summableUniformlyOn_iff_hasSumUniformlyOn.mpr
      (hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr (tendstoUniformlyOn_tsum hu hm))
  · refine summableUniformlyOn_iff_hasSumUniformlyOn.mpr
      (hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr (tendstoUniformlyOn_tsum hu ?_))
    intro i x hx
    rw [norm_norm]
    exact hm i x hx

end Components

variable [Finite S] {h j : S → ℝ} {σ : Set (ℝ × ℝ)}
variable [NormedAddCommGroup H]

/-- A term indexed by a distinct joint eigenvalue, with all multiplicities combined. -/
abbrev spectralTerm [NormedSpace ℂ H] (v : σ → H) :=
  term (fun i : σ ↦ i.val.1) (fun i : σ ↦ i.val.2) v

/-- Different sectors can yield the same joint eigenvalue. Choose just one witnessing
label for each pair to bound the series over the actual spectrum. -/
theorem uniform_spectrum [NormedSpace ℂ H] [CompleteSpace H] (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hh : ∀ s, 0 ≤ h s) (hs : σ ⊆ Set.range (joint h j))
    {v : σ → H} (hv : ∀ i, ‖v i‖ ≤ C) :
    SummableUniformlyOn (spectralTerm v) (strip ρ) ∧
      SummableUniformlyOn (fun i x ↦ ‖spectralTerm v i x‖) (strip ρ) := by
  choose a ha using fun i : σ ↦ hs i.property
  have hi : Function.Injective a := by
    intro i l hil
    exact Subtype.ext (by rw [← ha i, ← ha l, hil])
  refine uniform hρ hρ' ⟨a, hi⟩ ?_ hv _
  intro i
  have he := congrArg Prod.fst (ha i)
  exact (add_le_add_left (le_add_of_nonneg_left (hh (a i).1)) _).trans_eq he

section Spectral

variable [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : σ → Submodule ℂ H) [∀ i, (K i).HasOrthogonalProjection]

/-- Formula (7.7) in operator norm. It suffices to know the action on each eigenspace
and density of their span. No prior expansion of an arbitrary vector is needed. -/
theorem operator_expansion (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hh : ∀ s, 0 ≤ h s) (hs : σ ⊆ Set.range (joint h j))
    (ho : Pairwise fun i l ↦ K i ≤ (K l).orthogonal)
    (hd : Dense (Submodule.span ℂ (⋃ i, (K i : Set H)) : Set H))
    (U : ℝ × ℝ → H →L[ℂ] H)
    (hU : ∀ x ∈ strip ρ, ∀ i, ∀ v ∈ K i, U x v = factor i.val.1 i.val.2 x • v) :
    HasSumUniformlyOn (spectralTerm fun i ↦ (K i).starProjection) U (strip ρ) ∧
      SummableUniformlyOn (fun i x ↦ ‖spectralTerm (fun l ↦ (K l).starProjection) i x‖)
        (strip ρ) := by
  obtain ⟨hsum, hnorm⟩ :=
    uniform_spectrum hρ hρ' hh hs (fun i ↦ (K i).starProjection_norm_le)
  refine ⟨hsum.hasSumUniformlyOn.congr_right ?_, hnorm⟩
  intro x hx
  apply ContinuousLinearMap.ext_on hd
  intro v hv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
  change (ContinuousLinearMap.apply ℂ H v)
    (∑' l, spectralTerm (fun k ↦ (K k).starProjection) l x) = U x v
  rw [(ContinuousLinearMap.apply ℂ H v).map_tsum (hsum.summable hx), tsum_eq_single i]
  · rw [ContinuousLinearMap.apply_apply, spectralTerm, term, smul_apply,
      Submodule.starProjection_eq_self_iff.mpr hi, hU x hx i v hi]
  · intro l hl
    rw [ContinuousLinearMap.apply_apply, spectralTerm, term, smul_apply,
      (K l).starProjection_apply_eq_zero_iff.mpr (ho hl.symm hi), smul_zero]

/-- Apply the expansion to any vector and then any bounded linear map. The identity
gives (7.7) itself. A scalar functional gives the corresponding exterior pairing. -/
theorem mapped_expansion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hh : ∀ s, 0 ≤ h s) (hs : σ ⊆ Set.range (joint h j))
    (ho : Pairwise fun i l ↦ K i ≤ (K l).orthogonal)
    (hd : Dense (Submodule.span ℂ (⋃ i, (K i : Set H)) : Set H))
    (U : ℝ × ℝ → H →L[ℂ] H)
    (hU : ∀ x ∈ strip ρ, ∀ i, ∀ v ∈ K i, U x v = factor i.val.1 i.val.2 x • v)
    (v : H) (L : H →L[ℂ] F) :
    HasSumUniformlyOn (spectralTerm fun i ↦ L ((K i).starProjection v))
      (fun x ↦ L (U x v)) (strip ρ) ∧
    SummableUniformlyOn (fun i x ↦ ‖spectralTerm (fun l ↦ L ((K l).starProjection v)) i x‖)
      (strip ρ) := by
  have hv : ∀ i, ‖L ((K i).starProjection v)‖ ≤ ‖L‖ * ‖v‖ := fun i ↦
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((K i).norm_starProjection_apply_le v)
      (norm_nonneg L))
  obtain ⟨hsum, hnorm⟩ := uniform_spectrum hρ hρ' hh hs hv
  refine ⟨hsum.hasSumUniformlyOn.congr_right ?_, hnorm⟩
  intro x hx
  have hu := (operator_expansion K hρ hρ' hh hs ho hd U hU).1.hasSum hx
  have he := L.hasSum ((ContinuousLinearMap.apply ℂ H v).hasSum hu)
  apply HasSum.tsum_eq
  apply he.congr_fun
  intro i
  rw [ContinuousLinearMap.apply_apply, spectralTerm, spectralTerm, term, term, smul_apply, map_smul]

end Spectral
end StatMech.RadialSeries
