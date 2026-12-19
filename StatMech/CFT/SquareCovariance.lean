module

public import StatMech.CFT.MobiusForms
public import StatMech.Potts.SquareBox
public import StatMech.Potts.MeshCompactness
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Translation invariance and Möbius covariance of square-mesh limits

For a fixed tuple, every lattice translation lies in the closure of an open set of
translations preserving its moment. Baire's theorem gives a dense set of translations
preserving the moment infinitely often along any mesh subsequence. Thus continuity of a
pointwise limit suffices, without any control over moving marked points.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState

def TranslationInvariant (F : Correlations) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x → ∀ b : ℂ,
    F n s (fun i ↦ x i + b) = F n s x

def InversionCovariant (F : Correlations) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    (∀ i, x i ≠ 0) → F n s (fun i ↦ (x i)⁻¹) =
      ↑(∏ i, ((‖x i‖ ^ 2)⁻¹ : ℝ) ^ ((-2 : ℝ) / 15)) * F n s x

def DilationCovariant (F : Correlations) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x → ∀ a : ℂ, a ≠ 0 →
    F n s (fun i ↦ a * x i) = ↑(∏ _i : Fin n, ‖a‖ ^ ((-2 : ℝ) / 15)) * F n s x

def AsymptoticInversion (B : ℕ → Correlations) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    (∀ i, x i ≠ 0) → Tendsto (fun k ↦ B k n s (fun i ↦ (x i)⁻¹) -
      ↑(∏ i, ((‖x i‖ ^ 2)⁻¹ : ℝ) ^ ((-2 : ℝ) / 15)) * B k n s x) atTop (𝓝 0)

variable {F : Correlations} {φ : ℕ → ℕ}

theorem AsymptoticInversion.covariant {B : ℕ → Correlations} (he : AsymptoticInversion B)
    (hφ : Tendsto φ atTop atTop) (ht : MeshLimit (B ∘ φ) F) : InversionCovariant F := by
  intro n s x hx hn
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique
    ((ht s _ (inv_injective.comp hx)).sub ((ht s x hx).const_mul _)) ((he s x hx hn).comp hφ)

/-- Affine maps and maps with a pole are treated separately so no intermediate
configuration meets the pole of an inversion. -/
theorem MobiusCovariant.of_generators (ht : TranslationInvariant F)
    (hi : InversionCovariant F) (hd : DilationCovariant F) : MobiusCovariant F := by
  intro n s x hx m hm
  by_cases hc : m.c = 0
  · have h := m.det_ne
    rw [hc, mul_zero, sub_zero] at h
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp h
    have hq := div_ne_zero ha hb
    have hj (z) : m.jac z = ‖m.a / m.d‖ := by
      simp only [Mobius.jac, Mobius.denom, hc, mul_zero, sub_zero, zero_mul, zero_add,
        norm_mul, norm_div]
      field_simp
    have he : m.apply ∘ x = fun i ↦ m.a / m.d * x i + m.b / m.d := by
      funext i
      simp only [Function.comp_apply, Mobius.apply, Mobius.denom, hc, zero_mul, zero_add]
      ring
    rw [he, ht s _ (fun i j h ↦ hx (mul_left_cancel₀ hq h)), hd s x hx _ hq]
    simp only [hj]
  let q := -(m.a * m.d - m.b * m.c) / m.c
  have hq : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr m.det_ne) hc
  let y := fun i ↦ m.c * x i + m.d
  have hy : Function.Injective y := fun _ _ h ↦ hx (mul_left_cancel₀ hc (add_right_cancel h))
  have he : m.apply ∘ x = fun i ↦ q * (y i)⁻¹ + m.a / m.c := by
    funext i
    have hn := hm i
    unfold Mobius.denom at hn
    simp only [Function.comp_apply, Mobius.apply, Mobius.denom, q, y]
    rw [div_eq_iff hn, add_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one]
    field_simp
    ring
  have hj (i) : m.jac (x i) = ‖q‖ * (‖y i‖ ^ 2)⁻¹ * ‖m.c‖ := by
    simp only [Mobius.jac, q, norm_div, norm_neg, y, Mobius.denom]
    field_simp
  have hu : Function.Injective (fun i ↦ q * (y i)⁻¹) :=
    fun _ _ h ↦ hy (inv_injective (mul_left_cancel₀ hq h))
  have hv : Function.Injective (fun i ↦ m.c * x i) :=
    fun _ _ h ↦ hx (mul_left_cancel₀ hc h)
  rw [he, ht s _ hu, hd s (fun i ↦ (y i)⁻¹) (inv_injective.comp hy) _ hq]
  rw [hi s y hy hm]
  unfold y
  rw [ht s _ hv, hd s x hx _ hc]
  have hw (i) : m.jac (x i) ^ ((-2 : ℝ) / 15) = ‖q‖ ^ ((-2 : ℝ) / 15) *
      ((‖y i‖ ^ 2)⁻¹ : ℝ) ^ ((-2 : ℝ) / 15) * ‖m.c‖ ^ ((-2 : ℝ) / 15) := by
    rw [hj, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  simp only [hw, Finset.prod_mul_distrib, Complex.ofReal_mul, mul_assoc, y]

namespace SquareBox
open SpinExhaustion

private theorem floor_stable {f : ℂ → ℝ} {u : ℂ} {v : ℝ → ℂ}
    (hf : Continuous f) (hv : Tendsto v (𝓝[>] 0) (𝓝 u))
    (hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f u < f (v ε)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 (v ε), ⌊f z⌋ = ⌊f u⌋ := by
  filter_upwards [hi, ((hf.tendsto u).comp hv).eventually
    (gt_mem_nhds (Int.lt_floor_add_one _))] with ε hlo hhi
  filter_upwards [(hf.tendsto (v ε)).eventually (lt_mem_nhds hlo),
    (hf.tendsto (v ε)).eventually (gt_mem_nhds hhi)] with z h h'
  exact Int.floor_eq_iff.mpr ⟨(Int.floor_le _).trans h.le, h'⟩

private theorem cell_stable (k : ℕ) (x u : ℂ) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 (u + ε + ε * Complex.I),
      cell k (x + z) = cell k (x + u) := by
  let v := fun ε : ℝ ↦ u + ε + ε * Complex.I
  have hv : Tendsto v (𝓝[>] 0) (𝓝 u) := by
    simpa [v] using (show Continuous v by unfold v; fun_prop).continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  have hr := floor_stable (f := fun z ↦ (k + 1 : ℝ) * (x + z).re) (by fun_prop) hv
    (by
      filter_upwards [self_mem_nhdsWithin] with ε h
      apply mul_lt_mul_of_pos_left _ (by positivity)
      simp [v, add_assoc, show 0 < ε from h])
  have hi := floor_stable (f := fun z ↦ (k + 1 : ℝ) * (x + z).im) (by fun_prop) hv
    (by
      filter_upwards [self_mem_nhdsWithin] with ε h
      apply mul_lt_mul_of_pos_left _ (by positivity)
      simp [v, add_assoc, show 0 < ε from h])
  filter_upwards [hr, hi] with ε hre him
  filter_upwards [hre, him] with z hz hw
  exact Prod.ext hz hw

variable {a : ℕ → ℝ} {ha : ∀ k, 0 < a k} {n : ℕ}

private theorem volume_cell (k : ℕ) (s : Fin n → Bool) (x y : Fin n → ℂ)
    (h : ∀ i, cell k (x i) = cell k (y i)) :
    volumeLimit (mesh a ha k) n s x = volumeLimit (mesh a ha k) n s y := by
  apply tendsto_nhds_unique ((nested a ha k).tendsto s x)
  refine ((nested a ha k).tendsto s y).congr' (Eventually.of_forall fun r ↦ ?_)
  have he : (mesh a ha k r).site ∘ y = (mesh a ha k r).site ∘ x :=
    funext fun i ↦ congrArg (mark r) (h i).symm
  simp only [SpinMesh.moment, he]

private theorem closure_shifts (k : ℕ) (s : Fin n → Bool) (x : Fin n → ℂ) (p : ℤ × ℤ) :
    squarePoint k p ∈ closure (interior {u : ℂ |
      volumeLimit (mesh a ha k) n s (fun i ↦ x i + u) = volumeLimit (mesh a ha k) n s x}) := by
  let u := squarePoint k p
  let v := fun ε : ℝ ↦ u + ε + ε * Complex.I
  have hv : Tendsto v (𝓝[>] 0) (𝓝 u) := by
    simpa [v] using (show Continuous v by unfold v; fun_prop).continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  apply mem_closure_of_tendsto hv
  filter_upwards [eventually_all.mpr (fun i ↦ cell_stable k (x i) u)] with ε h
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [eventually_all.mpr h] with z hz
  exact (volume_cell k s _ (fun i ↦ x i + u) hz).trans (volume_translate a ha k s x p)

/-- Lattice translations and pointwise convergence suffice for exact invariance of every
continuous subsequential limit under arbitrary translations of the plane. -/
theorem translationInvariant (hφ : Tendsto φ atTop atTop) (hc : ContinuousSpins F)
    (ht : MeshLimit ((fun k ↦ volumeLimit (mesh a ha k)) ∘ φ) F) : TranslationInvariant F := by
  intro n s x hx b
  let y (u : ℂ) := fun i ↦ x i + u
  have hy (u : ℂ) : Function.Injective (y u) := fun _ _ h ↦ hx (add_right_cancel h)
  let U (k : ℕ) := interior {u | volumeLimit (mesh a ha k) n s (y u) =
    volumeLimit (mesh a ha k) n s x}
  let V (N : ℕ) := ⋃ k ≥ N, U (φ k)
  have ho (N) : IsOpen (V N) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_interior
  have hd (N) : Dense (V N) := by
    intro u
    apply isClosed_closure.mem_of_tendsto ((squareSnap_tendsto u).comp hφ)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hs : U (φ k) ⊆ V N := Set.subset_iUnion₂ (s := fun j _ ↦ U (φ j)) k hk
    exact closure_mono hs (closure_shifts (φ k) s x (cell (φ k) u))
  have hcont : Continuous (fun u ↦ F n s (y u)) :=
    (hc s).comp_continuous (show Continuous y by unfold y; fun_prop) hy
  refine closure_minimal ?_ (isClosed_eq hcont (continuous_const (y := F n s x)))
    (dense_iInter_of_isOpen_nat ho hd b)
  intro u hu
  apply sub_eq_zero.mp
  refine isClosed_singleton.mem_of_frequently_of_tendsto ?_
    ((ht s _ (hy u)).sub (ht s x hx))
  apply frequently_atTop.mpr
  intro N
  obtain ⟨k, hk, hku⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hu N)
  exact ⟨k, hk, sub_eq_zero.mpr (interior_subset hku)⟩

end SquareBox

end StatMech.ThreeState
