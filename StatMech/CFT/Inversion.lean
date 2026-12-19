module

public import StatMech.CFT.SquareCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Translation and inversion generate dilation covariance

Write a nonzero dilation factor as `-a²`. Three inversions interlaced with translations
by `a`, `-a⁻¹`, `a` then implement the dilation. An auxiliary translation avoids every
intermediate pole, including for configurations marking the origin.
-/
@[expose] public section
noncomputable section
open Filter
namespace StatMech.ThreeState

variable {F : Correlations} {n : ℕ}

private theorem dilation_away (ht : TranslationInvariant F) (hi : InversionCovariant F)
    (s : Fin n → Bool) (x : Fin n → ℂ) (hx : Function.Injective x) {a : ℂ} (ha : a ≠ 0)
    (hx₀ : ∀ i, x i ≠ 0) (hy₀ : ∀ i, (x i)⁻¹ + a ≠ 0) :
    F n s (fun i ↦ -(a ^ 2) * x i) =
      ↑(∏ _i : Fin n, ‖-(a ^ 2)‖ ^ ((-2 : ℝ) / 15)) * F n s x := by
  let y := fun i ↦ (x i)⁻¹ + a
  let z := fun i ↦ (y i)⁻¹ + -a⁻¹
  have hy : Function.Injective y := fun _ _ h ↦ hx (inv_injective (add_right_cancel h))
  have hz : Function.Injective z := fun _ _ h ↦ hy (inv_injective (add_right_cancel h))
  have hprod (i) : z i * y i * x i = -a⁻¹ := by
    unfold z
    rw [add_mul, inv_mul_cancel₀ (hy₀ i)]
    unfold y
    have hn := hx₀ i
    field_simp
    ring
  have hz₀ (i) : z i ≠ 0 := by
    intro h
    apply neg_ne_zero.mpr (inv_ne_zero ha)
    rw [← hprod i, h, zero_mul, zero_mul]
  have he : (fun i ↦ (z i)⁻¹ + a) = fun i ↦ -(a ^ 2) * x i := by
    funext i
    have hinv : (z i)⁻¹ = -a * (y i * x i) := by
      apply inv_eq_of_mul_eq_one_right
      rw [show z i * (-a * (y i * x i)) = -a * (z i * y i * x i) by ring,
        hprod, neg_mul_neg, mul_inv_cancel₀ ha]
    rw [hinv]
    unfold y
    rw [add_mul, inv_mul_cancel₀ (hx₀ i)]
    ring
  have hj (i) : ‖-(a ^ 2)‖ =
      (‖z i‖ ^ 2)⁻¹ * (‖y i‖ ^ 2)⁻¹ * (‖x i‖ ^ 2)⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← mul_pow, ← mul_pow, ← norm_mul, ← norm_mul, hprod,
      norm_neg, norm_pow, norm_neg, norm_inv, inv_pow, inv_inv]
  have step (u : Fin n → ℂ) (hu : Function.Injective u) (hu₀ : ∀ i, u i ≠ 0) (b : ℂ) :
      F n s (fun i ↦ (u i)⁻¹ + b) =
        ↑(∏ i, ((‖u i‖ ^ 2)⁻¹ : ℝ) ^ ((-2 : ℝ) / 15)) * F n s u := by
    rw [ht s (fun i ↦ (u i)⁻¹) (inv_injective.comp hu), hi s u hu hu₀]
  rw [← he, step z hz hz₀, step y hy hy₀, step x hx hx₀, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  rw [hj i, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]

/-- Dilation covariance follows algebraically, with no continuity hypothesis. -/
theorem DilationCovariant.of_inversion (ht : TranslationInvariant F)
    (hi : InversionCovariant F) : DilationCovariant F := by
  intro n s x hx c hc
  let a := (-c) ^ ((2 : ℂ)⁻¹)
  have he : -(a ^ 2) = c := by simp [a]
  have ha : a ≠ 0 := by
    intro h
    apply hc
    rw [← he, h]
    norm_num
  obtain ⟨b, hb⟩ := ((Set.finite_range fun i ↦ -x i).union
    (Set.finite_range fun i ↦ -a⁻¹ - x i)).exists_notMem
  let u := fun i ↦ x i + b
  have hu : Function.Injective u := fun _ _ h ↦ hx (add_right_cancel h)
  have hu₀ (i) : u i ≠ 0 := by
    intro h
    unfold u at h
    exact hb (Or.inl ⟨i, by linear_combination -h⟩)
  have hv₀ (i) : (u i)⁻¹ + a ≠ 0 := by
    intro h
    have h' : u i = -a⁻¹ := by
      rw [← inv_neg]
      apply inv_injective
      rw [inv_inv]
      exact eq_neg_of_add_eq_zero_left h
    unfold u at h'
    exact hb (Or.inr ⟨i, by linear_combination -h'⟩)
  have hd := dilation_away ht hi s u hu ha hu₀ hv₀
  have hcx : Function.Injective (fun i ↦ c * x i) :=
    fun _ _ h ↦ hx (mul_left_cancel₀ hc h)
  simp only [he, u, mul_add, ht s _ hcx, ht s x hx] at hd
  exact hd

/-- Translation invariance and covariance under a single inversion suffice. -/
theorem MobiusCovariant.of_inversion (ht : TranslationInvariant F)
    (hi : InversionCovariant F) : MobiusCovariant F :=
  MobiusCovariant.of_generators ht hi (DilationCovariant.of_inversion ht hi)

namespace SquareBox
open SpinExhaustion

/-- A vanishing inversion error gives full covariance of every continuous square-mesh
subsequential limit. Translation invariance comes from the square discretization. -/
theorem mobiusCovariant {a : ℕ → ℝ} {ha : ∀ k, 0 < a k} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hc : ContinuousSpins F)
    (ht : MeshLimit ((fun k ↦ volumeLimit (mesh a ha k)) ∘ φ) F)
    (he : AsymptoticInversion (fun k ↦ volumeLimit (mesh a ha k))) : MobiusCovariant F :=
  MobiusCovariant.of_inversion (translationInvariant hφ hc ht) (he.covariant hφ ht)

end SquareBox

end StatMech.ThreeState
