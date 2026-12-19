module

public import StatMech.RandomCurrent.FieldRate
public import StatMech.RandomCurrent.Magnetization
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity of Ising correlations and plus magnetization

Along a ray of coupling vectors the derivative of a spin product is a weighted sum
of two-observable covariances. Switching gives their signs in the ferromagnetic region.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

namespace FieldRate

variable {Ω : Type*} [Fintype Ω] (H S f g : Ω → ℝ) (r t : ℝ)

theorem mean_const_mul : mean H S (fun ω ↦ r * f ω) t = r * mean H S f t := by
  unfold mean moment
  simp only [← mul_left_comm r, ← mul_sum, mul_div_assoc]

theorem covariance_const_mul :
    covariance H S f (fun ω ↦ r * g ω) t = r * covariance H S f g t := by
  unfold covariance
  simp only [← mul_left_comm r, mean_const_mul, mul_sub]

end FieldRate

variable {V E : Type*} [Fintype E] (G : Network V E)

namespace Interpolation

open FieldRate

/-- Boltzmann log weight for the specified couplings. -/
def energy (J : E → ℝ) (σ : V → Bit) : ℝ :=
  ∑ e, J e * spin (pair (G.src e) (G.dst e) σ)

def along (L J : E → ℝ) (t : ℝ) (e : E) : ℝ := L e + t * J e

theorem weight_along (L J : E → ℝ) (t : ℝ) (σ : V → Bit) :
    spinWeight G (along L J t) σ = Real.exp (energy G L σ + t * energy G J σ) := by
  simp only [spinWeight, along, energy, pair, spin_add, add_mul, sum_add_distrib,
    mul_sum, mul_assoc]

variable [Fintype V] [DecidableEq V] [DecidableEq E] (L J : E → ℝ)
    (a : (V → Bit) → Bit) (ha : ∀ σ τ, a (σ + τ) = a σ + a τ)
include ha

theorem mean_eq_corr (t : ℝ) :
    mean (energy G L) (energy G J) (fun σ ↦ spin (a σ)) t = corr G (along L J t) a := by
  rw [corr_eq_spin G _ _ ha]
  simp only [mean, moment, weight_along, one_mul, mul_comm]

theorem covariance_eq (e : E) (t : ℝ) :
    covariance (energy G L) (energy G J) (fun σ ↦ spin (a σ))
        (fun σ ↦ J e * spin (pair (G.src e) (G.dst e) σ)) t =
      J e * (corr G (along L J t) (a + pair (G.src e) (G.dst e)) -
        corr G (along L J t) a * corr G (along L J t) (pair (G.src e) (G.dst e))) := by
  let p := pair (G.src e) (G.dst e)
  have hp : ∀ σ τ, p (σ + τ) = p σ + p τ :=
    fun σ τ ↦ add_add_add_comm (σ (G.src e)) (τ (G.src e)) (σ (G.dst e)) (τ (G.dst e))
  have hap : ∀ σ τ, (a + p) (σ + τ) = (a + p) σ + (a + p) τ := by
    intro σ τ
    simp only [Pi.add_apply, ha, hp, add_add_add_comm (a σ) (a τ) (p σ) (p τ)]
  rw [covariance_const_mul, covariance, ← mean_eq_corr G L J a ha,
    ← mean_eq_corr G L J p hp, ← mean_eq_corr G L J (a + p) hap]
  simp only [Pi.add_apply, spin_add, p]

/-- Differentiation along an arbitrary affine line of real coupling vectors. -/
theorem corr_deriv (t : ℝ) :
    HasDerivAt (fun s ↦ corr G (along L J s) a)
      (∑ e, J e * (corr G (along L J t) (a + pair (G.src e) (G.dst e)) -
        corr G (along L J t) a * corr G (along L J t) (pair (G.src e) (G.dst e)))) t := by
  have hd := mean_deriv (energy G L) (energy G J) (fun σ ↦ spin (a σ)) t
  have hc := covariance_sum (energy G L) (energy G J) (fun σ ↦ spin (a σ)) univ
    (fun e σ ↦ J e * spin (pair (G.src e) (G.dst e) σ)) t
  change covariance _ _ _ (energy G J) t = _ at hc
  rw [hc] at hd
  simp only [covariance_eq G L J a ha] at hd
  rw [← funext (mean_eq_corr G L J a ha)]
  exact hd

omit [DecidableEq V] in
theorem corr_monotoneOn (hL : ∀ e, 0 ≤ L e) (hJ : ∀ e, 0 ≤ J e) :
    MonotoneOn (fun s ↦ corr G (along L J s) a) (Set.Ici 0) := by
  have hd := corr_deriv G L J a ha
  exact monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) (by
      intro t ht
      rw [(hd t).deriv]
      have ht' : 0 ≤ t := interior_subset ht
      have hn : ∀ e, 0 ≤ along L J t e :=
        fun e ↦ add_nonneg (hL e) (mul_nonneg ht' (hJ e))
      refine sum_nonneg fun e _ ↦ mul_nonneg (hJ e) (sub_nonneg.mpr ?_)
      rw [mul_comm]
      simpa only [mask_univ] using corr_mul_le G hn univ (pair (G.src e) (G.dst e)) a)

end Interpolation

variable [Fintype V] [DecidableEq E]

/-- Griffiths monotonicity under an arbitrary pointwise increase of ferromagnetic
couplings. No additivity assumption is needed for sources with zero current mass. -/
theorem corr_mono_coupling {L J : E → ℝ} (hL : ∀ e, 0 ≤ L e) (h : L ≤ J)
    (a : (V → Bit) → Bit) : corr G L a ≤ corr G J a := by
  by_cases ha : ∀ σ τ, a (σ + τ) = a σ + a τ
  · have hm := Interpolation.corr_monotoneOn G L (J - L) a ha hL
      (fun e ↦ sub_nonneg.mpr (h e))
    have h₁ : Interpolation.along L (J - L) 1 = J := by
      funext e
      simp [Interpolation.along]
    have h₀ : Interpolation.along L (J - L) 0 = L := by
      funext e
      simp [Interpolation.along]
    simpa only [h₁, h₀] using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  · have hn : ∀ p, flux G p ≠ a := by
      rintro p rfl
      exact ha (flux_add_color G p)
    simp [corr, Z, hn]

/-- Monotonicity in inverse temperature for a fixed nonnegative interaction. -/
theorem corr_monotoneOn {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (a : (V → Bit) → Bit) :
    MonotoneOn (fun β ↦ corr G (fun e ↦ β * J e) a) (Set.Ici 0) :=
  fun _ hβ _ _ h ↦ corr_mono_coupling G (fun e ↦ mul_nonneg hβ (hJ e))
    (fun e ↦ mul_le_mul_of_nonneg_right h (hJ e)) a

namespace Box

variable {n : ℕ}

theorem fullCoupling_monotone (n : ℕ) : Monotone (fullCoupling n) := by
  intro s t h e
  cases e with
  | inl => exact h
  | inr x => exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (missing x))

theorem free_monotoneOn (x y : Vertex n) :
    MonotoneOn (fun β ↦ free β x y) (Set.Ici 0) :=
  fun _ hβ _ _ h ↦ corr_mono_coupling (graph n) (fun _ ↦ hβ) (fun _ ↦ h) (pair x y)

theorem plus_monotoneOn (x y : Vertex n) :
    MonotoneOn (fun β ↦ plus β x y) (Set.Ici 0) :=
  fun _ hβ _ _ h ↦ corr_mono_coupling (fullGraph n) (fullCoupling_nonneg hβ)
    (fullCoupling_monotone n h) (pair (some x) (some y))

theorem magnetization_monotoneOn (x : Vertex n) :
    MonotoneOn (fun β ↦ magnetization β x) (Set.Ici 0) :=
  fun _ hβ _ _ h ↦ corr_mono_coupling (fullGraph n) (fullCoupling_nonneg hβ)
    (fullCoupling_monotone n h) (pair (some x) none)

theorem spontaneous_monotoneOn : MonotoneOn spontaneous (Set.Ici 0) := by
  intro β hβ γ hγ h
  exact le_ciInf fun p ↦ (spontaneous_le hβ p.2).trans (magnetization_monotoneOn p.2 hβ hγ h)

end Box
end StatMech.RandomCurrent
