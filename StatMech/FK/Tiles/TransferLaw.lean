module

public import StatMech.FK.Tiles.TraceLimit
public import StatMech.FK.Tiles.WindingDensity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local limits under changes of torus law

Average a cylinder test over even translates. The squared error at each fixed window is another
cylinder test, so the reference local limit determines its expectation. Decay of the plane
variance and a uniform L² comparison then transfer the local limit to the new law.

For the two empty laws we prove translation invariance by reindexing arrows. The reference
local limit and the plane variance estimate are separate inputs. The unprojected arrow law
also uses uniform passage tails on the seam patches. The resulting `capCylinders` and
`arrowCylinders` supply the two window limits for `TorusStencil.Dominated.of_traces`.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Classical
open scoped Topology
namespace StatMech.Tiles.LocalLaw

/-- Plane switch configurations. -/
abbrev Plane := ℤ × ℤ → Bool

/-- Real observables determined by the switches on some finite set of tiles. -/
def IsCylinder (f : Plane → ℝ) : Prop :=
  ∃ s : Finset (ℤ × ℤ), ∀ ω η : Plane, (∀ x ∈ s, ω x = η x) → f ω = f η

/-- Periodic extension of a torus configuration to the plane. -/
def periodic {m : ℕ} (σ : Tile m → Bool) : Plane := fun x ↦ σ (x.1, x.2)

/-- Translate by twice a lattice vector to preserve checkerboard colours. -/
def translate (i : ℕ × ℕ) (x : ℤ × ℤ) : ℤ × ℤ := (x.1 + 2 * i.1, x.2 + 2 * i.2)

/-- Indices of the averaging square, including the origin even for H = 0. -/
def window (H : ℕ) := range (H + 1) ×ˢ range (H + 1)

/-- Average over the square of even translates with offsets from 0 through 2H in each axis. -/
def average (H : ℕ) (f : Plane → ℝ) (ω : Plane) : ℝ :=
  (∑ i ∈ window H, f (ω ∘ translate i)) / (window H).card

theorem IsCylinder.sq_average {f : Plane → ℝ} (hf : IsCylinder f) (H : ℕ) (a : ℝ) :
    IsCylinder fun ω ↦ (average H f ω - a) ^ 2 := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨(window H).biUnion fun i ↦ s.image (translate i), fun ω η h ↦ ?_⟩
  have eq : average H f ω = average H f η := by
    unfold average
    congr 1
    refine sum_congr rfl fun i hi ↦ hs _ _ fun x hx ↦ ?_
    exact h _ (mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ hx⟩)
  exact congrArg (fun y ↦ (y - a) ^ 2) eq

/-- Mean square convergence of the even averages under the plane law. -/
def VarianceDecay (ν : (Plane → ℝ) → ℝ) : Prop :=
  ∀ f, IsCylinder f →
    Tendsto (fun H ↦ ν fun ω ↦ (average H f ω - ν f) ^ 2) atTop (𝓝 0)

variable {α : Type*}

/-- Local convergence along a family of tori, tested on all real cylinder functions. -/
def Converges (l : Filter α) (M : α → ℕ)
    (μ : (i : α) → ((Tile (M i) → Bool) → ℝ) → ℝ) (ν : (Plane → ℝ) → ℝ) : Prop :=
  ∀ f, IsCylinder f → Tendsto (fun i ↦ μ i (f ∘ periodic)) l (𝓝 (ν f))

variable {m : ℕ}

/-- The permutation of switches induced by a translation of the torus. -/
def shift (v : Tile m) : Equiv.Perm (Tile m → Bool) :=
  Equiv.arrowCongr (Equiv.addRight v).symm (Equiv.refl Bool)

/-- Translation invariance of a weight on switches. -/
def Invariant (p : (Tile m → Bool) → ℝ) : Prop := ∀ v σ, p (shift v σ) = p σ

private theorem periodic_shift (σ : Tile m → Bool) (i : ℕ × ℕ) :
    periodic (shift (2 * i.1, 2 * i.2) σ) = periodic σ ∘ translate i := by
  funext x
  change σ ((x.1 : ZMod m) + 2 * i.1, (x.2 : ZMod m) + 2 * i.2) =
    σ (((x.1 + 2 * i.1 : ℤ) : ZMod m), ((x.2 + 2 * i.2 : ℤ) : ZMod m))
  simp

variable [NeZero m] {p : (Tile m → Bool) → ℝ}

/-- Finite weighted mean. The weights include the normalizing constant. -/
def mean (p X : (Tile m → Bool) → ℝ) : ℝ := ∑ σ, p σ * X σ

theorem Invariant.mean_average (h : Invariant p) (H : ℕ) (f : Plane → ℝ) :
    mean p (average H f ∘ periodic) = mean p (f ∘ periodic) := by
  have hs (i : ℕ × ℕ) :
      ∑ σ, p σ * f (periodic σ ∘ translate i) = mean p (f ∘ periodic) := by
    let v : Tile m := (2 * i.1, 2 * i.2)
    refine Eq.trans ?_ (Equiv.sum_comp (shift v) (fun σ ↦ p σ * f (periodic σ)))
    exact sum_congr rfl fun σ _ ↦ by rw [h, periodic_shift]
  have hn : (window H).Nonempty := ⟨(0, 0), by simp [window]⟩
  have hp : ((window H).card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  simp only [mean, Function.comp_apply, average, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  simp_rw [hs]
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hp]
  rfl

/-- Cauchy–Schwarz for a density with bounded second moment under a finite reference law. -/
theorem mean_abs_le_of_density {q ρ : (Tile m → Bool) → ℝ} {B : ℝ}
    (hq : ∀ σ, 0 ≤ q σ) (hρ : mean q (fun σ ↦ ρ σ ^ 2) ≤ B) (X : (Tile m → Bool) → ℝ) :
    mean (fun σ ↦ q σ * ρ σ) (fun σ ↦ |X σ|) ≤ √B * √(mean q fun σ ↦ X σ ^ 2) := by
  have hx : 0 ≤ mean q (fun σ ↦ X σ ^ 2) :=
    sum_nonneg fun σ _ ↦ mul_nonneg (hq σ) (sq_nonneg _)
  rw [← sqrt_mul' _ hx]
  apply le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hρ hx)
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun σ _ ↦ mul_nonneg (hq σ) (sq_nonneg _))
    (fun σ _ ↦ mul_nonneg (hq σ) (sq_nonneg _)) fun σ _ ↦ ?_
  rw [mul_pow, sq_abs]
  exact le_of_eq (by ring)

/-- The error for the tilted law is controlled by the reference second moment at any window. -/
theorem mean_error_le {μ : ((Tile m → Bool) → ℝ) → ℝ} {C : ℝ}
    (hp : ∀ σ, 0 ≤ p σ) (hn : ∑ σ, p σ = 1) (hi : Invariant p)
    (hb : ∀ X : (Tile m → Bool) → ℝ, mean p (fun σ ↦ |X σ|) ≤ C * √(μ fun σ ↦ X σ ^ 2))
    (f : Plane → ℝ) (a : ℝ) (H : ℕ) :
    |mean p (f ∘ periodic) - a| ≤ C * √(μ fun σ ↦ (average H f (periodic σ) - a) ^ 2) := by
  rw [← hi.mean_average H]
  have e : mean p (average H f ∘ periodic) - a =
      ∑ σ, p σ * (average H f (periodic σ) - a) := by
    simp only [mean, Function.comp_apply, mul_sub, sum_sub_distrib, ← sum_mul, hn, one_mul]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hb fun σ ↦ average H f (periodic σ) - a))
  exact sum_le_sum fun σ _ ↦ by rw [abs_mul, abs_of_nonneg (hp σ)]

variable {M : α → ℕ} [∀ i, NeZero (M i)] {l : Filter α} {ν : (Plane → ℝ) → ℝ}

/-- Transfer of local convergence by a uniform L² test bound. The volume limit only needs
to hold at each fixed window. The window may then grow without any uniform convergence rate. -/
theorem Converges.transfer {μ : (i : α) → ((Tile (M i) → Bool) → ℝ) → ℝ}
    (hμ : Converges l M μ ν) (hv : VarianceDecay ν)
    {p : (i : α) → (Tile (M i) → Bool) → ℝ} {C : ℝ}
    (hp : ∀ᶠ i in l, (∀ σ, 0 ≤ p i σ) ∧ ∑ σ, p i σ = 1 ∧ Invariant (p i))
    (hb : ∀ᶠ i in l, ∀ X : (Tile (M i) → Bool) → ℝ,
      mean (p i) (fun σ ↦ |X σ|) ≤ C * √(μ i fun σ ↦ X σ ^ 2)) :
    Converges l M (fun i ↦ mean (p i)) ν := by
  intro f hf
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h := ((hv f hf).sqrt.const_mul C)
  rw [sqrt_zero, mul_zero] at h
  obtain ⟨H, hH⟩ := (h.eventually (gt_mem_nhds hε)).exists
  have hlim := (hμ _ (hf.sq_average H (ν f))).sqrt.const_mul C
  filter_upwards [hp, hb, hlim.eventually (gt_mem_nhds hH)] with i hi hb' he
  rw [Real.dist_eq]
  exact (mean_error_le hi.1 hi.2.1 hi.2.2 hb' f (ν f) H).trans_lt he

/-- A uniform second moment of the density suffices for transfer. Only the changed law
needs to be translation invariant. -/
theorem Converges.of_density {q ρ : (i : α) → (Tile (M i) → Bool) → ℝ} {B : ℝ}
    (hμ : Converges l M (fun i ↦ mean (q i)) ν) (hv : VarianceDecay ν)
    (h : ∀ᶠ i in l, (∀ σ, 0 ≤ q i σ) ∧ (∀ σ, 0 ≤ ρ i σ) ∧ mean (q i) (ρ i) = 1 ∧
      Invariant (fun σ ↦ q i σ * ρ i σ) ∧ mean (q i) (fun σ ↦ ρ i σ ^ 2) ≤ B) :
    Converges l M (fun i ↦ mean fun σ ↦ q i σ * ρ i σ) ν := by
  apply hμ.transfer hv (C := √B)
  · filter_upwards [h] with i hi
    obtain ⟨hq, hρ, hn, hi, -⟩ := hi
    exact ⟨fun σ ↦ mul_nonneg (hq σ) (hρ σ), hn, hi⟩
  filter_upwards [h] with i hi
  exact mean_abs_le_of_density hi.1 hi.2.2.2.2

open Diagram

private def flagShift (v : Tile m) : Equiv.Perm (Flag m) :=
  Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)

omit [NeZero m] in
private theorem flagShift_opp (v : Tile m) (f : Flag m) :
    flagShift v (opp f) = opp (flagShift v f) := by
  change ((move f.1 (dir f.2).1 (dir f.2).2 + v), f.2 + 2) =
    (move (f.1 + v) (dir f.2).1 (dir f.2).2, f.2 + 2)
  ext <;> simp [move, add_right_comm]

omit [NeZero m] in
private theorem valid_shift (v : Tile m) (σ : Tile m → Bool) (u : Flag m → Bool) :
    (Diagram.empty m).Valid (shift v σ) (u ∘ flagShift v) ↔ (Diagram.empty m).Valid σ u := by
  have hs : ∀ f, flagShift v (pass (shift v σ) f) = pass σ (flagShift v f) := fun _ ↦ rfl
  simp only [Valid, Fits, Diagram.empty, forall_const, Function.comp_apply, flagShift_opp, hs]
  exact and_congr ((flagShift v).surjective.forall (p := fun f ↦ u (opp f) = !u f)).symm
    ((flagShift v).surjective.forall (p := fun f ↦ u (pass σ f) = !u f)).symm

/-- Reindexing all orientations avoids moving the seams used to detect winding. -/
theorem empty_weight_shift (he : Even m) {lam : ℝ} (hc : 0 < cos lam)
    (v : Tile m) (σ : Tile m → Bool) :
    (2 * cos lam) ^ (Diagram.empty m).loops id (shift v σ) *
      (cos lam)⁻¹ ^ windingCount (shift v σ) =
    (2 * cos lam) ^ (Diagram.empty m).loops id σ * (cos lam)⁻¹ ^ windingCount σ := by
  apply Complex.ofReal_injective
  rw [← orientation_sum_empty he hc, ← orientation_sum_empty he hc]
  let e := Equiv.arrowCongr (flagShift v).symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun u _ ↦ ?_
  change (if (Diagram.empty m).Valid (shift v σ) (u ∘ flagShift v) then _ else _) = _
  rw [valid_shift]
  split_ifs
  · exact Equiv.prod_comp (flagShift v) (fun f ↦ (Diagram.empty m).flagWeight lam σ f (u f))
  rfl

/-- At zero angle the orientation sum counts two choices per loop, including winding loops. -/
theorem empty_loops_shift (he : Even m) (v : Tile m) (σ : Tile m → Bool) :
    (Diagram.empty m).loops id (shift v σ) = (Diagram.empty m).loops id σ := by
  apply (pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  simpa using empty_weight_shift he (lam := 0) (by simp) v σ

variable {lam C : ℝ}

/-- The normalized switch weights of the empty capped law. -/
def capProb (lam : ℝ) (σ : Tile m → Bool) : ℝ :=
  (Diagram.empty m).capWeight lam id σ / ∑ τ, (Diagram.empty m).capWeight lam id τ

theorem mean_capProb (lam : ℝ) (X : (Tile m → Bool) → ℝ) :
    mean (capProb lam) X = (Diagram.empty m).capMean lam id X := by
  simp only [mean, capProb, capMean, div_mul_eq_mul_div, sum_div]

theorem capProb_invariant (he : Even m) (lam : ℝ) : Invariant (capProb (m := m) lam) := by
  intro v σ
  simp only [capProb, capWeight, empty_loops_shift he]

theorem arrowWeight_invariant (he : Even m) (hc : 0 < cos lam) :
    Invariant (arrowWeight (M := m) lam) := by
  intro v σ
  simp only [arrowWeight, capWeight, div_mul_eq_mul_div, mul_assoc, empty_weight_shift he hc]

private theorem capProb_law (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    (∀ σ : Tile m → Bool, 0 ≤ capProb lam σ) ∧ ∑ σ : Tile m → Bool, capProb lam σ = 1 := by
  have hz := (Diagram.empty m).sum_capWeight_pos id h₀ h₁
  refine ⟨fun σ ↦ div_nonneg ((Diagram.empty m).capWeight_pos id h₀ h₁ σ).le hz.le, ?_⟩
  simp only [capProb, ← sum_div, div_self hz.ne']

/-- The empty capped expectation of an absolute observable is at most the FK root mean
square times the loop fugacity. There is no passage-tail assumption here. -/
theorem capMean_abs_le (he : Even m) (hm : 16 ≤ m) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (X : (Tile m → Bool) → ℝ) :
    (Diagram.empty m).capMean lam id (fun σ ↦ |X σ|) ≤
      2 * cos lam * √((Diagram.empty m).bondMean lam id (checker he 0) (fun σ ↦ X σ ^ 2)) := by
  obtain ⟨hp, hn⟩ := capProb_law (m := m) h₀ h₁
  have hb : mean (capProb (m := m) lam) (fun _ ↦ (1 : ℝ) ^ 2) ≤ 1 := by
    simp [mean, hn]
  have h := mean_abs_le_of_density (ρ := fun _ ↦ 1) hp hb X
  simp only [mul_one, mean_capProb, sqrt_one, one_mul] at h
  have hd : 0 ≤ 2 * cos lam := mul_nonneg zero_le_two
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).le
  rw [← sqrt_sq hd, ← sqrt_mul (sq_nonneg _)]
  exact h.trans (sqrt_le_sqrt
    ((empty_checker_reference he hm).comparison h₀ h₁ _ (fun _ ↦ sq_nonneg _)).1)

variable {he : ∀ i, Even (M i)}

/-- Local convergence under the empty capped law follows from FK convergence and decay
of the limiting variance on even squares. -/
theorem Converges.empty_cap (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hM : Tendsto M l atTop)
    (hμ : Converges l M
      (fun i ↦ (Diagram.empty (M i)).bondMean lam id (checker (he i) 0)) ν)
    (hv : VarianceDecay ν) :
    Converges l M (fun i ↦ (Diagram.empty (M i)).capMean lam id) ν := by
  have hp : ∀ᶠ i in l, (∀ σ : Tile (M i) → Bool, 0 ≤ capProb lam σ) ∧
      ∑ σ : Tile (M i) → Bool, capProb lam σ = 1 ∧ Invariant (capProb (m := M i) lam) :=
    Eventually.of_forall fun i ↦
      ⟨(capProb_law h₀ h₁).1, (capProb_law h₀ h₁).2, capProb_invariant (he i) lam⟩
  have h := hμ.transfer hv (C := 2 * cos lam) hp (by
    filter_upwards [hM.eventually (eventually_ge_atTop 16)] with i hi X
    rw [mean_capProb]
    exact capMean_abs_le (he i) hi h₀ h₁ X)
  intro f hf
  simpa only [mean_capProb] using h f hf

/-- The unprojected arrow law has the same local limit as the reference FK law when the
twelve seam patches have uniform FK passage tails. -/
theorem Converges.empty_arrow (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hM : Tendsto M l atTop)
    (hμ : Converges l M
      (fun i ↦ (Diagram.empty (M i)).bondMean lam id (checker (he i) 0)) ν)
    (hv : VarianceDecay ν) (hC : 0 ≤ C) (ht : ∀ᶠ i in l, SeamTails lam C (he i)) :
    Converges l M (fun i ↦ arrowMean (M := M i) lam) ν := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  apply hμ.transfer hv (p := fun i ↦ arrowWeight (M := M i) lam)
    (C := (2 * cos lam) ^ 2 * √(24 * C))
  · exact Eventually.of_forall fun i ↦ ⟨fun σ ↦ (arrowWeight_pos h₀ h₁ σ).le,
      sum_capWeight_winding (he i) h₀ h₁, arrowWeight_invariant (he i) hc⟩
  filter_upwards [hM.eventually (eventually_ge_atTop 16), ht] with i hi ht'
  exact arrowMean_abs_le ht' hi h₀ h₁ hC

open MeasureTheory

/-- The probability of each switch pattern is the same in the two normalizations of
the unprojected vacuum. -/
theorem arrowLaw_prob (he : Even m) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    (arrowLaw m h₀ h₁).prob = arrowWeight lam := by
  let a := switchWeight lam ^ (m ^ 2) / ‖(Diagram.empty m).value lam‖
  have eq (σ : Tile m → Bool) : arrowWeight lam σ = a * arrowVacuum lam σ := by
    simp only [a, arrowWeight, capWeight, arrowVacuum, div_mul_eq_mul_div, mul_assoc]
  have hz : a * ∑ σ : Tile m → Bool, arrowVacuum lam σ = 1 := by
    rw [mul_sum]
    simp_rw [← eq]
    exact sum_capWeight_winding he h₀ h₁
  have hp : 0 < ∑ σ : Tile m → Bool, arrowVacuum lam σ :=
    sum_pos (fun σ _ ↦ arrowVacuum_pos h₀ h₁ σ) univ_nonempty
  funext σ
  change arrowVacuum lam σ / _ = _
  rw [div_eq_iff hp.ne', eq, mul_right_comm, hz, one_mul]

/-- Extend real tests to complex tests under exactly the same finite probabilities. -/
theorem complex_mean (P : FiniteLaw (Tile m → Bool)) (g : (Tile m → Bool) → ℂ) :
    (mean P.prob (fun σ ↦ (g σ).re) : ℂ) +
      (mean P.prob (fun σ ↦ (g σ).im) : ℂ) * Complex.I = P.mean g := by
  simp only [mean, FiniteLaw.mean, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul,
    ← sum_add_distrib, mul_assoc, ← mul_add, Complex.re_add_im]

variable {N : ℕ → ℕ} [∀ k, NeZero (N k)] {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- Restriction to any sequence of finite sets gives the complex tests for local traces.
The tori are read through periodic extension, so no injectivity at small sizes is needed. -/
def Converges.cylinders {P : ∀ k, FiniteLaw (Tile (N k) → Bool)}
    (h : Converges atTop N (fun k ↦ mean (P k).prob) (fun f ↦ ∫ ω, f ω ∂μ))
    (s : ℕ → Finset (ℤ × ℤ)) : CylinderLimit P μ := by
  have hm (r : ℕ) (g : (↥(s r) → Bool) → ℂ) :
      AEStronglyMeasurable (fun ω : Plane ↦ g fun x ↦ ω x.val) μ := by
    have ht : Measurable (fun ω : Plane ↦ fun x : ↥(s r) ↦ ω x.val) :=
      Measurable.of_eval fun x ↦ measurable_pi_apply x.val
    exact ((measurable_of_finite g).comp ht).aestronglyMeasurable
  refine ⟨fun r ↦ ↥(s r) → Bool, fun _ ↦ inferInstance,
    fun _ _ σ x ↦ periodic σ x.val, fun _ ω x ↦ ω x.val, hm, ?_⟩
  intro r g
  let G : Plane → ℂ := fun ω ↦ g fun x ↦ ω x.val
  have hG (u : ℂ → ℝ) : IsCylinder (u ∘ G) := by
    refine ⟨s r, fun ω η he ↦ congrArg u (congrArg g ?_)⟩
    exact funext fun x ↦ he _ x.property
  have hi : Integrable G μ := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun w ↦ ‖g w‖).bddAbove
    exact Integrable.of_bound (hm r g) C (ae_of_all _ fun ω ↦ hC ⟨fun x ↦ ω x.val, rfl⟩)
  have hre := (h _ (hG Complex.re)).ofReal
  have him := (h _ (hG Complex.im)).ofReal
  have ht := hre.add (him.mul_const Complex.I)
  change Tendsto (fun k ↦ (P k).mean (G ∘ periodic)) atTop (𝓝 (∫ ω, G ω ∂μ))
  rw [← integral_re_add_im hi]
  exact ht.congr' (Eventually.of_forall fun k ↦ complex_mean (P k) (G ∘ periodic))

variable {even : ∀ k, Even (N k)}

/-- Supply the empty capped window limits for fixed-mesh tracing from the FK inputs. -/
def capCylinders (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hN : Tendsto N atTop atTop)
    (hμ : Converges atTop N (fun k ↦ (Diagram.empty (N k)).bondMean lam id (checker (even k) 0))
      (fun f ↦ ∫ ω, f ω ∂μ)) (hv : VarianceDecay (fun f ↦ ∫ ω, f ω ∂μ))
    (s : ℕ → Finset (ℤ × ℤ)) :
    CylinderLimit (fun k ↦ (Diagram.empty (N k)).capLaw id h₀ h₁) μ := by
  refine Converges.cylinders ?_ s
  intro f hf
  change Tendsto (fun k ↦ mean (capProb (m := N k) lam) (f ∘ periodic)) _ _
  simp_rw [mean_capProb]
  exact hμ.empty_cap h₀ h₁ hN hv f hf

/-- Supply the unprojected arrow window limits for tracing using the same FK law. -/
def arrowCylinders (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hN : Tendsto N atTop atTop)
    (hμ : Converges atTop N (fun k ↦ (Diagram.empty (N k)).bondMean lam id (checker (even k) 0))
      (fun f ↦ ∫ ω, f ω ∂μ)) (hv : VarianceDecay (fun f ↦ ∫ ω, f ω ∂μ))
    (hC : 0 ≤ C) (ht : ∀ᶠ k in atTop, SeamTails lam C (even k))
    (s : ℕ → Finset (ℤ × ℤ)) : CylinderLimit (fun k ↦ arrowLaw (N k) h₀ h₁) μ := by
  refine Converges.cylinders ?_ s
  intro f hf
  simp_rw [arrowLaw_prob (even _) h₀ h₁]
  exact hμ.empty_arrow h₀ h₁ hN hv hC ht f hf

end StatMech.Tiles.LocalLaw

namespace StatMech.Tiles.TorusStencil
open Diagram LocalLaw MeasureTheory

variable {lam c₀ A δ K C : ℝ} {J n : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {seq : ℕ → TorusStencil} {tips fragments : ∀ k, Flag (seq k).M → ℝ}
  {cap : ∀ k, Flag (seq k).M → Flag (seq k).M} {r : ℕ → ℕ}
  {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- Both tracing arguments can use a single FK limit on growing even square tori. The
physical trace rules, positive mass and eventual placements remain separate hypotheses. -/
theorem Dominated.of_fk_traces (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    (he : ∀ k, Even ((seq k).M : ℕ))
    (hμ : Converges atTop (fun k ↦ ((seq k).M : ℕ))
      (fun k ↦ (Diagram.empty (seq k).M).bondMean lam id (checker (he k) 0))
      (fun f ↦ ∫ ω, f ω ∂μ)) (hv : VarianceDecay (fun f ↦ ∫ ω, f ω ∂μ))
    (hC : 0 ≤ C) (ht : ∀ᶠ k in atTop, SeamTails lam C (he k))
    (s t : ℕ → Finset (ℤ × ℤ)) {g : Plane → ℝ} {f : Option (Fin 2) → Bool → Plane → ℂ}
    (hb : 0 < ∫ ω, g ω ∂μ)
    (mass : LocalTrace (capCylinders (even := he) h₀ h₁ hM hμ hv s) (fun k σ ↦
      ((seq k).D.loopInsertion lam (cap k) ((seq k).D.rootTilt lam (r k)) σ : ℂ))
      (fun ω ↦ (g ω : ℂ)))
    (probes : ∀ e a, LocalTrace (arrowCylinders (even := he) h₀ h₁ hM hμ hv hC ht t)
      (fun k ↦ (seq k).probeInsertion lam e a) (f e a))
    (hp : mixed (fun e a ↦ ∫ ω, f e a ω ∂μ) ≠ 0 → ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      ∃ z : (seq k).Placement c₀ A δ K J n B u v (tips k) (fragments k),
        z.cap = cap k ∧ z.r = r k) :
    Dominated c₀ A δ K J n B u v 2 (∫ ω, g ω ∂μ) (mixed fun e a ↦ ∫ ω, f e a ω ∂μ) :=
  of_traces (tips := tips) (fragments := fragments) (cap := cap) (r := r)
    h₀ h₁ hM (Eventually.of_forall he) _ _ hb mass probes hp

end StatMech.Tiles.TorusStencil
