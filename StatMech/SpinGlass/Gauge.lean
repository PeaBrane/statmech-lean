module

public import StatMech.SpinGlass.Basic

/-!
# Gauging one sample to plus

Fix the spins outside a finite set `Λ`, draw the couplings `J` and then one Gibbs sample `σ` in `Λ`.
In the variables `K (x, y) = J (x, y) σ_x σ_y` the sample and the pins become all plus. For even
single-bond laws the change of variables preserves the product law, and it turns the Gibbs weight of
the sample into the weight of the plus configuration at couplings `K`. So the spins in `Λ` are fair
and independent of `K`, and the law of `K` does not depend on the pins.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
namespace StatMech.SpinGlass

variable {ι : Type*} [AddCommGroup ι] {D : Finset ι}

/-- The couplings `J σ_x σ_y`. -/
def twist (σ : ι → Bool) (J : ι × ↥D → ℝ) : ι × ↥D → ℝ := fun e ↦ J e * link σ e

/-- The reference configuration, in which all spins agree. -/
def plus : ι → Bool := fun _ ↦ false

theorem abs_link (σ : ι → Bool) (e : ι × ↥D) : |link σ e| = 1 := by
  unfold link
  split <;> simp

theorem link_mul_self (σ : ι → Bool) (e : ι × ↥D) : link σ e * link σ e = 1 := by
  unfold link
  split <;> simp

theorem link_xor (σ η : ι → Bool) (e : ι × ↥D) :
    link (fun x ↦ xor (σ x) (η x)) e = link σ e * link η e := by
  unfold link
  beta_reduce
  generalize σ e.1 = p, σ (e.1 + e.2) = q, η e.1 = r, η (e.1 + e.2) = s
  cases p <;> cases q <;> cases r <;> cases s <;> simp

theorem link_plus (e : ι × ↥D) : link plus e = 1 := by simp [link, plus]

variable [DecidableEq ι]

omit [AddCommGroup ι] in
theorem update_xor (τ : ι → Bool) (Λ : Finset ι) (a b : ↥Λ → Bool) :
    (fun x ↦ xor (updateFinset τ Λ a x) (updateFinset τ Λ b x)) =
      updateFinset plus Λ fun x ↦ xor (a x) (b x) := by
  funext x
  by_cases hx : x ∈ Λ <;> simp [updateFinset, hx, plus]

omit [AddCommGroup ι] in
theorem update_plus (Λ : Finset ι) : updateFinset plus Λ (fun _ ↦ false) = (plus : ι → Bool) := by
  funext x
  by_cases hx : x ∈ Λ <;> simp [updateFinset, hx, plus]

/-- The Gibbs weight of the plus configuration in `Λ` with plus pins, at couplings `K`. -/
def plusWeight (β : ℝ) (Λ : Finset ι) (K : ι × ↥D → ℝ) : ℝ :=
  ((model K).weights β Λ plus).prob fun _ ↦ false

/-- The partition function with pins `τ` at gauged couplings is the plus partition function. -/
theorem total_twist (β : ℝ) (Λ : Finset ι) (K : ι × ↥D → ℝ) (τ : ι → Bool) (a : ↥Λ → Bool) :
    ((model (twist (updateFinset τ Λ a) K)).weights β Λ τ).total =
      ((model K).weights β Λ plus).total := by
  let e : Equiv.Perm (↥Λ → Bool) :=
    Involutive.toPerm (fun b x ↦ xor (a x) (b x)) fun b ↦ by funext x; simp
  unfold Weight.total
  rw [← Equiv.sum_comp e fun b ↦ ((model K).weights β Λ plus).mass b]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [weights_mass, weights_mass]
  congr 2
  refine sum_congr rfl fun i _ ↦ ?_
  change _ = K i * link (updateFinset plus Λ fun x ↦ xor (a x) (b x)) i
  rw [← update_xor τ Λ a b, link_xor, twist, mul_assoc]

/-- At gauged couplings, the sample used for gauging has the weight of the plus configuration. -/
theorem prob_twist (β : ℝ) (Λ : Finset ι) (K : ι × ↥D → ℝ) (τ : ι → Bool) (a : ↥Λ → Bool) :
    ((model (twist (updateFinset τ Λ a) K)).weights β Λ τ).prob a = plusWeight β Λ K := by
  unfold plusWeight Weight.prob
  rw [total_twist, weights_mass, weights_mass, update_plus]
  simp only [twist, mul_assoc, link_mul_self, link_plus]

section Law

variable {γ : Measure ℝ} [IsProbabilityMeasure γ]

scoped instance : IsProbabilityMeasure (disorder D γ) := by
  unfold disorder
  infer_instance

omit [DecidableEq ι] in
/-- Changing signs of couplings along any spin configuration preserves independent even laws. -/
theorem measurePreserving_twist (hγ : γ.map (fun x ↦ -x) = γ) (σ : ι → Bool) :
    MeasurePreserving (twist σ) (disorder D γ) (disorder D γ) := by
  have hm (e : ι × ↥D) : Measurable fun x : ℝ ↦ x * link σ e := measurable_id.mul_const _
  refine ⟨Measurable.of_eval fun e ↦ (hm e).comp (measurable_pi_apply e), ?_⟩
  refine (Measure.infinitePi_map_pi (μ := fun _ : ι × ↥D ↦ γ) (f := fun e x ↦ x * link σ e)
    hm).trans ?_
  unfold disorder
  congr 1
  funext e
  unfold link
  split
  · simp
  · simpa using hγ

/-- **The gauge identity.** Couplings are drawn first and then one sample in `Λ` with pins `τ`. The
mean of an observable is a sum over fair samples `a`, integrated against the couplings reweighted by
the plus weight, which contains neither `a` nor `τ`. -/
theorem integral_pinned (hγ : γ.map (fun x ↦ -x) = γ) (β : ℝ) (Λ : Finset ι) (τ : ι → Bool)
    {g : Config D → ℝ}
    (hg : ∀ a, Integrable (fun J ↦ ((model J).weights β Λ τ).prob a * g (J, updateFinset τ Λ a))
      (disorder D γ)) :
    ∫ J, pinned β Λ g J τ ∂(disorder D γ) =
      ∑ a : ↥Λ → Bool, ∫ K, plusWeight β Λ K *
        g (twist (updateFinset τ Λ a) K, updateFinset τ Λ a) ∂(disorder D γ) := by
  simp only [pinned_eq]
  rw [integral_finsetSum _ fun a _ ↦ hg a]
  refine sum_congr rfl fun a _ ↦ ?_
  have h := measurePreserving_twist (D := D) hγ (updateFinset τ Λ a)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (by rw [h.map_eq]; exact (hg a).aestronglyMeasurable), h.map_eq]
  simp only [prob_twist]

end Law

/-- The observable reads only spins in `Λ` and couplings of bonds with both ends in `Λ`. -/
def Inside (Λ : Finset ι) (g : Config D → ℝ) : Prop :=
  ∀ ω ω' : Config D, (∀ e : ι × ↥D, e.1 ∈ Λ → e.1 + e.2 ∈ Λ → ω.1 e = ω'.1 e) →
    (∀ x ∈ Λ, ω.2 x = ω'.2 x) → g ω = g ω'

/-- For observables inside `Λ` the gauged sample does not see the pins. -/
theorem Inside.gauge {Λ : Finset ι} {g : Config D → ℝ} (hg : Inside Λ g) (K : ι × ↥D → ℝ)
    (τ : ι → Bool) (a : ↥Λ → Bool) :
    g (twist (updateFinset τ Λ a) K, updateFinset τ Λ a) =
      g (twist (updateFinset plus Λ a) K, updateFinset plus Λ a) := by
  have h : ∀ x ∈ Λ, updateFinset τ Λ a x = updateFinset plus Λ a x := fun x hx ↦ by
    simp [updateFinset, hx]
  refine hg _ _ (fun e h1 h2 ↦ ?_) h
  simp only [twist, link, h _ h1, h _ h2]

end StatMech.SpinGlass
