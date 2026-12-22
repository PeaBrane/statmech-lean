module

public import StatMech.Ising.CutFlip
public import StatMech.Ising.Density
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-! Gauge and information identities for *The first droplet crossing a Nishimori interface*,
§2. The graph and the real coupling magnitudes are arbitrary. For the disorder average we use
independent signs with the bias matched to the spin temperature. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tilt

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq V] [Fintype E]
  (β : ℝ) (a : E → ℝ) (J : E → Bool) (σ : V → Bool)

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem satisfaction_xor (τ : V → Bool) :
    satisfaction G (satisfaction G J σ) τ = satisfaction G J (fun v ↦ σ v ^^ τ v) := by
  funext e
  simp only [satisfaction, Bool.xor_assoc]
  rw [Bool.xor_left_comm (σ (G.dst e))]

omit [Fintype E] in
private theorem sum_satisfaction_gauge (f : (E → Bool) → ℝ) :
    ∑ τ, f (satisfaction G (satisfaction G J σ) τ) = ∑ τ, f (satisfaction G J τ) := by
  have hi : Function.Involutive (fun τ : V → Bool ↦ fun v ↦ σ v ^^ τ v) := by
    intro τ
    funext v
    simp
  simp_rw [satisfaction_xor G J σ]
  exact Equiv.sum_comp hi.toPerm (fun τ ↦ f (satisfaction G J τ))

/-- The spin partition function is gauge invariant. -/
theorem spins_total_gauge :
    (spins G β a (satisfaction G J σ)).total = (spins G β a J).total :=
  sum_satisfaction_gauge G J σ (fun y ↦ exp (β * ∑ e, a e * sign (y e)))

/-- The distribution of satisfaction signs under the Gibbs law is constant on gauge orbits. -/
theorem spins_expect_gauge (f : (E → Bool) → ℝ) :
    (spins G β a (satisfaction G J σ)).expect
        (fun τ ↦ f (satisfaction G (satisfaction G J σ) τ)) =
      (spins G β a J).expect (fun τ ↦ f (satisfaction G J τ)) := by
  rw [Weight.expect, Weight.expect, spins_total_gauge]
  exact congrArg ((spins G β a J).total⁻¹ • ·)
    (sum_satisfaction_gauge G J σ (fun y ↦ exp (β * ∑ e, a e * sign (y e)) * f y))

/-- With matched independent bond signs, gauging by a Gibbs sample preserves the disorder law. -/
theorem independent_gauge [DecidableEq E] (f : (E → Bool) → ℝ) :
    independent β a (fun J ↦ (spins G β a J).expect (fun σ ↦ f (satisfaction G J σ))) =
      independent β a f := by
  -- At unit partition tilt both sides first gauge by a Gibbs sample. A second gauge has no effect.
  rw [← tilted_one G, ← tilted_one G β a f]
  simp only [tilted, spins_expect_gauge, Weight.expect_const]

/-- Relative partition sum with spins outside `A` pinned to the sample. The bond signs `y`
are taken in the gauge of that sample. -/
def pinnedSum (A : Finset V) (y : E → Bool) : ℝ :=
  ∑ D ∈ A.powerset, exp (-2 * β * cutEnergy a (G.cut D) y)

omit [Fintype V] in
theorem pinnedSum_pos (A : Finset V) (y : E → Bool) : 0 < pinnedSum G β a A y :=
  sum_pos (fun _ _ ↦ exp_pos _) ⟨A, mem_powerset.mpr (Subset.refl _)⟩

/-- Only edges crossing the flipped set contribute to the ratio of Gibbs weights. -/
theorem spins_mass_flip (D : Finset V) :
    (spins G β a J).mass (fun v ↦ σ v ^^ decide (v ∈ D)) =
      (spins G β a J).mass σ * exp (-2 * β * cutEnergy a (G.cut D) (satisfaction G J σ)) := by
  let y := satisfaction G J σ
  have h (e : E) :
      a e * sign (satisfaction G y (fun v ↦ decide (v ∈ D)) e) =
        a e * sign (y e) - 2 * (if decide (G.src e ∈ D) ≠ decide (G.dst e ∈ D)
          then a e * sign (y e) else 0) := by
    rw [satisfaction, sign_xor]
    by_cases hs : G.src e ∈ D <;> by_cases ht : G.dst e ∈ D <;>
      simp [hs, ht, show sign true = -1 from rfl, show sign false = 1 from rfl] <;> ring
  simp only [spins, Weight.gibbs, ← satisfaction_xor G J σ, ← exp_add]
  change exp (β * ∑ e, a e * sign (satisfaction G y (fun v ↦ decide (v ∈ D)) e)) =
    exp (β * (∑ e, a e * sign (y e)) + -2 * β * cutEnergy a (G.cut D) y)
  simp only [h, sum_sub_distrib, ← mul_sum, cutEnergy, Network.cut, sum_filter]
  congr 1
  ring

/-- Probability that the spin string on `A` agrees with the observed string. -/
def spinMarginal (A : Finset V) : ℝ :=
  (∑ τ : V → Bool with ∀ v ∈ A, τ v = σ v, (spins G β a J).mass τ) / (spins G β a J).total

/-- Flipping subsets of `A` enumerates the fiber over the observed spins on its complement. -/
theorem spinMarginal_compl (A : Finset V) :
    spinMarginal G β a J σ Aᶜ =
      (spins G β a J).mass σ / (spins G β a J).total * pinnedSum G β a A (satisfaction G J σ) := by
  rw [spinMarginal, div_mul_eq_mul_div, pinnedSum, mul_sum]
  congr 1
  symm
  refine sum_nbij' (fun D v ↦ σ v ^^ decide (v ∈ D))
    (fun τ ↦ univ.filter fun v ↦ τ v ≠ σ v) ?_ ?_ ?_ ?_
    (fun D _ ↦ (spins_mass_flip G β a J σ D).symm)
  · intro D hD
    refine mem_filter.mpr ⟨mem_univ _, fun v hv ↦ ?_⟩
    have hv' : v ∉ D := fun h ↦ mem_compl.mp hv (mem_powerset.mp hD h)
    simp [hv']
  · intro τ hτ
    refine mem_powerset.mpr fun v hv ↦ ?_
    by_contra h
    exact (mem_filter.mp hv).2 ((mem_filter.mp hτ).2 v (mem_compl.mpr h))
  · intro D _
    ext v
    simp only [mem_filter, mem_univ, true_and]
    cases σ v <;> simp
  · intro τ _
    funext v
    simp only [mem_filter, mem_univ, true_and]
    cases σ v <;> cases τ v <;> rfl

theorem spinMarginal_pos (A : Finset V) : 0 < spinMarginal G β a J σ A := by
  rw [← compl_compl A, spinMarginal_compl]
  exact mul_pos (div_pos (exp_pos _) (spins G β a J).total_pos) (pinnedSum_pos G β a _ _)

/-- Log likelihood ratio of the joint spin law to the product of the two marginals. -/
def informationDensity (A : Finset V) : ℝ :=
  log (((spins G β a J).mass σ / (spins G β a J).total) /
    (spinMarginal G β a J σ A * spinMarginal G β a J σ Aᶜ))

/-- Mutual information in nats between the two spin strings at fixed disorder. -/
def mutualInformation (A : Finset V) : ℝ :=
  (spins G β a J).expect fun σ ↦ informationDensity G β a J σ A

/-- Log ratio of the unrestricted sum to the product of the two one-sided sums. -/
def logPinnedRatio (A : Finset V) (y : E → Bool) : ℝ :=
  log (pinnedSum G β a univ y / (pinnedSum G β a A y * pinnedSum G β a Aᶜ y))

/-- Pointwise form of equation (2). No distribution on the disorder is needed. -/
theorem informationDensity_eq_logPinnedRatio (A : Finset V) :
    informationDensity G β a J σ A = logPinnedRatio G β a A (satisfaction G J σ) := by
  let p := (spins G β a J).mass σ / (spins G β a J).total
  have hp : p ≠ 0 := div_ne_zero (exp_pos _).ne' (spins G β a J).total_pos.ne'
  have hz : p * pinnedSum G β a univ (satisfaction G J σ) = 1 := by
    unfold p
    rw [← spinMarginal_compl, compl_univ, spinMarginal]
    simp
    exact div_self (spins G β a J).total_pos.ne'
  have hA := spinMarginal_compl G β a J σ Aᶜ
  rw [compl_compl] at hA
  rw [informationDensity, logPinnedRatio, hA, spinMarginal_compl, mul_mul_mul_comm,
    mul_comm (pinnedSum G β a Aᶜ _),
    ← mul_div_mul_left (pinnedSum G β a univ _) _ (mul_ne_zero hp hp),
    mul_assoc p p (pinnedSum G β a univ _), hz, mul_one]

/-- Equation (2) for an arbitrary bipartition of a finite network. -/
theorem mutualInformation_eq_expect_logPinnedRatio (A : Finset V) :
    mutualInformation G β a J A =
      (spins G β a J).expect (fun σ ↦ logPinnedRatio G β a A (satisfaction G J σ)) := by
  simp only [mutualInformation, informationDensity_eq_logPinnedRatio]

/-- Gauging the bonds relabels the two observed strings without changing their information. -/
theorem mutualInformation_gauge (A : Finset V) :
    mutualInformation G β a (satisfaction G J σ) A = mutualInformation G β a J A := by
  rw [mutualInformation_eq_expect_logPinnedRatio, mutualInformation_eq_expect_logPinnedRatio]
  exact spins_expect_gauge G β a J σ (logPinnedRatio G β a A)

/-- Averaging the fixed-disorder information on the matched line removes the spin sum. -/
theorem independent_mutualInformation [DecidableEq E] (A : Finset V) :
    independent β a (fun J ↦ mutualInformation G β a J A) =
      independent β a (logPinnedRatio G β a A) := by
  simp_rw [mutualInformation_eq_expect_logPinnedRatio]
  exact independent_gauge G β a (logPinnedRatio G β a A)

end StatMech.Tilt
