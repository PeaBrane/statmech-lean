module

public import StatMech.CMR.Blue

/-! The finite, zero-field ±1 model. Each disorder realization has its own
partition function. Summing over signs uses counting measure, so all masses
below have the same omitted factor 2⁻|E|. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.CMR

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Network V E) (β : ℝ)

def partitionSum (η : E → Bool) : ℝ :=
  ∑ σ, boltzmann G (fun _ => β) η σ

def pairMass (η : E → Bool) (σ τ : V → Bool) : ℝ :=
  boltzmann G (fun _ => β) η σ * boltzmann G (fun _ => β) η τ / partitionSum G β η ^ 2

def annealedMass (η : E → Bool) (σ τ : V → Bool) (A : Finset E) : ℝ :=
  pairMass G β η σ τ * bondMass G (fun _ => β) η σ τ A

def blueMass (A : Finset E) : ℝ :=
  ∑ σ, ∑ τ, ∑ η, annealedMass G β η σ τ A

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem boltzmann_pos (k : E → ℝ) (η : E → Bool) (σ : V → Bool) :
    0 < boltzmann G k η σ :=
  prod_pos fun _ _ => exp_pos _

omit [DecidableEq E] in
theorem partitionSum_pos (η : E → Bool) : 0 < partitionSum G β η :=
  sum_pos (fun _ _ => boltzmann_pos G _ _ _) univ_nonempty

omit [DecidableEq E] in
theorem pairMass_nonneg (η : E → Bool) (σ τ : V → Bool) : 0 ≤ pairMass G β η σ τ :=
  div_nonneg (mul_nonneg (boltzmann_pos G _ _ _).le (boltzmann_pos G _ _ _).le)
    (sq_nonneg _)

theorem annealedMass_nonneg (hβ : 0 ≤ β) (η : E → Bool) (σ τ : V → Bool) (A : Finset E) :
    0 ≤ annealedMass G β η σ τ A := by
  refine mul_nonneg (pairMass_nonneg G β η σ τ) (prod_nonneg fun e _ => ?_)
  have h : 0 ≤ openProb G (fun _ => β) η σ τ e ∧ openProb G (fun _ => β) η σ τ e ≤ 1 :=
    blue_range hβ _ _ _
  split
  · exact h.1
  · exact sub_nonneg.mpr h.2

theorem blueMass_nonneg (hβ : 0 ≤ β) (A : Finset E) : 0 ≤ blueMass G β A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    annealedMass_nonneg G β hβ _ _ _ A

omit [Fintype V] [DecidableEq V] in
theorem boltzmann_le_of_eq_off (hβ : 0 ≤ β) (S : Finset E) (η η' : E → Bool)
    (σ σ' : V → Bool) (hη : ∀ e, e ∉ S → η e = η' e)
    (hσ : ∀ e, e ∉ S → (σ (G.src e) ^^ σ (G.dst e)) = (σ' (G.src e) ^^ σ' (G.dst e))) :
    boltzmann G (fun _ => β) η σ ≤ exp (2 * β * S.card) * boltzmann G (fun _ => β) η' σ' := by
  have hs (b : Bool) : -1 ≤ spin b ∧ spin b ≤ 1 := by
    cases b <;> norm_num [spin, Tilt.sign]
  have hc : exp (2 * β * S.card) = ∏ e : E, if e ∈ S then exp (2 * β) else 1 := by
    rw [← prod_filter]
    simp [mul_comm (2 * β), Real.exp_nat_mul]
  rw [hc, boltzmann, boltzmann, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun e _ => (exp_pos _).le)
  intro e _
  by_cases he : e ∈ S
  · rw [ite_eq_left he, edgeWeight, ← exp_add, exp_le_exp]
    have hu := (hs (η e ^^ (σ (G.src e) ^^ σ (G.dst e)))).2
    have hl := (hs (η' e ^^ (σ' (G.src e) ^^ σ' (G.dst e)))).1
    nlinarith
  · rw [ite_eq_right he, one_mul, edgeWeight, hη e he, hσ e he]

theorem partitionSum_le_of_eq_off (hβ : 0 ≤ β) (S : Finset E) (η η' : E → Bool)
    (hη : ∀ e, e ∉ S → η e = η' e) :
    partitionSum G β η ≤ exp (2 * β * S.card) * partitionSum G β η' := by
  rw [partitionSum, partitionSum, mul_sum]
  exact sum_le_sum fun σ _ => boltzmann_le_of_eq_off G β hβ S η η' σ σ hη (by simp)

theorem pairMass_le_of_eq_off (hβ : 0 ≤ β) (S : Finset E) (η η' : E → Bool)
    (σ τ σ' τ' : V → Bool) (hη : ∀ e, e ∉ S → η e = η' e)
    (hσ : ∀ e, e ∉ S → (σ (G.src e) ^^ σ (G.dst e)) = (σ' (G.src e) ^^ σ' (G.dst e)))
    (hτ : ∀ e, e ∉ S → (τ (G.src e) ^^ τ (G.dst e)) = (τ' (G.src e) ^^ τ' (G.dst e))) :
    pairMass G β η σ τ ≤ exp (8 * β * S.card) * pairMass G β η' σ' τ' := by
  have hZ := partitionSum_le_of_eq_off G β hβ S η' η (fun e he => (hη e he).symm)
  have h₁ := boltzmann_le_of_eq_off G β hβ S η η' σ σ' hη hσ
  have h₂ := boltzmann_le_of_eq_off G β hβ S η η' τ τ' hη hτ
  have hz := partitionSum_pos G β η
  have hz' := partitionSum_pos G β η'
  have hs := (boltzmann_pos G (fun _ => β) η σ).le
  have ht := (boltzmann_pos G (fun _ => β) η τ).le
  have h := mul_le_mul (mul_le_mul h₁ h₂ ht (hs.trans h₁))
    (pow_le_pow_left₀ hz'.le hZ 2) (sq_nonneg _) (mul_nonneg (hs.trans h₁) (ht.trans h₂))
  rw [pairMass, pairMass, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hz 2) (pow_pos hz' 2)]
  refine h.trans_eq ?_
  rw [show exp (8 * β * S.card) = exp (2 * β * S.card) ^ 4 by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring]
  ring

end StatMech.CMR
