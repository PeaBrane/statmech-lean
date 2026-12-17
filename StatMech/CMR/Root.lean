module

public import StatMech.CMR.Boundary
public import StatMech.CMR.Expansion
public import StatMech.CMR.Singleton

/-! The singleton bound of Lemma 3 on a finite star with an arbitrary exterior.
The star contains every edge incident to the root. Exterior configurations carry weights
`w`, incident endpoints have spins `x`, and the marked exterior spin is `y`. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.CMR

variable {E Ω : Type*} [Fintype E] [Fintype Ω] (k : E → ℝ) (η : E → Bool)
  (w : Ω → ℝ) (x : E → Ω → Bool) (y : Ω → Bool)

/-- One-replica weight after restoring the root spin and its incident interactions. -/
def rootWeight (b : Bool) (σ : Ω) : ℝ :=
  w σ * ∏ e, edgeWeight (k e) (η e) (b ^^ x e σ)

def rootPartition : ℝ := ∑ b, ∑ σ, rootWeight k η w x b σ

theorem rootPartition_pos (hw : ∀ σ, 0 ≤ w σ) (hwpos : ∃ σ, 0 < w σ) :
    0 < rootPartition k η w x := by
  obtain ⟨σ, hσ⟩ := hwpos
  refine sum_pos (fun b _ ↦ ?_) univ_nonempty
  refine sum_pos' (fun τ _ ↦ mul_nonneg (hw τ) ?_) ⟨σ, mem_univ _, mul_pos hσ ?_⟩
  · exact prod_nonneg fun _ _ ↦ (exp_pos _).le
  exact prod_pos fun _ _ ↦ exp_pos _

def rootCorrelationNum : ℝ :=
  ∑ b, ∑ σ, rootWeight k η w x b σ * (spin b * spin (y σ))

def rootCorrelation : ℝ := rootCorrelationNum k η w x y / rootPartition k η w x

/-- Equation (7) before dividing by the partition sum. -/
theorem rootCorrelationNum_eq :
    rootCorrelationNum k η w x y = 2 * prefactor k * oddLinear (activity k)
      (fun e ↦ spin (η e)) w (fun e σ ↦ spin (x e σ)) (fun σ ↦ spin (y σ)) := by
  rw [mul_comm 2, mul_assoc, ← signed_sum]
  simp only [rootCorrelationNum, rootWeight, edge_expansion, spin, Tilt.sign_xor,
    ← mul_assoc, prod_mul_distrib, prefactor, activity, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ac_rfl

private theorem sum_root_pairs (f : Bool → ℝ) :
    (∑ b : Bool, ∑ c : Bool, f (b ^^ c)) = 2 * ∑ d, f d := by
  simp
  ring

omit [Fintype Ω] in
/-- Given the two replicas, the singleton event requires each incident edge to be nonblue. -/
theorem root_closedPair (b c : Bool) (σ τ : Ω) :
    closedPair k η w x (fun _ ↦ b) (fun _ ↦ c) σ τ =
      rootWeight k η w x b σ * rootWeight k η w x c τ *
        ∏ e, (1 - blue (k e) (η e) (b ^^ x e σ) (c ^^ x e τ)) := by
  simp only [closedPair, rootWeight, prod_mul_distrib]
  ac_rfl

/-- Unnormalized overlap product with every edge out of the root closed in blue.
The two interior assignments are the two root spins, constant across the star. -/
def singletonNum : ℝ :=
  ∑ b : Bool, ∑ c : Bool, ∑ σ, ∑ τ,
    closedPair k η w x (fun _ ↦ b) (fun _ ↦ c) σ τ *
      (spin (b ^^ c) * spin (y σ) * spin (y τ))

def singletonOverlap : ℝ := singletonNum k η w x y / rootPartition k η w x ^ 2

/-- Equation (8) before dividing by the two-replica partition sum. -/
theorem singletonNum_eq :
    singletonNum k η w x y = -(4 * scale k * oddSum (activity k) w
      (fun e σ ↦ spin (x e σ)) (fun σ ↦ spin (y σ))) := by
  let f (d : Bool) := ∑ σ, ∑ τ,
    cutWeight (activity k) w (fun e σ ↦ spin (x e σ)) d σ τ *
      (spin d * spin (y σ) * spin (y τ))
  have h (b c : Bool) : (∑ σ, ∑ τ,
      closedPair k η w x (fun _ ↦ b) (fun _ ↦ c) σ τ *
        (spin (b ^^ c) * spin (y σ) * spin (y τ))) = scale k * f (b ^^ c) := by
    simp only [f, mul_sum]
    refine sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ ?_
    rw [closedPair_eq k η w x _ _ σ τ (b ^^ c) (fun _ ↦ rfl), mul_assoc]
  have hf : ∑ d, f d = -(2 * oddSum (activity k) w
      (fun e σ ↦ spin (x e σ)) (fun σ ↦ spin (y σ))) :=
    cut_overlap (activity k) w (fun e σ ↦ spin (x e σ)) (fun σ ↦ spin (y σ))
  simp only [singletonNum, h, ← mul_sum, sum_root_pairs, hf]
  ring

/-- Lemma 3, equation (6). A singleton root cluster contributes negatively, with the
explicit coefficient controlled by the total incident coupling. -/
theorem lemma3 (hk : ∀ e, 0 ≤ k e) (hh : 0 < ∑ e, k e) :
    2 / (exp (2 * ∑ e, k e) - 1) * rootCorrelation k η w x y ^ 2 ≤
      -singletonOverlap k η w x y := by
  rw [rootCorrelation, rootCorrelationNum_eq, singletonOverlap, singletonNum_eq, neg_div,
    neg_neg]
  refine singleton_estimate k (fun e ↦ spin (η e)) w (fun e σ ↦ spin (x e σ))
    (fun σ ↦ spin (y σ)) (rootPartition k η w x) hk ?_ hh
  intro e
  cases η e <;> norm_num [spin, Tilt.sign]

/-- At zero total coupling the root is independent and both observables vanish. -/
theorem lemma3_zero (hk : ∀ e, 0 ≤ k e) (hh : ∑ e, k e = 0) :
    rootCorrelation k η w x y = 0 ∧ singletonOverlap k η w x y = 0 := by
  obtain ⟨h1, h2⟩ := singleton_zero k (fun e ↦ spin (η e)) w (fun e σ ↦ spin (x e σ))
    (fun σ ↦ spin (y σ)) hk hh
  simp only [rootCorrelation, rootCorrelationNum_eq, singletonOverlap, singletonNum_eq,
    h1, h2, mul_zero, neg_zero, zero_div, and_self]

end StatMech.CMR
