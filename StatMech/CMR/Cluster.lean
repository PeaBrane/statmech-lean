module

public import StatMech.CMR.Boundary
public import StatMech.CMR.Expansion

/-! The event that the root cluster is exactly the chosen region is the
intersection of internal connectivity and closure of its entire edge boundary.
Exterior bonds are unrestricted and have already been marginalized. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.CMR

/-- A finite model split at a vertex set containing the root. The interior
network has vertex type I and edge type R. E indexes the crossing edges.
An exterior configuration a has weight w a and spin x e a at the far end
of edge e. Distinct edges may read the same exterior spin. -/
structure Region (I R E Ω : Type*) where
  G : Network I R
  o : I
  h : R → ℝ
  ρ : R → Bool
  l : E → I
  k : E → ℝ
  η : E → Bool
  w : Ω → ℝ
  x : E → Ω → Bool

namespace Region

variable {I R E Ω : Type*} (A : Region I R E Ω)
  [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] [Fintype E] [Fintype Ω]

def partition : ℝ :=
  ∑ σ : I → Bool, ∑ a, boltzmann A.G A.h A.ρ σ * A.w a *
    ∏ e, edgeWeight (A.k e) (A.η e) (σ (A.l e) ^^ A.x e a)

omit [DecidableEq R] in
theorem partition_pos (hw : ∀ a, 0 ≤ A.w a) (hw' : ∃ a, 0 < A.w a) :
    0 < A.partition := by
  obtain ⟨a, ha⟩ := hw'
  refine sum_pos (fun σ _ ↦ sum_pos' (fun b _ ↦ ?_) ⟨a, mem_univ a, ?_⟩) univ_nonempty
  · exact mul_nonneg (mul_nonneg (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hw b))
      (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  · exact mul_pos (mul_pos (prod_pos fun _ _ ↦ Real.exp_pos _) ha)
      (prod_pos fun _ _ ↦ Real.exp_pos _)

/-- Expectation of a test times the specified cluster event. The first
argument of the test is the overlap bit at the root. -/
def onCluster (f : Bool → Ω → Ω → ℝ) : ℝ :=
  (∑ σ : I → Bool, ∑ τ : I → Bool, inside A.G A.h A.ρ A.o σ τ *
    ∑ a, ∑ b, closedPair A.k A.η A.w A.x (σ ∘ A.l) (τ ∘ A.l) a b *
      f (σ A.o ^^ τ A.o) a b) / A.partition ^ 2

def common : ℝ :=
  ((∑ σ : I → Bool, ∑ τ : I → Bool, inside A.G A.h A.ρ A.o σ τ) / 2 * scale A.k) /
    A.partition ^ 2

def marks (e : E) (a : Ω) := spin (A.x e a)

omit [Fintype E] [Fintype Ω] in
private theorem reversal (σ : I → Bool) (F : Bool → ℝ) :
    (∑ τ : I → Bool, inside A.G A.h A.ρ A.o σ τ * F (σ A.o ^^ τ A.o)) =
      (∑ τ : I → Bool, inside A.G A.h A.ρ A.o σ τ) / 2 * ∑ s, F s := by
  have inv : Function.Involutive (@reverse I) := by intro τ; funext i; simp [reverse]
  let g := fun τ => inside A.G A.h A.ρ A.o σ τ * F (σ A.o ^^ τ A.o)
  have h : (∑ τ, g (reverse τ)) = ∑ τ, g τ := Equiv.sum_comp (inv.toPerm) g
  have hpair (a b : Bool) : F (a ^^ b) + F (a ^^ (!b)) = ∑ s, F s := by
    cases a <;> cases b <;> simp [add_comm]
  have e : (∑ τ, g τ) + (∑ τ, g (reverse τ)) =
      (∑ τ, inside A.G A.h A.ρ A.o σ τ) * ∑ s, F s := by
    rw [← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun τ _ ↦ ?_
    dsimp only [g]
    rw [inside_reverse, ← mul_add]
    exact congrArg _ (hpair (σ A.o) (τ A.o))
  rw [h] at e
  change (∑ τ, g τ) = _
  linarith

theorem factor (f : Bool → Ω → Ω → ℝ) :
    A.onCluster f = A.common * ∑ s, ∑ a, ∑ b,
      cutWeight (activity A.k) A.w A.marks s a b * f s a b := by
  let F := fun s => ∑ a, ∑ b, cutWeight (activity A.k) A.w A.marks s a b * f s a b
  unfold onCluster common
  rw [div_mul_eq_mul_div]
  congr 1
  rw [div_eq_mul_inv, sum_mul, sum_mul, sum_mul]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← div_eq_mul_inv, mul_right_comm, ← A.reversal σ F, sum_mul]
  refine sum_congr rfl fun τ _ ↦ ?_
  by_cases h : inside A.G A.h A.ρ A.o σ τ = 0
  · simp [h]
  have hc := inside_constant A.G A.h A.ρ A.o σ τ h
  have hp (e : E) : ((σ ∘ A.l) e ^^ (τ ∘ A.l) e) = (σ A.o ^^ τ A.o) := (hc _).symm
  simp_rw [closedPair_eq A.k A.η A.w A.x (σ ∘ A.l) (τ ∘ A.l) _ _ _ hp,
    mul_assoc, ← mul_sum]
  unfold F marks
  ring

def mass := A.onCluster (fun _ _ _ => 1)

def overlap (y : Ω → Bool) :=
  A.onCluster (fun s a b => spin s * spin (y a) * spin (y b))

theorem mass_eq : A.mass = A.common * (2 * evenSum (activity A.k) A.w A.marks) := by
  simp only [mass, factor, mul_one, cut_total]

theorem overlap_eq (y : Ω → Bool) : A.overlap y =
    A.common * -(2 * oddSum (activity A.k) A.w A.marks (fun a => spin (y a))) := by
  unfold overlap
  rw [factor, cut_overlap (activity A.k) A.w A.marks (fun a => spin (y a))]

/-- Equation (4), with both exterior moments unnormalized. Their common
squared partition function cancels. -/
theorem lemma2 (y : Ω → Bool) (hp : 0 < A.mass) :
    A.overlap y / A.mass =
      -(oddSum (activity A.k) A.w A.marks (fun a => spin (y a)) /
        evenSum (activity A.k) A.w A.marks) := by
  rw [mass_eq] at hp
  have hc : A.common ≠ 0 := left_ne_zero_of_mul hp.ne'
  rw [overlap_eq, mass_eq, mul_div_mul_left _ _ hc, neg_div, mul_div_mul_left _ _ (by norm_num)]

/-- The unconditioned sign includes impossible cluster events. -/
theorem lemma2_nonpos (y : Ω → Bool) (hi : ∀ r, 0 ≤ A.h r) (hk : ∀ e, 0 ≤ A.k e) :
    A.overlap y ≤ 0 := by
  have hc : 0 ≤ A.common :=
    div_nonneg (mul_nonneg (div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      inside_nonneg A.G A.h A.ρ hi _ _ _) (by norm_num)) (scale_pos _).le) (sq_nonneg _)
  rw [overlap_eq]
  exact mul_nonpos_of_nonneg_of_nonpos hc (neg_nonpos.mpr
    (mul_nonneg (by norm_num) (oddSum_nonneg _ _ _ _ hk)))

end Region
end StatMech.CMR
