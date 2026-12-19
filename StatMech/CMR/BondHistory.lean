module

public import StatMech.CMR.Blue
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Off-star observations of CMR blue bonds

At fixed signs and replica spins, summing over each unobserved bond cancels its
Bernoulli factor. This allows changes to all signs incident to a fresh vertex and
both of its spins without changing the likelihood of the observed history.
-/

noncomputable section
open Finset
namespace StatMech.CMR

variable {V E : Type*} [DecidableEq E]

private def average (S : Finset E) (p : E → ℝ) (f : Finset E → ℝ) : ℝ :=
  ∑ A ∈ S.powerset, (∏ a ∈ S, if a ∈ A then p a else 1 - p a) * f A

private theorem average_insert {S : Finset E} {e : E} (he : e ∉ S) (p : E → ℝ)
    (f : Finset E → ℝ) :
    average (insert e S) p f =
      (1 - p e) * average S p f + p e * average S p (fun A ↦ f (insert e A)) := by
  unfold average
  rw [sum_powerset_insert he, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun A hA ↦ ?_
    rw [prod_insert he, ite_eq_right (notMem_mono (mem_powerset.mp hA) he), mul_assoc]
  · refine sum_congr rfl fun A _ ↦ ?_
    rw [prod_insert he, ite_eq_left (mem_insert_self _ _), mul_assoc]
    congr 2
    exact prod_congr rfl fun a ha ↦ by simp [ne_of_mem_of_not_mem ha he]

private theorem average_congr (S : Finset E) {p q : E → ℝ} {f : Finset E → ℝ}
    (hf : ∀ e, p e ≠ q e → ∀ A, f (insert e A) = f A) :
    average S p f = average S q f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [average]
  | @insert e S he ih =>
    rw [average_insert he, average_insert he, ih hf]
    have h : average S p (fun A ↦ f (insert e A)) = average S q (fun A ↦ f (insert e A)) := by
      refine ih fun a ha A ↦ ?_
      rw [insert_comm, hf a ha]
    rw [h]
    by_cases heq : p e = q e
    · rw [heq]
    · rw [funext (hf e heq)]
      ring

private theorem average_open (S : Finset E) (p : E → ℝ) (f : Finset E → ℝ) {e : E}
    (he : e ∈ S) (hf : ∀ A, f (insert e A) = f A) :
    average S p (fun A ↦ if e ∈ A then f A else 0) = p e * average S p f := by
  have hz : average (S.erase e) p (fun A ↦ if e ∈ A then f A else 0) = 0 := by
    refine sum_eq_zero fun A hA ↦ ?_
    simp only [ite_eq_right (notMem_mono (mem_powerset.mp hA) (notMem_erase _ _)), mul_zero]
  rw [← insert_erase he, average_insert (notMem_erase _ _), average_insert (notMem_erase _ _), hz]
  simp only [mem_insert_self, ite_true, hf]
  ring

@[expose] public section

variable [Fintype E] (G : Network V E)

/-- Conditional mean of a blue-bond test given the signs and both replicas. -/
def bondHistory (β : ℝ) (η : E → Bool) (σ τ : V → Bool) (f : Finset E → ℝ) : ℝ :=
  ∑ A, bondMass G (fun _ ↦ β) η σ τ A * f A

theorem bondHistory_nonneg {β : ℝ} (hβ : 0 ≤ β) (η : E → Bool) (σ τ : V → Bool)
    {f : Finset E → ℝ} (hf : ∀ A, 0 ≤ f A) : 0 ≤ bondHistory G β η σ τ f := by
  refine sum_nonneg fun A _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ ?_) (hf A)
  have h : 0 ≤ openProb G (fun _ ↦ β) η σ τ e ∧ openProb G (fun _ ↦ β) η σ τ e ≤ 1 :=
    blue_range hβ _ _ _
  split
  · exact h.1
  · exact sub_nonneg.mpr h.2

omit [Fintype E] in
private theorem offStar_insert {f : Finset E → ℝ} {v : V} {e : E}
    (hf : ∀ A B, (∀ a, G.src a ≠ v → G.dst a ≠ v → (a ∈ A ↔ a ∈ B)) → f A = f B)
    (he : G.src e = v ∨ G.dst e = v) (A : Finset E) : f (insert e A) = f A := by
  refine hf _ _ fun a hs ht ↦ ?_
  have hne : a ≠ e := by
    rintro rfl
    exact he.elim hs ht
  simp [hne]

/-- An off-star history is insensitive to resampling the two spins at the target
and the disorder signs on its star. -/
theorem bondHistory_congr (β : ℝ) {η η' : E → Bool} {σ σ' τ τ' : V → Bool}
    {f : Finset E → ℝ} {v : V}
    (hf : ∀ A B, (∀ a, G.src a ≠ v → G.dst a ≠ v → (a ∈ A ↔ a ∈ B)) → f A = f B)
    (hη : ∀ a, G.src a ≠ v → G.dst a ≠ v → η a = η' a)
    (hσ : ∀ x, x ≠ v → σ x = σ' x) (hτ : ∀ x, x ≠ v → τ x = τ' x) :
    bondHistory G β η σ τ f = bondHistory G β η' σ' τ' f := by
  have h : average univ (openProb G (fun _ ↦ β) η σ τ) f =
      average univ (openProb G (fun _ ↦ β) η' σ' τ') f := by
    refine average_congr _ fun e hne ↦ offStar_insert G hf ?_
    by_contra! h
    exact hne (by simp only [openProb, hη e h.1 h.2, hσ _ h.1, hσ _ h.2, hτ _ h.1, hτ _ h.2])
  simpa only [average, powerset_univ, bondHistory, bondMass] using h

/-- At fixed signs and spins the attempt at a fresh vertex factors out of
any test of the blue bonds observed away from the vertex. -/
theorem bondHistory_open (β : ℝ) (η : E → Bool) (σ τ : V → Bool)
    {f : Finset E → ℝ} {v : V} {e : E}
    (hf : ∀ A B, (∀ a, G.src a ≠ v → G.dst a ≠ v → (a ∈ A ↔ a ∈ B)) → f A = f B)
    (he : G.src e = v ∨ G.dst e = v) :
    (∑ A, if e ∈ A then bondMass G (fun _ ↦ β) η σ τ A * f A else 0) =
      openProb G (fun _ ↦ β) η σ τ e * bondHistory G β η σ τ f := by
  simpa only [average, powerset_univ, bondHistory, bondMass, mul_ite, mul_zero] using
    average_open univ (openProb G (fun _ ↦ β) η σ τ) f (mem_univ e) (offStar_insert G hf he)

end
end StatMech.CMR
