module

public import StatMech.RandomCurrent.Environment
public import StatMech.RandomCurrent.Series

/-! Parity structure in §7 of the Ising one-arm paper, with the exact multiplicities
of the second current prescribed on the ghost edges. Source restrictions are constant
on each fixed pair of parities, so they cancel from the conditional probabilities. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent.Series

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Weight of a pair in a fixed parity environment with ghost values `g`, additionally
observing the bond indicators `z` on an interior set `s`. -/
def ghostCylinder (J : E → ℝ) (I : Finset E) (p r : E → Bit) (g : E → ℕ)
    (s : Finset E) (z : E → Bool) (k : (E → ℕ) × (E → ℕ)) : ℝ :=
  if parity k.1 = p ∧ parity k.2 = r ∧ (∀ e, e ∉ I → k.2 e = g e) ∧
      ∀ e ∈ s, support k.1 k.2 e = z e then
    weight (mask I J) k.1 * weight J k.2 else 0

/-- One factor of the environment weight. The first current has vanishing
multiplicity on every ghost edge. -/
def ghostFactor (J : E → ℝ) (I : Finset E) (p r : E → Bit) (g : E → ℕ) (e : E) : ℝ :=
  if e ∈ I then single (J e) (p e) * single (J e) (r e)
  else if p e = 0 ∧ (g e : Bit) = r e then coeff (J e) (g e) else 0

omit [Fintype E] in
private theorem hasSum_ghostFactor (J : E → ℝ) (I : Finset E) (p r : E → Bit)
    (g : E → ℕ) {s : Finset E} (hs : s ⊆ I) (z : E → Bool) (e : E) :
    HasSum (fun k : ℕ × ℕ ↦
      if (k.1 : Bit) = p e ∧ (k.2 : Bit) = r e ∧ (e ∉ I → k.2 = g e) ∧
          (e ∈ s → occupied k.1 k.2 = z e) then
        coeff (mask I J e) k.1 * coeff (J e) k.2 else 0)
      (ghostFactor J I p r g e *
        (if e ∈ s then (Weight.bernoulli (openProb (J e) true (p e) (r e))).prob (z e)
          else 1)) := by
  by_cases he : e ∈ I
  · by_cases h : e ∈ s
    · simpa [h, he, mask, ghostFactor, joint_eq_bernoulli] using
        hasSum_joint (J e) true (p e) (r e) (z e)
    simp only [ghostFactor, he, ↓reduceIte, h, mul_one]
    have heq := sum_joint (J e) true (p e) (r e)
    simp only [↓reduceIte] at heq
    rw [← heq]
    refine (hasSum_sum (s := univ)
      (fun b _ ↦ hasSum_joint (J e) true (p e) (r e) b)).congr_fun ?_
    intro k
    simp [mask, he, ite_and]
  have h : e ∉ s := fun hem ↦ he (hs hem)
  simp only [ghostFactor, he, h, ↓reduceIte, mul_one]
  refine (hasSum_ite_eq ((0, g e) : ℕ × ℕ)
    (if p e = 0 ∧ (g e : Bit) = r e then coeff (J e) (g e) else 0)).congr_fun ?_
  rintro ⟨m,n⟩
  cases m with
  | zero =>
    by_cases hn : n = g e
    · subst n
      simp [eq_comm]
    simp [hn]
  | succ m => simp [mask, he, coeff]

theorem hasSum_ghostCylinder (J : E → ℝ) (I : Finset E) (p r : E → Bit)
    (g : E → ℕ) {s : Finset E} (hs : s ⊆ I) (z : E → Bool) :
    HasSum (ghostCylinder J I p r g s z) ((∏ e, ghostFactor J I p r g e) *
      ∏ e ∈ s, (Weight.bernoulli (openProb (J e) true (p e) (r e))).prob (z e)) := by
  have h := hasSum_product _ _ (fun e ↦ hasSum_ghostFactor J I p r g hs z e)
  simp only [prod_mul_distrib, prod_ite_mem, univ_inter] at h
  apply (Equiv.arrowProdEquivProdArrow E (fun _ ↦ ℕ) (fun _ ↦ ℕ)).hasSum_iff.mp
  refine h.congr_fun ?_
  intro n
  simp [ghostCylinder, weight, parity, support, prod_ite_zero, funext_iff, forall_and,
    prod_mul_distrib]

/-- The remaining interior indicators are independent Bernoulli variables conditionally
on both parities, all ghost multiplicities, and any disjoint interior observations.
Take `u = ∅` for the parity lemma and `u = I \\ s` for the exploration step. -/
theorem parity_structure (J : E → ℝ) (I : Finset E) (p r : E → Bit)
    (g : E → ℕ) {s u : Finset E} (hs : s ⊆ I) (hu : u ⊆ I) (hd : Disjoint u s) (z : E → Bool)
    (h : 0 < ∑' k, ghostCylinder J I p r g u z k) :
    (∑' k, ghostCylinder J I p r g (u ∪ s) z k) / (∑' k, ghostCylinder J I p r g u z k) =
      ∏ e ∈ s, (Weight.bernoulli (openProb (J e) true (p e) (r e))).prob (z e) := by
  rw [div_eq_iff h.ne', (hasSum_ghostCylinder J I p r g (union_subset hu hs) z).tsum_eq,
    (hasSum_ghostCylinder J I p r g hu z).tsum_eq, prod_union hd, ← mul_assoc, mul_comm]

end StatMech.RandomCurrent.Series
