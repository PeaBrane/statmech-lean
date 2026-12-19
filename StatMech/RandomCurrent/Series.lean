module

public import StatMech.RandomCurrent.Common
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Integer currents and parity sums

For the currents in Section 7 of the Ising one-arm paper, `hasSum_Z` recovers the
source partition function from the original factorial weights. `hasSum_sector` and
`hasSum_observable` retain the full occupied set of a pair, including the ghost edges.
The identities hold for real couplings. Their probabilistic use requires nonnegative
weights and positive normalizing constants.
-/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.RandomCurrent

namespace Series

/-- Unnormalized current weight on a single edge. -/
def coeff (t : ℝ) (n : ℕ) : ℝ := t ^ n / n.factorial

@[simp] theorem coeff_zero (t : ℝ) : coeff t 0 = 1 := by simp [coeff]

theorem hasSum_coeff (t : ℝ) : HasSum (coeff t) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

/-- Summing the edge multiplicities in a parity class gives its hyperbolic weight. -/
theorem hasSum_single (t : ℝ) (p : Bit) :
    HasSum (fun n : ℕ ↦ if (n : Bit) = p then coeff t n else 0) (single t p) := by
  have two : (2 : Bit) = 0 := by decide
  have hp : p = 0 ∨ p = 1 := by revert p; decide
  rcases hp with rfl | rfl
  · rw [single, ite_eq_left rfl, ← add_zero (Real.cosh t)]
    apply HasSum.even_add_odd
    · simpa [coeff, two] using Real.hasSum_cosh t
    · simp [two]
  · rw [single, ite_eq_right one_ne_zero, ← zero_add (Real.sinh t)]
    apply HasSum.even_add_odd
    · simp [two]
    · simpa [coeff, two] using Real.hasSum_sinh t

/-- Retaining positivity as well as parity separates zero, positive even, and odd. -/
theorem hasSum_positive (t : ℝ) (p : Bit) :
    HasSum (fun n : ℕ ↦ if (n : Bit) = p ∧ 0 < n then coeff t n else 0)
      (single t p - if p = 0 then 1 else 0) := by
  refine ((hasSum_single t p).sub (hasSum_ite_eq 0 (if p = 0 then 1 else 0))).congr_fun ?_
  intro n
  cases n with
  | zero => simp [eq_comm]
  | succ k => simp

private theorem hasSum_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ} {s t : ℝ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun k : α × β ↦ f k.1 * g k.2) (s * t) := by
  refine hf.mul hg (summable_mul_of_summable_norm ?_ ?_)
  · simpa only [Real.norm_eq_abs] using hf.summable.abs
  · simpa only [Real.norm_eq_abs] using hg.summable.abs

/-- A pair is occupied exactly when the multiplicities are not both zero. -/
def occupied (n m : ℕ) : Bool := decide (0 < n + m)

theorem hasSum_joint (t : ℝ) (inside : Bool) (p r : Bit) (b : Bool) :
    HasSum (fun k : ℕ × ℕ ↦
      if (k.1 : Bit) = p ∧ (k.2 : Bit) = r ∧ occupied k.1 k.2 = b then
        coeff (if inside then t else 0) k.1 * coeff t k.2 else 0)
      (joint t inside p r b) := by
  have hc := hasSum_ite_eq ((0, 0) : ℕ × ℕ) (if p = 0 ∧ r = 0 then (1 : ℝ) else 0)
  cases b
  · refine hc.congr_fun ?_
    rintro ⟨m,n⟩
    by_cases hz : m = 0 ∧ n = 0
    · obtain ⟨rfl,rfl⟩ := hz
      simp [occupied, eq_comm]
    · have hpos : 0 < m + n := by omega
      simp [occupied, hpos, hz]
  · have h := hasSum_mul (hasSum_single (if inside then t else 0) p) (hasSum_single t r)
    refine (h.sub hc).congr_fun ?_
    rintro ⟨m,n⟩
    by_cases hz : m = 0 ∧ n = 0
    · obtain ⟨rfl,rfl⟩ := hz
      by_cases hp : p = 0 <;> simp [occupied, eq_comm, hp]
    · have hpos : 0 < m + n := by omega
      by_cases hp : (m : Bit) = p <;> simp [occupied, hpos, hz, hp, mul_ite]

/-- Finite products of absolutely convergent real series, indexed by all choices
of the summation index at each edge. -/
theorem hasSum_product {E α : Type*} [Fintype E] (f : E → α → ℝ) (s : E → ℝ)
    (h : ∀ e, HasSum (f e) (s e)) :
    HasSum (fun n : E → α ↦ ∏ e, f e (n e)) (∏ e, s e) := by
  revert f s h
  refine Fintype.induction_empty_option (P := fun E ↦ ∀ (f : E → α → ℝ) (s : E → ℝ),
    (∀ e, HasSum (f e) (s e)) →
      HasSum (fun n : E → α ↦ ∏ e, f e (n e)) (∏ e, s e)) ?_ ?_ ?_ E
  · intro A B _ e ih f s h
    let := Fintype.ofEquiv _ e.symm
    rw [← e.prod_comp s, ← (e.arrowCongr (Equiv.refl α)).hasSum_iff]
    refine (ih (fun i ↦ f (e i)) (fun i ↦ s (e i)) (fun i ↦ h (e i))).congr_fun ?_
    intro n
    dsimp only [Function.comp_apply]
    rw [← e.prod_comp]
    simp
  · intro f s _
    simp
  · intro A _ ih f s h
    rw [Fintype.prod_option]
    have hs := ih (fun i ↦ f (some i)) (fun i ↦ s (some i)) (fun i ↦ h (some i))
    have hp := hasSum_mul (h none) hs
    refine (Equiv.piOptionEquivProd.hasSum_iff.mpr hp).congr_fun ?_
    intro n
    simp [Fintype.prod_option]

variable {V E : Type*}

/-- The parity map on integer-valued currents. -/
def parity (n : E → ℕ) : E → Bit := fun e ↦ n e

/-- The support of the sum of two currents, before discarding ghost edges. -/
def support (n m : E → ℕ) : E → Bool := fun e ↦ occupied (n e) (m e)

variable [Fintype E]

/-- The full multiplicity weight on the finite network. -/
def weight (J : E → ℝ) (n : E → ℕ) : ℝ := ∏ e, coeff (J e) (n e)

theorem hasSum_mass (J : E → ℝ) (p : E → Bit) :
    HasSum (fun n : E → ℕ ↦ if parity n = p then weight J n else 0) (mass J p) := by
  refine (hasSum_product _ _ (fun e ↦ hasSum_single (J e) (p e))).congr_fun ?_
  intro n
  simp [weight, Finset.prod_ite_zero, funext_iff, parity]

/-- Reassemble the parity classes for a prescribed source constraint. -/
theorem hasSum_Z (G : Network V E) (J : E → ℝ) (a : (V → Bit) → Bit) :
    HasSum (fun n : E → ℕ ↦ if flux G (parity n) = a then weight J n else 0)
      (Z G J a) := by
  have h (p : E → Bit) : HasSum
      (fun n : E → ℕ ↦ if parity n = p then
        (if flux G p = a then weight J n else 0) else 0)
      (if flux G p = a then mass J p else 0) := by
    by_cases hp : flux G p = a
    · simpa [hp] using hasSum_mass J p
    · simp [hp]
  refine (hasSum_sum (s := Finset.univ) (fun p _ ↦ h p)).congr_fun ?_
  intro n
  simp

variable [DecidableEq E]

theorem hasSum_jointMass (J : E → ℝ) (I : Finset E) (p r : E → Bit) (b : E → Bool) :
    HasSum (fun k : (E → ℕ) × (E → ℕ) ↦
      if parity k.1 = p ∧ parity k.2 = r ∧ support k.1 k.2 = b then
        weight (mask I J) k.1 * weight J k.2 else 0)
      (jointMass J I p r b) := by
  apply (Equiv.arrowProdEquivProdArrow E (fun _ ↦ ℕ) (fun _ ↦ ℕ)).hasSum_iff.mp
  refine (hasSum_product _ _ (fun e ↦
    hasSum_joint (J e) (decide (e ∈ I)) (p e) (r e) (b e))).congr_fun ?_
  intro n
  simp [weight, mask, parity, support, Finset.prod_ite_zero, funext_iff, forall_and,
    Finset.prod_mul_distrib]

/-- The finite sector is exactly the sum over pairs of integer currents with the
specified sources and occupied set. Zero coupling outside `I` forces zero multiplicity
of the first current there. -/
theorem hasSum_sector (G : Network V E) (J : E → ℝ) (I : Finset E)
    (a c : (V → Bit) → Bit) (b : E → Bool) :
    HasSum (fun k : (E → ℕ) × (E → ℕ) ↦
      if support k.1 k.2 = b ∧
          (flux G (parity k.1) = a ∧ flux G (parity k.2) = c) then
        weight (mask I J) k.1 * weight J k.2 else 0)
      (sector G J I a c b) := by
  have h (p r : E → Bit) : HasSum
      (fun k : (E → ℕ) × (E → ℕ) ↦
        if parity k.1 = p then
          if parity k.2 = r then
            if support k.1 k.2 = b ∧ (flux G p = a ∧ flux G r = c) then
              weight (mask I J) k.1 * weight J k.2 else 0
          else 0
        else 0)
      (if flux G p = a ∧ flux G r = c then jointMass J I p r b else 0) := by
    by_cases hs : flux G p = a ∧ flux G r = c
    · simpa only [hs, and_true, ite_true, ite_and] using hasSum_jointMass J I p r b
    · simp [hs]
  refine (hasSum_sum (s := Finset.univ) (fun p _ ↦
    hasSum_sum (s := Finset.univ) (fun r _ ↦ h p r))).congr_fun ?_
  intro k
  simp

/-- The two-current identity for every test depending on the occupied bonds. -/
theorem hasSum_observable (G : Network V E) (J : E → ℝ) (I : Finset E)
    (a c : (V → Bit) → Bit) (F : (E → Bool) → ℝ) :
    HasSum (fun k : (E → ℕ) × (E → ℕ) ↦
      if flux G (parity k.1) = a ∧ flux G (parity k.2) = c then
        weight (mask I J) k.1 * weight J k.2 * F (support k.1 k.2) else 0)
      (∑ b, sector G J I a c b * F b) := by
  refine (hasSum_sum (s := Finset.univ) (fun b _ ↦
    (hasSum_sector G J I a c b).mul_right (F b))).congr_fun ?_
  intro k
  simp [ite_and, ite_mul]

theorem weight_mask_eq_zero (J : E → ℝ) (I : Finset E) (n : E → ℕ) {e : E}
    (he : e ∉ I) (hn : n e ≠ 0) : weight (mask I J) n = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [mask, he, coeff, zero_pow hn])

end Series
end StatMech.RandomCurrent
