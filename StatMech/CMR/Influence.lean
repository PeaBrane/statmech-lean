module

public import StatMech.CMR.ForcingIsing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-site influence in a finite Ising model

The local field counts each incident non-loop edge, preserving parallel edges.
The external field may have either sign.
-/
@[expose] public section
noncomputable section
open Finset Real

namespace StatMech.CMR.SequentialForcing

variable {V E : Type*} [DecidableEq V] (G : Network V E)

/-- The opposite endpoint of an incident edge. -/
def otherSite (x : V) (e : E) : V := if G.src e = x then G.dst e else G.src e

variable [Fintype E] (K : E → ℝ)

/-- Loops make constant contributions to the score and are excluded. -/
def influenceEdges (x : V) : Finset E :=
  univ.filter fun e ↦ (G.src e = x ∧ G.dst e ≠ x) ∨ (G.dst e = x ∧ G.src e ≠ x)

theorem otherSite_ne (x : V) {e : E} (he : e ∈ influenceEdges G x) : otherSite G x e ≠ x := by
  rcases (mem_filter.mp he).2 with ⟨h, h'⟩ | ⟨_, h⟩ <;> simp [otherSite, *]

/-- Contribution of all adjacent spins to the field at a site. -/
def neighborField (x : V) (X : Finset V) : ℝ :=
  ∑ e ∈ influenceEdges G x, K e * plusSpin X (otherSite G x e)

variable [Fintype V] (h : V → ℝ)

/-- Twice the local field is the log weight ratio for switching a spin from minus to plus. -/
theorem isingScore_insert_sub_erase (x : V) (X : Finset V) :
    isingScore G K h (insert x X) - isingScore G K h (X.erase x) =
      2 * (h x + neighborField G K x X) := by
  rw [isingScore, isingScore, add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib,
    neighborField, mul_add, add_comm (2 * h x)]
  congr 1
  · rw [mul_sum, influenceEdges, sum_filter]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases ha : G.src e = x <;> by_cases hb : G.dst e = x <;>
      simp [otherSite, plusSpin_eq, ha, hb] <;> split <;> ring
  rw [sum_eq_single x]
  · simp [plusSpin_eq]
    ring
  · intro y _ hy
    simp [plusSpin_eq, hy]
  · simp

theorem ising_mass_insert (x : V) (X : Finset V) :
    (ising G K h).mass (insert x X) =
      (ising G K h).mass (X.erase x) * exp (2 * (h x + neighborField G K x X)) := by
  simp only [ising, Weight.gibbs, one_mul, ← exp_add, ← isingScore_insert_sub_erase]
  rw [add_sub_cancel]

/-- Changing a single neighbor costs at most twice the hyperbolic tangent of its
coupling. The denominator is smallest when the field from other sources vanishes. -/
theorem tanh_flip_le (a : ℝ) {J : ℝ} (hJ : 0 ≤ J) :
    tanh (a + J) - tanh (a - J) ≤ 2 * tanh J := by
  have hden : cosh J ^ 2 ≤ cosh (a + J) * cosh (a - J) := by
    calc
      _ ≤ cosh J ^ 2 + sinh a ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = cosh a ^ 2 * cosh J ^ 2 - sinh a ^ 2 * sinh J ^ 2 := by
        rw [cosh_sq a, cosh_sq J]
        ring
      _ = _ := by rw [cosh_add, cosh_sub]; ring
  have hc := cosh_pos J
  have hn := mul_nonneg (mul_nonneg zero_le_two (sinh_nonneg_iff.mpr hJ)) hc.le
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
    div_sub_div _ _ (cosh_pos _).ne' (cosh_pos _).ne', ← sinh_sub,
    show a + J - (a - J) = 2 * J by ring, sinh_two_mul]
  refine (div_le_div_of_nonneg_left hn (pow_pos hc 2) hden).trans_eq ?_
  field_simp

omit [Fintype V] in
theorem plusSpin_mono (x : V) : Monotone fun X : Finset V ↦ plusSpin X x := by
  intro A B hAB
  by_cases ha : x ∈ A
  · simp [plusSpin_eq, ha, show x ∈ B from hAB ha]
  by_cases hb : x ∈ B <;> simp [plusSpin_eq, ha, hb]

omit [Fintype V] in
private theorem tanh_step_le {A B : Finset V} (hAB : A ≤ B) (y : V) (b : ℝ) {J : ℝ}
    (hJ : 0 ≤ J) :
    tanh (b + J * plusSpin B y) - tanh (b + J * plusSpin A y) ≤
      tanh J * (plusSpin B y - plusSpin A y) := by
  by_cases ha : y ∈ A
  · simp [plusSpin_eq, ha, show y ∈ B from hAB ha]
  by_cases hb : y ∈ B
  · simpa [plusSpin_eq, ha, hb, sub_eq_add_neg, ← two_mul, mul_comm (tanh J)] using
      tanh_flip_le b hJ
  simp [plusSpin_eq, ha, hb]

omit [Fintype V] [Fintype E] in
/-- The linear majorant minus the conditional mean is increasing. The induction changes
one edge contribution at a time, so the same neighbor may occur more than once. -/
theorem monotone_influence (s : Finset E) (y : E → V) (b : ℝ) (hK : ∀ e ∈ s, 0 ≤ K e) :
    Monotone fun X : Finset V ↦ (∑ e ∈ s, tanh (K e) * plusSpin X (y e)) -
      tanh (b + ∑ e ∈ s, K e * plusSpin X (y e)) := by
  classical
  intro A B hAB
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert e s he ih =>
    simp only [sum_insert he, ← add_assoc]
    have hs := ih (b + K e * plusSpin A (y e)) (fun i hi ↦ hK i (mem_insert_of_mem hi))
    have hstep := tanh_step_le hAB (y e) (b + ∑ i ∈ s, K i * plusSpin B (y i))
      (hK e (mem_insert_self _ _))
    rw [add_right_comm b _ (K e * plusSpin B (y e)),
      add_right_comm b _ (K e * plusSpin A (y e))] at hstep
    linarith only [hs, hstep]

/-- Mean spin under a law on sets of plus sites. -/
def spinMean (μ : Weight (Finset V)) (x : V) : ℝ := μ.expect fun X ↦ plusSpin X x

theorem spinMean_le_one (μ : Weight (Finset V)) (x : V) : spinMean μ x ≤ 1 := by
  refine le_trans ?_ (μ.expect_const (1 : ℝ)).le
  refine μ.expect_mono fun X ↦ ?_
  rw [plusSpin_eq]
  split <;> simp

theorem neg_one_le_spinMean (μ : Weight (Finset V)) (x : V) : -1 ≤ spinMean μ x := by
  refine le_trans (μ.expect_const (-1 : ℝ)).ge ?_
  refine μ.expect_mono fun X ↦ ?_
  rw [plusSpin_eq]
  split <;> simp

omit [Fintype E] in
theorem expect_spinSum (μ : Weight (Finset V)) (s : Finset E) (y : E → V) :
    μ.expect (fun X ↦ ∑ e ∈ s, K e * plusSpin X (y e)) = ∑ e ∈ s, K e * spinMean μ (y e) := by
  simp only [spinMean, Weight.expect_prob, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ sum_congr rfl fun X _ ↦ ?_
  exact mul_left_comm _ _ _

omit [Fintype E] in
/-- The change in the mean field is a sum of changes in the neighboring spin means. -/
theorem expect_spinSum_sub (μ ν : Weight (Finset V)) (s : Finset E) (y : E → V) :
    ν.expect (fun X ↦ ∑ e ∈ s, K e * plusSpin X (y e)) -
      μ.expect (fun X ↦ ∑ e ∈ s, K e * plusSpin X (y e)) =
      ∑ e ∈ s, K e * (spinMean ν (y e) - spinMean μ (y e)) := by
  simp only [expect_spinSum, mul_sub, sum_sub_distrib]

omit [Fintype E] in
private theorem expect_influence (μ : Weight (Finset V)) (s : Finset E) (y : E → V)
    (f : Finset V → ℝ) :
    μ.expect (fun X ↦ (∑ e ∈ s, tanh (K e) * plusSpin X (y e)) - f X) =
      (∑ e ∈ s, tanh (K e) * spinMean μ (y e)) - μ.expect f := by
  rw [← expect_spinSum (fun e ↦ tanh (K e)) μ s y]
  simp only [Weight.expect_prob, mul_sub, sum_sub_distrib]

omit [Fintype E] in
/-- Finite Dobrushin comparison from stochastic order and the single-site mean
equation under each law. No choice of a joint coupling is needed. -/
theorem meanGap_le {μ ν : Weight (Finset V)}
    (hord : ∀ f : Finset V → ℝ, Monotone f → μ.expect f ≤ ν.expect f)
    (x : V) (s : Finset E) (y : E → V) (b : ℝ) (hK : ∀ e ∈ s, 0 ≤ K e)
    (hμ : spinMean μ x = μ.expect fun X ↦ tanh (b + ∑ e ∈ s, K e * plusSpin X (y e)))
    (hν : spinMean ν x = ν.expect fun X ↦ tanh (b + ∑ e ∈ s, K e * plusSpin X (y e))) :
    spinMean ν x - spinMean μ x ≤
      ∑ e ∈ s, tanh (K e) * (spinMean ν (y e) - spinMean μ (y e)) := by
  have hdiff := hord _ (monotone_influence K s y b hK)
  rw [expect_influence, expect_influence, ← hμ, ← hν] at hdiff
  simp_rw [mul_sub, sum_sub_distrib]
  linarith only [hdiff]

private theorem sum_zero_of_pairs (x : V) (f : Finset V → ℝ)
    (hp : ∀ X, f (insert x X) + f (X.erase x) = 0) : ∑ X, f X = 0 := by
  let flip (X : Finset V) := if x ∈ X then X.erase x else insert x X
  have hi : Function.Involutive flip := by
    intro X
    by_cases hx : x ∈ X
    · simp [flip, hx, insert_erase hx]
    · simp [flip, hx, erase_insert hx]
  have he : ∑ X, f (flip X) = ∑ X, f X := Equiv.sum_comp hi.toPerm f
  have hz : (∑ X, f X) + ∑ X, f (flip X) = 0 := by
    rw [← sum_add_distrib]
    refine sum_eq_zero fun X _ ↦ ?_
    by_cases hx : x ∈ X
    · simpa [flip, hx, insert_eq_of_mem hx] using hp X
    rw [add_comm]
    simpa [flip, hx, erase_eq_of_notMem hx] using hp X
  rw [he] at hz
  linarith only [hz]

private theorem tanh_balance {a u v : ℝ} (h : u = v * exp (2 * a)) :
    u * (1 - tanh a) + v * (-1 - tanh a) = 0 := by
  have he : u * exp (-a) = v * exp a := by
    rw [h, mul_assoc, ← exp_add, show 2 * a + -a = a by ring]
  rw [tanh_eq]
  have hp := add_pos (exp_pos a) (exp_pos (-a))
  field_simp
  linarith only [he]

/-- Pairing opposite spins proves the heat-bath equation even when some pairs have
zero weight. The displayed field is unchanged by resampling the site. -/
theorem spinMean_eq_of_ratio (μ : Weight (Finset V)) (x : V) (F : Finset V → ℝ)
    (hF : ∀ X, F (insert x X) = F X ∧ F (X.erase x) = F X)
    (hr : ∀ X, μ.mass (insert x X) = μ.mass (X.erase x) * exp (2 * F X)) :
    spinMean μ x = μ.expect fun X ↦ tanh (F X) := by
  simp only [spinMean, Weight.expect, smul_eq_mul]
  congr 1
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine sum_zero_of_pairs x _ fun X ↦ ?_
  simp only [plusSpin_eq, mem_insert_self, notMem_erase, ↓reduceIte, (hF X).1, (hF X).2]
  exact tanh_balance (hr X)

omit [Fintype V] in
theorem neighborField_independent (x : V) (X : Finset V) :
    neighborField G K x (insert x X) = neighborField G K x X ∧
      neighborField G K x (X.erase x) = neighborField G K x X := by
  constructor <;> refine sum_congr rfl fun e he ↦ ?_ <;>
    simp [plusSpin_eq, otherSite_ne G x he]

omit [Fintype V] in
private theorem localField_independent (x : V) (X : Finset V) :
    h x + neighborField G K x (insert x X) = h x + neighborField G K x X ∧
      h x + neighborField G K x (X.erase x) = h x + neighborField G K x X := by
  obtain ⟨hi, he⟩ := neighborField_independent G K x X
  rw [hi, he]
  exact ⟨rfl, rfl⟩

theorem ising_spinMean (x : V) :
    spinMean (ising G K h) x =
      (ising G K h).expect fun X ↦ tanh (h x + neighborField G K x X) :=
  spinMean_eq_of_ratio _ x (fun X ↦ h x + neighborField G K x X)
    (localField_independent G K h x) (ising_mass_insert G K h x)

open Reveal

/-- A site fixed by a history has its prescribed conditional mean. -/
theorem spinMean_condition_fixed {μ : Weight (Finset V)} {H : Finset V → Prop}
    (hp : 0 < event μ H) (x : V) (a : ℝ) (hx : ∀ X, H X → plusSpin X x = a) :
    spinMean (condition _ H hp) x = a := by
  refine Eq.trans ?_ ((condition _ H hp).expect_const a)
  rw [spinMean, Weight.expect_prob, Weight.expect_prob]
  refine sum_congr rfl fun X _ ↦ ?_
  by_cases hX : H X
  · rw [hx X hX]
  simp [Weight.prob, condition, hX]

/-- Conditioning on any event insensitive to the spin at `x` preserves its local equation. -/
theorem condition_ising_spinMean (x : V) {H : Finset V → Prop}
    (hp : 0 < event (ising G K h) H) (hx : ∀ X, H (insert x X) ↔ H (X.erase x)) :
    spinMean (condition _ H hp) x =
      (condition _ H hp).expect fun X ↦ tanh (h x + neighborField G K x X) := by
  refine spinMean_eq_of_ratio _ x (fun X ↦ h x + neighborField G K x X)
    (localField_independent G K h x) fun X ↦ ?_
  by_cases hA : H (X.erase x)
  · simp [condition, hA, (hx X).2 hA, Weight.prob, ising_mass_insert G K h x X, mul_assoc]
  simp [condition, hA, mt (hx X).1 hA]

/-- Ordered positive-probability histories of the same ferromagnetic Ising model.
Both must leave `x` free. A common fixed past and additional upper plus pins are
allowed, even when the field has mixed signs. -/
theorem condition_ising_meanGap_le (hK : ∀ e, 0 ≤ K e) (x : V) {H P : Finset V → Prop}
    (ho : OrderedHistories H P) (hp : 0 < event (ising G K h) H)
    (hq : 0 < event (ising G K h) P) (hx : ∀ X, H (insert x X) ↔ H (X.erase x))
    (hy : ∀ X, P (insert x X) ↔ P (X.erase x)) :
    let d := fun y ↦ spinMean (condition _ P hq) y - spinMean (condition _ H hp) y
    0 ≤ d x ∧ d x ≤ ∑ e ∈ influenceEdges G x, tanh (K e) * d (otherSite G x e) := by
  have hhol := (ising_holley G K h hK).under ho hp hq
  exact ⟨sub_nonneg.mpr (Weight.expect_holley _ _ hhol (plusSpin_mono x)),
    meanGap_le K (fun _ hf ↦ Weight.expect_holley _ _ hhol hf)
      x (influenceEdges G x) (otherSite G x) (h x) (fun e _ ↦ hK e)
      (condition_ising_spinMean G K h x hp hx) (condition_ising_spinMean G K h x hq hy)⟩

omit [Fintype V] [Fintype E] in
/-- Tilting a spin sum only changes the external field. -/
def shiftField (s : Finset E) (y : E → V) (r : ℝ) (x : V) : ℝ :=
  h x + ∑ e ∈ s, if y e = x then r * K e else 0

theorem ising_mass_shift (s : Finset E) (y : E → V) (r : ℝ) (X : Finset V) :
    (ising G K (shiftField K h s y r)).mass X =
      (ising G K h).mass X * exp (r * ∑ e ∈ s, K e * plusSpin X (y e)) := by
  simp only [ising, Weight.gibbs, one_mul, ← exp_add, isingScore, shiftField,
    add_mul, sum_add_distrib, sum_mul, add_assoc]
  rw [sum_comm (s := univ) (t := s), mul_sum]
  congr 3
  refine sum_congr rfl fun e _ ↦ ?_
  simp [ite_mul, mul_assoc]

end StatMech.CMR.SequentialForcing
