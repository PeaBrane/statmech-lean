module

public import StatMech.Analysis.Punctured
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The affine-line degree argument for three-state Potts spin moments.
The analytic input is a norm on a generic line after removing the prescribed pair powers. -/
@[expose] public section
noncomputable section
open Filter Finset Topology
namespace StatMech.ThreeState

def sign (s : Bool) : ℝ := if s then 1 else -1

/-- Pair exponents in units of 1/15. Parameter t is 4 at first appearance or
8 after cancellation of the equal-charge spin channel. -/
def pair (t : ℝ) (a b : Bool) : ℝ := if a = b then t else -2

variable {n : ℕ}

def cost (t : ℝ) (s : Fin n → Bool) : ℝ :=
  n + ∑ i, ∑ j, if i < j then pair t (s i) (s j) else 0

theorem cost_identity (t : ℝ) (s : Fin n → Bool) :
    4 * cost t s = (t - 2) * (n : ℝ)^2 + (4 - 2*t) * n +
      (t + 2) * (∑ i, sign (s i))^2 := by
  let p := fun i j => if i < j then pair t (s i) (s j) else 0
  have hp (i j : Fin n) :
      2 * (p i j + p j i) =
        (t - 2) + (t + 2) * sign (s i) * sign (s j) - (if i = j then 2*t else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp only [p, h, not_lt.mpr h.le, h.ne, ite_true, ite_false]
      cases s i <;> cases s j <;> norm_num [pair, sign] <;> ring
    · subst j
      cases s i <;> simp [p, sign] <;> ring
    · simp only [p, h, not_lt.mpr h.le, h.ne', ite_true, ite_false]
      cases s i <;> cases s j <;> norm_num [pair, sign] <;> ring
  have h := congrArg (fun f : Fin n → Fin n → ℝ => ∑ i, ∑ j, f i j)
    (funext fun i => funext (hp i))
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ,
    ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul] at h
  rw [sum_comm (f := fun i j => p j i)] at h
  change 4 * ((n : ℝ) + ∑ i, ∑ j, p i j) = _
  linarith only [h]

/-- Only regular points need a holomorphic branch. At the excluded collisions
the normalized profile can be assigned zero, provided it stays bounded nearby. -/
def PuncturedLine (u : ℂ → ℝ) : Prop :=
  ∃ (S : Finset ℂ) (D : ℕ), (∀ w, 0 ≤ u w) ∧ (∃ w ∉ S, 0 < u w) ∧
    (∀ a ∈ S, ∃ M : ℝ, ∀ᶠ w in 𝓝 a, u w ≤ M) ∧
    ∀ z ∉ S, ∃ f : ℂ → EuclideanSpace ℂ (Fin D),
      (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) ∧ ∀ᶠ w in 𝓝 z, u w = ‖f w‖

theorem PuncturedLine.exponent_nonneg {u : ℂ → ℝ} (h : PuncturedLine u) {K d : ℝ}
    (hg : ∀ᶠ w in cocompact ℂ, u w ≤ K * ‖w‖ ^ d) : 0 ≤ d := by
  obtain ⟨S, D, hu, hne, hb, hf⟩ := h
  refine punctured_exponent_nonneg S hu ?_ hb hne hg
  intro z hz
  obtain ⟨f, hd, he⟩ := hf z hz
  exact SupportedAt.of_local_norm hd he

/-- A nonzero factor of weight b on a generic affine line. The norm has been
divided by the pair powers. The local data and the asymptotic
bound must come from the model. -/
def LineWitness (s : Fin n → Bool) (t b : ℝ) : Prop :=
  ∃ (u : ℂ → ℝ) (K : ℝ), (PuncturedLine u ∨
    ((∃ z, 0 < u z) ∧ (CircleMeans u ∨
      (Continuous u ∧ ∃ d : ℕ, NormCharts (EuclideanSpace ℂ (Fin d)) u)))) ∧
    ∀ᶠ z in cocompact ℂ, u z ≤ K * ‖z‖ ^ (b - cost t s / 15)

theorem weight_bound {s : Fin n → Bool} {t b : ℝ} (h : LineWitness s t b) :
    cost t s ≤ 15*b := by
  obtain ⟨_, _, hp | ⟨hne, hm | ⟨hc, _, hchart⟩⟩, hg⟩ := h
  · linarith [hp.exponent_nonneg hg]
  · linarith [hm.exponent_nonneg hne hg]
  · linarith [hchart.exponent_nonneg hc hne hg]

/-- A first appearance with weight at most three needs at most ten spins. -/
theorem first_appearance {s : Fin n → Bool} {b : ℝ} (h : LineWitness s 4 b)
    (hb : b ≤ 3) : n ≤ 10 := by
  by_contra! hgt
  have h11 : (11 : ℝ) ≤ n := by exact_mod_cast (show 11 ≤ n from hgt)
  nlinarith [cost_identity 4 s, weight_bound h, sq_nonneg (∑ i, sign (s i))]

theorem no_vacuum_difference (s : Fin n → Bool) (hn : 2 < n) :
    ¬ LineWitness s 8 0 := by
  intro h
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n from hn)
  nlinarith [cost_identity 8 s, weight_bound h, sq_nonneg (∑ i, sign (s i))]

/-- If every first discrepancy produces a vacuum line witness, the two hierarchies
agree in all degrees. This does not construct the conformal blocks or the witnesses. -/
theorem hierarchy_unique {M : ℕ → Type*} (f g : ∀ k, M k)
    (base : ∀ k ≤ 2, f k = g k)
    (channels : ∀ k > 2, f (k - 1) = g (k - 1) → f k ≠ g k →
      ∃ s : Fin k → Bool, LineWitness s 8 0) : f = g := by
  funext k
  induction k with
  | zero => exact base 0 (by decide)
  | succ k ih =>
    by_cases h : k + 1 ≤ 2
    · exact base _ h
    by_contra hne
    obtain ⟨s, hs⟩ := channels (k + 1) (not_le.mp h) ih hne
    exact no_vacuum_difference s (not_le.mp h) hs

end StatMech.ThreeState
