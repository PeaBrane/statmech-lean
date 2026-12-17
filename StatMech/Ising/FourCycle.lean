module

public import StatMech.Finite.Gibbs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The checkerboard cut of the four-cycle with fair quenched ±1 disorder.
Vertices are 0,1,2,3 and edges are 01,12,23,30 in that order. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.FourCycle

/-- The four bits encode either spins or couplings. False represents +1. -/
abbrev Quad := Bool × Bool × Bool × Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_xor (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> norm_num [sign]

/-- Bond signs Jᵢⱼ σᵢ σⱼ. -/
def bonds (J s : Quad) : Quad :=
  let (a,b,c,d) := J
  let (i,j,k,l) := s
  (a ^^ (i ^^ j), b ^^ (j ^^ k), c ^^ (k ^^ l), d ^^ (l ^^ i))

/-- The cut δ{0,2} contains every edge, hence its energy is also the Gibbs score. -/
def energy (y : Quad) : ℝ := sign y.1 + sign y.2.1 + sign y.2.2.1 + sign y.2.2.2

def parity (y : Quad) : ℝ := sign y.1 * sign y.2.1 * sign y.2.2.1 * sign y.2.2.2

def coin (t : ℝ) (b : Bool) : ℝ := (1 + t * sign b) / 2

def mass (t : ℝ) (y : Quad) : ℝ := coin t y.1 * coin t y.2.1 * coin t y.2.2.1 * coin t y.2.2.2

/-- Expectation for independent signs with P(+1) = (1 + tanh β)/2. -/
def P (β : ℝ) (f : ℝ → ℝ) : ℝ := ∑ y : Quad, mass (tanh β) y * f (energy y)

/-- Expectation for uniform couplings followed by a free Gibbs spin sample. -/
def Q (β : ℝ) (f : ℝ → ℝ) : ℝ := Weight.quenched β energy bonds (f ∘ energy)

theorem bonds_involutive (s : Quad) : Function.Involutive (fun J => bonds J s) := by
  rintro ⟨a,b,c,d⟩
  rcases s with ⟨i,j,k,l⟩
  simp [bonds]

@[simp] theorem sign_false : sign false = 1 := rfl
@[simp] theorem sign_true : sign true = -1 := rfl

theorem parity_bonds (J s : Quad) : parity (bonds J s) = parity J := by
  rcases J with ⟨a,b,c,d⟩
  rcases s with ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [parity, bonds, sign_xor] <;> simp only [sign_true, sign_false] <;> ring

theorem exp_coin (β : ℝ) (b : Bool) :
    exp (β * sign b) = (2 * cosh β) * coin (tanh β) b := by
  have hc := (cosh_pos β).ne'
  cases b <;> simp [sign, coin, tanh_eq_sinh_div_cosh]
  · rw [← cosh_add_sinh β]
    field_simp
  · rw [← cosh_sub_sinh β]
    field_simp
    ring

theorem exp_energy (β : ℝ) (y : Quad) :
    exp (β * energy y) = (2 * cosh β) ^ 4 * mass (tanh β) y := by
  simp only [energy, mul_add, exp_add, exp_coin, mass]
  ring

set_option maxHeartbeats 1200000 in
theorem cycle_sum (t : ℝ) (J : Quad) :
    ∑ s : Quad, mass t (bonds J s) = 1 + t ^ 4 * parity J := by
  rcases J with ⟨a,b,c,d⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bonds, mass, coin, sign_xor, parity]
  simp only [sign_true, sign_false]
  ring

theorem partition (β : ℝ) (J : Quad) :
    (Weight.gibbs β (fun s => energy (bonds J s))).total =
      (2 * cosh β) ^ 4 * (1 + tanh β ^ 4 * parity J) := by
  change ∑ s, exp (β * energy (bonds J s)) = _
  simp_rw [exp_energy]
  rw [← mul_sum, cycle_sum]

/-- The cycle parity likelihood ratio, derived from the Gibbs experiment. -/
theorem cycle_law (β : ℝ) (f : ℝ → ℝ) :
    Q β f = ∑ y : Quad, mass (tanh β) y / (1 + tanh β ^ 4 * parity y) * f (energy y) := by
  have hi (J s : Quad) :
      (Weight.gibbs β (fun r => energy (bonds (bonds J s) r))).total =
      (Weight.gibbs β (fun r => energy (bonds J r))).total := by
    rw [partition, partition, parity_bonds]
  rw [Q, Weight.gauge_sum β energy bonds bonds_involutive hi,
    inv_mul_cancel₀ (by positivity : (Fintype.card Quad : ℝ) ≠ 0), one_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [partition, exp_energy, mul_div_mul_left _ _ (by positivity : (2 * cosh β) ^ 4 ≠ 0)]
  rfl

theorem tanh_bounds {β : ℝ} (hb : 0 < β) : 0 < tanh β ∧ tanh β < 1 := by
  refine ⟨?_, tanh_lt_one β⟩
  rw [tanh_eq]
  exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by positivity)

set_option maxHeartbeats 1500000 in
theorem test_difference {β : ℝ} (hb : 0 < β) (f : ℝ → ℝ)
    (h₀ : f 0 = 0) (h₂ : f (-2) = f 2) (h₄ : f (-4) = f 4) :
    Q β f - P β f =
      (tanh β) ^ 4 / 2 * f 2 -
      (tanh β) ^ 4 * (1 + 6 * (tanh β)^2 + (tanh β)^4) / (8 * (1 + (tanh β)^4)) * f 4 := by
  rw [cycle_law, P]
  obtain ⟨hp, ht⟩ := tanh_bounds hb
  generalize tanh β = t at *
  have hm : 0 < 1 - t ^ 4 := sub_pos.mpr (pow_lt_one₀ hp.le ht (by decide))
  have he : 0 < 1 + t ^ 4 := by positivity
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, energy, mass, parity, coin, sign_true,
    sign_false]
  norm_num [h₀, h₂, h₄, show ∀ x : ℝ, 1 + -x = 1 - x from fun x => (sub_eq_add_neg _ _).symm]
  field_simp
  ring

theorem tanh_double (x : ℝ) : tanh (2 * x) = 2 * tanh x / (1 + tanh x ^ 2) := by
  have hp := cosh_pos x
  rw [tanh_eq_sinh_div_cosh, cosh_two_mul, sinh_two_mul, tanh_eq_sinh_div_cosh]
  field_simp

def tail (b : ℝ) : ℝ := if 2 ≤ |b| then 1 else 0
def response (β b : ℝ) : ℝ := tanh (β * |b|)

/-- Theorem 2, equations (2) and (3), in *Failure of Nishimori domination
for cut energies in the fair ±J Ising model* (doi:10.5281/zenodo.25026035).
Both strict differences hold at every positive real inverse temperature. -/
theorem checkerboard_cut (β : ℝ) (hβ : 0 < β) :
    let t := tanh β
    Q β tail - P β tail = 3 * t ^ 4 * (1 - t ^ 2) ^ 2 / (8 * (1 + t ^ 4)) ∧
    0 < Q β tail - P β tail ∧
    Q β (response β) - P β (response β) =
      t ^ 5 * (1 - t ^ 2) ^ 2 / (2 * (1 + t ^ 4) * (1 + t ^ 2)) ∧
    0 < Q β (response β) - P β (response β) := by
  dsimp only
  obtain ⟨hp, ht⟩ := tanh_bounds hβ
  have hs : 0 < 1 - tanh β ^ 2 := sub_pos.mpr (pow_lt_one₀ hp.le ht (by decide))
  have htail : Q β tail - P β tail =
      3 * tanh β ^ 4 * (1 - tanh β ^ 2) ^ 2 / (8 * (1 + tanh β ^ 4)) := by
    rw [test_difference hβ tail (by norm_num [tail]) (by simp [tail]) (by simp [tail])]
    norm_num [tail]
    field_simp
    ring
  have hr : Q β (response β) - P β (response β) =
      tanh β ^ 5 * (1 - tanh β ^ 2) ^ 2 / (2 * (1 + tanh β ^ 4) * (1 + tanh β ^ 2)) := by
    rw [test_difference hβ (response β) (by simp [response]) (by simp [response])
      (by simp [response])]
    norm_num [response]
    rw [show β * 4 = 2 * (2 * β) by ring, show β * 2 = 2 * β by ring,
      tanh_double (2 * β), tanh_double β]
    field_simp
    ring
  exact ⟨htail, htail.symm ▸ (by positivity), hr, hr.symm ▸ (by positivity)⟩

end StatMech.FourCycle
