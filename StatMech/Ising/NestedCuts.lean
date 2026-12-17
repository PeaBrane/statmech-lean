module

public import StatMech.Ising.FourCycle
public import StatMech.Finite.Bonds
import Mathlib.Tactic.FinCases

/-! Nested minimal cuts on the four-cycle. The upper orthants and their increasing union
give opposite comparisons for the same independent and quenched laws. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.FourCycle

/-- Edge `i` joins vertex `i` to vertex `i + 1` modulo four. -/
def cycle : Network (Fin 4) (Fin 4) := ⟨id, fun i ↦ i + 1⟩

def shore₁ : Finset (Fin 4) := {0}

def shore₂ : Finset (Fin 4) := univ.erase 2

def cut (A : Finset (Fin 4)) : Finset (Fin 4) :=
  univ.filter (fun i ↦ decide (cycle.src i ∈ A) ≠ decide (cycle.dst i ∈ A))

/-- Deleting these edges separates 0 and 2. Deleting any proper subset leaves the entire
graph connected. -/
def MinimalSeparator (D : Finset (Fin 4)) : Prop :=
  ¬cycle.Linked Dᶜ 0 2 ∧ ∀ B ⊂ D, ∀ i j, cycle.Linked Bᶜ i j

private theorem minimal_of_pair (A : Finset (Fin 4)) (h₀ : 0 ∈ A) (h₂ : 2 ∉ A)
    (hc : (cut A).card = 2) : MinimalSeparator (cut A) := by
  constructor
  · intro h
    have hA : cycle.Compatible (cut A)ᶜ (fun i ↦ decide (i ∈ A)) := by
      intro e he
      exact not_ne_iff.mp fun hne ↦ mem_compl.mp he (mem_filter.mpr ⟨mem_univ _, hne⟩)
    have he := cycle.eq_of_compatible _ hA h
    simp [h₀, h₂] at he
  intro B hB i j
  have hcard : B.card ≤ 1 := by
    have := card_lt_card hB
    omega
  obtain ⟨e, he⟩ := card_le_one_iff_subset_singleton.mp hcard
  -- At most one of the four consecutive equalities can be absent.
  let f := cycle.block Bᶜ
  have step (k : Fin 4) (hk : k ≠ e) : f k = f (k + 1) :=
    cycle.edge_linked _ (mem_compl.mpr fun h ↦ hk (mem_singleton.mp (he h)))
  have h0 : 0 ≠ e → f 0 = f 1 := step 0
  have h1 : 1 ≠ e → f 1 = f 2 := step 1
  have h2 : 2 ≠ e → f 2 = f 3 := step 2
  have h3 : 3 ≠ e → f 3 = f 0 := step 3
  have h (k : Fin 4) : f k = f 0 := by
    fin_cases k <;> grind
  exact (h i).trans (h j).symm

/-- Sign carried by an edge in the order 01, 12, 23, 30 of `bonds`. -/
def edgeSign (y : Quad) (i : Fin 4) : ℝ :=
  match i with
  | 0 => sign y.1
  | 1 => sign y.2.1
  | 2 => sign y.2.2.1
  | 3 => sign y.2.2.2

/-- The edge indexing used for the cuts agrees with the Gibbs experiment. -/
theorem edgeSign_bonds (J s : Quad) (i : Fin 4) :
    edgeSign (bonds J s) i =
      edgeSign J i * (edgeSign s (cycle.src i) * edgeSign s (cycle.dst i)) := by
  fin_cases i <;> simp [cycle, edgeSign, bonds, sign_xor]

def magnitude (A : Finset (Fin 4)) (y : Quad) : ℝ :=
  |∑ i ∈ cut A, edgeSign y i|

theorem magnitude_first (y : Quad) :
    magnitude shore₁ y = |sign y.1 + sign y.2.2.2| := by
  rw [magnitude, show cut shore₁ = {0, 3} by decide, sum_pair (by decide)]
  rfl

theorem magnitude_second (y : Quad) :
    magnitude shore₂ y = |sign y.2.1 + sign y.2.2.1| := by
  rw [magnitude, show cut shore₂ = {1, 2} by decide, sum_pair (by decide)]
  rfl

/-- Expectation under the independent sign law, for an arbitrary bond observable. -/
def Psign (β : ℝ) (f : Quad → ℝ) : ℝ := ∑ y, mass (tanh β) y * f y

/-- Expectation after uniform disorder and conditional Gibbs sampling. -/
def Qsign (β : ℝ) (f : Quad → ℝ) : ℝ := Weight.quenched β energy bonds f

theorem cycle_law_signs (β : ℝ) (f : Quad → ℝ) :
    Qsign β f = ∑ y : Quad, mass (tanh β) y / (1 + tanh β ^ 4 * parity y) * f y := by
  have hi (J s : Quad) :
      (Weight.gibbs β (fun r ↦ energy (bonds (bonds J s) r))).total =
      (Weight.gibbs β (fun r ↦ energy (bonds J r))).total := by
    rw [partition, partition, parity_bonds]
  rw [Qsign, Weight.gauge_sum β energy bonds bonds_involutive hi,
    inv_mul_cancel₀ (by positivity : (Fintype.card Quad : ℝ) ≠ 0), one_mul]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [partition, exp_energy, mul_div_mul_left _ _ (by positivity : (2 * cosh β) ^ 4 ≠ 0)]

def jointTest (g : ℝ → ℝ → ℝ) (y : Quad) : ℝ :=
  g (magnitude shore₁ y) (magnitude shore₂ y)

set_option maxHeartbeats 1800000 in
/-- The signed difference of the two joint laws against an arbitrary test function. -/
theorem joint_difference {β : ℝ} (hβ : 0 < β) (g : ℝ → ℝ → ℝ) :
    let t := tanh β
    Qsign β (jointTest g) - Psign β (jointTest g) =
      t ^ 4 / (4 * (1 + t ^ 4)) *
        ((1 + t ^ 4) * (g 0 2 + g 2 0) - (1 - t ^ 2) ^ 2 * g 0 0 - (1 + t ^ 2) ^ 2 * g 2 2) := by
  dsimp only
  rw [cycle_law_signs, Psign]
  obtain ⟨hp, ht⟩ := tanh_bounds hβ
  generalize tanh β = t at *
  have hm : 0 < 1 - t ^ 4 := sub_pos.mpr (pow_lt_one₀ hp.le ht (by decide))
  have he : 0 < 1 + t ^ 4 := by positivity
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, jointTest, magnitude_first,
    magnitude_second, mass, parity, coin, sign_true, sign_false]
  norm_num [show ∀ x : ℝ, 1 + -x = 1 - x from fun x ↦ (sub_eq_add_neg _ _).symm]
  field_simp
  ring

def reachesTwo (x y : ℝ) : ℝ := if x = 2 ∨ y = 2 then 1 else 0

def upperOrthant (a b x y : ℝ) : ℝ := if a ≤ x ∧ b ≤ y then 1 else 0

private theorem orthant_nonpos (t a b : ℝ) :
    (1 + t ^ 4) * (upperOrthant a b 0 2 + upperOrthant a b 2 0) -
      (1 - t ^ 2) ^ 2 * upperOrthant a b 0 0 - (1 + t ^ 2) ^ 2 * upperOrthant a b 2 2 ≤ 0 := by
  by_cases ha : a ≤ 2
  · by_cases hb : b ≤ 2
    · by_cases h : a ≤ 0 <;> by_cases k : b ≤ 0 <;>
        simp [upperOrthant, ha, hb, h, k] <;> nlinarith [sq_nonneg (1 + t ^ 2)]
    have hb' : ¬ b ≤ 0 := fun h ↦ hb (h.trans (by norm_num))
    simp [upperOrthant, hb, hb']
  have ha' : ¬ a ≤ 0 := fun h ↦ ha (h.trans (by norm_num))
  simp [upperOrthant, ha, ha']

/-- Proposition 3 of *Failure of Nishimori domination for cut energies in the fair ±J
Ising model* (doi:10.5281/zenodo.25026035). Nested shores have disjoint minimal cuts.
The probability of the union increases strictly, although every upper orthant decreases
weakly, under the quenched law relative to the independent sign law. -/
theorem nested_cuts (β : ℝ) (hβ : 0 < β) :
    let t := tanh β
    shore₁ ⊂ shore₂ ∧ Disjoint (cut shore₁) (cut shore₂) ∧
    MinimalSeparator (cut shore₁) ∧ MinimalSeparator (cut shore₂) ∧
    Qsign β (jointTest reachesTwo) - Psign β (jointTest reachesTwo) =
      t ^ 4 * (1 - t ^ 2) ^ 2 / (4 * (1 + t ^ 4)) ∧
    0 < Qsign β (jointTest reachesTwo) - Psign β (jointTest reachesTwo) ∧
    ∀ a b : ℝ, Qsign β (jointTest (upperOrthant a b)) ≤ Psign β (jointTest (upperOrthant a b)) := by
  dsimp only
  obtain ⟨hp, ht⟩ := tanh_bounds hβ
  have hs : 0 < 1 - tanh β ^ 2 := sub_pos.mpr (pow_lt_one₀ hp.le ht (by decide))
  have hd : Qsign β (jointTest reachesTwo) - Psign β (jointTest reachesTwo) =
      tanh β ^ 4 * (1 - tanh β ^ 2) ^ 2 / (4 * (1 + tanh β ^ 4)) := by
    rw [joint_difference hβ]
    norm_num [reachesTwo]
    ring
  refine ⟨by decide, by decide, minimal_of_pair _ (by decide) (by decide) (by decide),
    minimal_of_pair _ (by decide) (by decide) (by decide), hd, ?_, ?_⟩
  · rw [hd]
    positivity
  intro a b
  apply sub_nonpos.mp
  rw [joint_difference hβ]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (orthant_nonpos _ a b)

end StatMech.FourCycle
