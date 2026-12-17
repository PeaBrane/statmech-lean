module

public import StatMech.CFT.Exchange
import Mathlib.Tactic.FinCases

/-!
# Four-spin braid orbit

The first exchange is diagonal. The other generator need not be computed
explicitly. The braid relation and the central twist prevent its image of
the spin path from living in a single squared-phase eigenspace.
-/
@[expose] public section
noncomputable section
open scoped Matrix
open Finset
namespace StatMech.ThreeState

abbrev Paths := Fin 6 → ℂ
abbrev Pairing := Matrix (Fin 6) (Fin 6) ℂ

def first (x : Paths) := exchange *ᵥ x
def seed : Paths := Pi.single 4 1

theorem first_apply (x : Paths) (i : Fin 6) : first x i = phase i * x i :=
  exchange_mulVec x i

theorem first_seed : first seed = phase 4 • seed := by
  ext i
  rw [first_apply]
  by_cases hi : i = 4 <;> simp [seed, hi]

theorem first_smul (c : ℂ) (x : Paths) : first (c • x) = c • first x := by
  ext i
  simp [first_apply, mul_left_comm]

/-- The second exchange in the same coordinates as the first. -/
structure Braid where
  T : Paths ≃ₗ[ℂ] Paths
  braid : ∀ x, first (T (first x)) = T (first (T x))
  central : ∀ x, first (T (first (T (first (T x))))) = twist • x

namespace Braid
variable (P : Braid)

def w := P.T seed

theorem w_ne : P.w ≠ 0 := by
  intro hz
  have hv : seed = 0 := P.T.injective (by rw [map_zero]; exact hz)
  simpa [seed] using congrFun hv 4

theorem rotated : P.T (first P.w) = phase 4 • first P.w := by
  unfold w
  rw [← P.braid, first_seed, map_smul, first_smul]

/-- If w had only one squared phase, the central twist would have to
equal the product of the four copies of that phase and two spin phases. -/
theorem twist_constraint (a : ℂ) (ha : first (first P.w) = a • P.w) :
    phase 4 ^ 2 * a ^ 2 = twist := by
  have h : first (P.T P.w) = (phase 4 * a) • seed := by
    apply P.T.injective
    rw [← P.braid, P.rotated, first_smul, ha, smul_smul, map_smul]
    rfl
  have htw : first (P.T (first (P.T (first P.w)))) = twist • seed := P.central seed
  rw [P.rotated, first_smul, ha, map_smul, map_smul, first_smul, first_smul, h] at htw
  have hv := congrFun htw 4
  simp [seed] at hv
  rw [← hv]
  ring

theorem spread (i : Fin 6) : first (first P.w) ≠ phase i ^ 2 • P.w :=
  fun h ↦ phase_twist_ne i (P.twist_constraint _ h)

end Braid

/-- Three charge pairings in units of the nonzero spin coefficient.
The exchange laws describe how permuting two marked spins acts on the
three choices of equal-charge pairs. -/
structure Orbit extends Braid where
  S : Pairing
  U : Pairing
  V : Pairing
  fixed : star exchange * S * exchange = S
  swap : star exchange * U * exchange = V
  back : star exchange * V * exchange = U
  ts : ∀ x, S *ᵥ T x = T (U *ᵥ x)
  tu : ∀ x, U *ᵥ T x = T (S *ᵥ x)
  tv : ∀ x, V *ᵥ T x = T (V *ᵥ x)
  charged : S *ᵥ seed = seed
  neutral : U *ᵥ seed = 0
  other : V *ᵥ seed = 0

/-- The involution interchanging opposite-phase partners fixes the two
unpaired coordinates. -/
def mate (i : Fin 6) : Fin 6 := ![1, 0, 3, 2, 4, 5] i

private theorem diag_eval {M : Pairing} (h : star exchange * M * exchange = M)
    (x : Paths) (i : Fin 6) : (M *ᵥ x) i = M i i * x i := by
  unfold Matrix.mulVec dotProduct
  apply sum_eq_single_of_mem i (mem_univ i)
  intro j _ he
  exact mul_eq_zero_of_left (by_contra fun hn ↦ he ((exchange_conj_iff M).mp h i j hn).symm) _

namespace Orbit
variable (O : Orbit)

def Q := O.U + O.V
def D := O.U - O.V

theorem qfixed : star exchange * O.Q * exchange = O.Q := by
  rw [Q, Matrix.mul_add, Matrix.add_mul, O.swap, O.back, add_comm]

theorem odd : star exchange * O.D * exchange = -O.D := by
  rw [D, Matrix.mul_sub, Matrix.sub_mul, O.swap, O.back, neg_sub]

theorem d_eval (x : Paths) (i : Fin 6) : (O.D *ᵥ x) i = O.D i (mate i) * x (mate i) := by
  unfold Matrix.mulVec dotProduct
  apply sum_eq_single_of_mem (mate i) (mem_univ _)
  intro j _ he
  apply mul_eq_zero_of_left
  by_contra hn
  have hm : ∀ i j, Opposite i j → j = mate i := by decide
  exact he (hm _ _ ((exchange_conj_neg_iff O.D).mp O.odd i j hn))

theorem action :
    O.S *ᵥ O.w = 0 ∧ O.U *ᵥ O.w = O.w ∧ O.V *ᵥ O.w = 0 := by
  simp only [Braid.w, O.ts, O.tu, O.tv, O.neutral, O.charged, O.other, map_zero, and_self]

theorem on_mate (i : Fin 6) : O.D i (mate i) * O.w (mate i) = O.w i := by
  rw [← O.d_eval, D, Matrix.sub_mulVec, O.action.2.1, O.action.2.2, sub_zero]

theorem unpaired (i : Fin 6) (hi : ¬ i < 4) : O.w i = 0 := by
  have h : O.D i (mate i) = 0 := by
    by_contra hn
    have hlt : ∀ i j, Opposite i j → i < 4 := by decide
    exact hi (hlt i _ ((exchange_conj_neg_iff _).mp O.odd i _ hn))
  simpa [h] using (O.on_mate i).symm

/-- The exchanged spin has nonzero coordinates in both neutral doublets,
on both sides of each doublet. -/
theorem support (i : Fin 6) (hi : i < 4) : O.w i ≠ 0 := by
  intro hz
  have hinv : ∀ j, mate (mate j) = j := by decide
  have hm : O.w (mate i) = 0 := by
    simpa [hinv, hz] using (O.on_mate (mate i)).symm
  have alt : ∀ i : Fin 6, i < 4 → ∃ j : Fin 6, ∀ k, k < 4 →
      k = i ∨ k = mate i ∨ k = j ∨ Opposite k j := by decide
  obtain ⟨j, hj⟩ := alt i hi
  apply O.toBraid.spread j
  ext k
  simp only [first_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← sq]
  by_cases hk : k < 4
  · rcases hj k hk with rfl | rfl | h
    · rw [hz, mul_zero, mul_zero]
    · rw [hm, mul_zero, mul_zero]
    · rw [(phase_sq_eq_iff _ _).mpr h]
  · rw [O.unpaired _ hk, mul_zero, mul_zero]

theorem partner_product (i : Fin 6) (hi : i < 4) :
    O.D i (mate i) * O.D (mate i) i = 1 := by
  apply mul_right_cancel₀ (O.support i hi)
  have hinv : ∀ j, mate (mate j) = j := by decide
  have hm := O.on_mate (mate i)
  rw [hinv] at hm
  rw [mul_assoc, hm, O.on_mate, one_mul]

theorem on_neutral (i : Fin 6) (hi : i < 4) : O.S i i = 0 ∧ O.Q i i = 1 := by
  have hs : O.S *ᵥ O.w = 0 := O.action.1
  have hq : O.Q *ᵥ O.w = O.w := by
    rw [Q, Matrix.add_mulVec, O.action.2.1, O.action.2.2, add_zero]
  constructor
  · apply mul_right_cancel₀ (O.support i hi)
    rw [← diag_eval O.fixed, hs, zero_mul]
    rfl
  · apply mul_right_cancel₀ (O.support i hi)
    rw [← diag_eval O.qfixed, hq, one_mul]

/-- A second charged vector, obtained by a pure double exchange. -/
def second := O.T.symm (first (first O.w))

private theorem commute_twice {M : Pairing} (h : star exchange * M * exchange = M)
    (x : Paths) : M *ᵥ first (first x) = first (first (M *ᵥ x)) := by
  ext i
  rw [diag_eval h, first_apply, first_apply, first_apply, first_apply, diag_eval h]
  ring

private theorem double_odd (x : Paths) :
    O.D *ᵥ first (first x) = first (first (O.D *ᵥ x)) := by
  ext i
  rw [O.d_eval, first_apply, first_apply, first_apply, first_apply, O.d_eval]
  have hp : phase (mate i) ^ 2 = phase i ^ 2 := by
    rw [phase_sq_eq_iff]
    exact (show ∀ j, mate j = j ∨ Opposite (mate j) j by decide) i
  simp only [← mul_assoc, ← sq] at *
  linear_combination O.D i (mate i) * x (mate i) * hp

theorem second_action : O.S *ᵥ O.second = O.second ∧ O.Q *ᵥ O.second = 0 := by
  have hq : O.Q *ᵥ O.w = O.w := by
    rw [Q, Matrix.add_mulVec, O.action.2.1, O.action.2.2, add_zero]
  have hd : O.D *ᵥ O.w = O.w := by
    rw [D, Matrix.sub_mulVec, O.action.2.1, O.action.2.2, sub_zero]
  have hh : O.T O.second = first (first O.w) := O.T.apply_symm_apply _
  have hq' := commute_twice O.qfixed O.w
  have hd' := O.double_odd O.w
  rw [hq, ← hh, Q, Matrix.add_mulVec, O.tu, O.tv, ← map_add] at hq'
  rw [hd, ← hh, D, Matrix.sub_mulVec, O.tu, O.tv, ← map_sub] at hd'
  have hv : O.V *ᵥ O.second = 0 := by
    have h := O.T.injective (hq'.trans hd'.symm)
    rw [sub_eq_add_neg, add_right_inj] at h
    ext i
    have hi : (O.V *ᵥ O.second) i = -(O.V *ᵥ O.second) i := congrFun h i
    change (O.V *ᵥ O.second) i = 0
    linear_combination hi / 2
  have hs := commute_twice O.fixed O.w
  rw [O.action.1, ← hh, O.ts, show first (first 0) = 0 by ext; simp [first_apply]] at hs
  rw [hv, add_zero] at hq'
  exact ⟨O.T.injective hq', by rw [Q, Matrix.add_mulVec, hv, add_zero]; exact O.T.map_eq_zero_iff.mp hs⟩

private theorem second_neutral_zero (i : Fin 6) (hi : i < 4) : O.second i = 0 := by
  have h := congrFun O.second_action.1 i
  rw [diag_eval O.fixed, (O.on_neutral i hi).1, zero_mul] at h
  exact h.symm

theorem second_nonzero : O.second 5 ≠ 0 := by
  intro hz
  have he : O.second = O.second 4 • seed := by
    ext i
    by_cases hi : i < 4
    · have hn : i ≠ 4 := ne_of_lt hi
      simp [seed, hn, O.second_neutral_zero i hi]
    · have hi' : i = 4 ∨ i = 5 := by omega
      rcases hi' with rfl | rfl <;> simp [seed, hz]
  have hw := congrArg O.T he
  rw [second, O.T.apply_symm_apply, map_smul] at hw
  change first (first O.w) = _ • O.w at hw
  have hh := congrFun hw 0
  simp only [first_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← sq] at hh
  have heq := mul_right_cancel₀ (O.support 0 (by decide)) hh
  apply O.toBraid.spread 0
  exact hw.trans (by rw [heq])

theorem on_charged (i : Fin 6) (hi : 4 ≤ i) : O.S i i = 1 ∧ O.Q i i = 0 := by
  have hex : ∃ x : Paths, x i ≠ 0 ∧ O.S *ᵥ x = x ∧ O.Q *ᵥ x = 0 := by
    have hi' : i = 4 ∨ i = 5 := by omega
    rcases hi' with rfl | rfl
    · exact ⟨seed, by simp [seed], O.charged, by
        rw [Q, Matrix.add_mulVec, O.neutral, O.other, zero_add]⟩
    · exact ⟨O.second, O.second_nonzero, O.second_action⟩
  obtain ⟨x, hx, hs, hq⟩ := hex
  constructor
  · apply mul_right_cancel₀ hx
    rw [← diag_eval O.fixed, hs, one_mul]
  · apply mul_right_cancel₀ hx
    rw [← diag_eval O.qfixed, hq, zero_mul]
    rfl

def chargedProjector : Pairing := Matrix.diagonal (fun i ↦ if 4 ≤ i then 1 else 0)
def neutralProjector : Pairing := Matrix.diagonal (fun i ↦ if i < 4 then 1 else 0)

/-- The equal-charge pairing has exactly the spin and parafermion channels.
The other two sum to the projection on the two neutral doublets. -/
theorem projectors : O.S = chargedProjector ∧ O.U + O.V = neutralProjector := by
  change _ ∧ O.Q = _
  constructor
  · ext i j
    by_cases h : i = j
    · subst j
      rw [chargedProjector, Matrix.diagonal_apply_eq]
      split
      · exact (O.on_charged _ ‹_›).1
      · exact (O.on_neutral _ (by omega)).1
    · rw [chargedProjector, Matrix.diagonal_apply_ne _ h]
      exact by_contra fun hn ↦ h ((exchange_conj_iff _).mp O.fixed i j hn)
  · ext i j
    by_cases h : i = j
    · subst j
      rw [neutralProjector, Matrix.diagonal_apply_eq]
      split
      · exact (O.on_neutral _ ‹_›).2
      · exact (O.on_charged _ (by omega)).2
    · rw [neutralProjector, Matrix.diagonal_apply_ne _ h]
      exact by_contra fun hn ↦ h ((exchange_conj_iff _).mp O.qfixed i j hn)

/-- Each neutral pairing has diagonal entries 1/2 and nonzero opposite
off-diagonals of product 1/4, hence rank one on each doublet. -/
theorem doublet (i : Fin 6) (hi : i < 4) :
    O.U i i = 1 / 2 ∧ O.V i i = 1 / 2 ∧
    O.U i (mate i) = -O.V i (mate i) ∧
    O.U i (mate i) * O.U (mate i) i = 1 / 4 := by
  have hm : ∀ j, j < 4 → mate j ≠ j := by decide
  have h0 : O.D i i = 0 := by
    by_contra hn
    exact (show ∀ j, ¬ Opposite j j by decide) i ((exchange_conj_neg_iff _).mp O.odd i i hn)
  have hv (k l : Fin 6) (hne : k ≠ l) : O.U k l = -O.V k l := by
    have h : O.Q k l = 0 := by
      by_contra hn
      exact hne ((exchange_conj_iff _).mp O.qfixed k l hn)
    exact eq_neg_of_add_eq_zero_left h
  have h1 := (O.on_neutral i hi).2
  simp only [D, Q, Matrix.sub_apply, Matrix.add_apply] at h0 h1
  refine ⟨by linear_combination h1 / 2 + h0 / 2, by linear_combination h1 / 2 - h0 / 2,
    hv _ _ (hm i hi).symm, ?_⟩
  have h := O.partner_product i hi
  simp only [D, Matrix.sub_apply, ← neg_eq_iff_eq_neg.mpr (hv i (mate i) (hm i hi).symm),
    ← neg_eq_iff_eq_neg.mpr (hv (mate i) i (hm i hi))] at h
  linear_combination h / 4

end Orbit
end StatMech.ThreeState
