module

public import StatMech.FK.Tiles.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# The weights of tiles and of arcs over a mark

* `tileWeight_eq`: the weight of a tile is real, and it does not depend on the sign of the winding
  expansion. So it is invariant under rotations, reflections and the reversal of all arrows.
* `arcWeight_plain`, `arcWeight_s`, `arcWeight_t`, `arcWeight_p`: Table 1 of
  [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534), the weights of the small arcs
  over a mark in an even and in an odd copy.
* `arcWeight_p_without_string`: without a complete string at `p` the odd weight is `1` and not `0`.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
open scoped ComplexConjugate
namespace StatMech.Tiles

variable {M : ℕ}

/-! ### Tiles -/

/-- The weight of a tile in units of `switchWeight`, for the arrows on the four sides in turn. -/
def pairings (lam : ℝ) (a b c d : Bool) : ℝ :=
  if a = c ∧ b = d ∧ b = !a then 2 * cos (lam / 2)
  else if (b = !a ∧ d = !c) ∨ (d = !a ∧ c = !b) then 1 else 0

theorem pairings_cycle (lam : ℝ) (a b c d : Bool) :
    pairings lam b c d a = pairings lam a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [pairings]

theorem pairings_not (lam : ℝ) (a b c d : Bool) :
    pairings lam (!a) (!b) (!c) (!d) = pairings lam a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [pairings]

theorem pairings_mirror (lam : ℝ) (a b c d : Bool) :
    pairings lam a d c b = pairings lam a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [pairings]

theorem forall_four {p : Fin 4 → Prop} : (∀ d, p d) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ d ↦ by fin_cases d <;> assumption⟩

private theorem partner_true : partner true 0 = 3 ∧ partner true 1 = 2 ∧ partner true 2 = 1 ∧
    partner true 3 = 0 := by simp [partner]

private theorem partner_false : partner false 0 = 1 ∧ partner false 1 = 0 ∧ partner false 2 = 3 ∧
    partner false 3 = 2 := by simp [partner]

private theorem turn_true : turn true 0 = 1 ∧ turn true 1 = -1 ∧ turn true 2 = 1 ∧
    turn true 3 = -1 := by simp [turn, partner]

private theorem turn_false : turn false 0 = -1 ∧ turn false 1 = 1 ∧ turn false 2 = -1 ∧
    turn false 3 = 1 := by simp [turn, partner]

/-- **The weight of a tile.** It is the same in both winding expansions. -/
theorem tileWeight_eq {s : ℝ} (hs : s = 1 ∨ s = -1) (lam : ℝ) (x : Fin 4 → Bool) :
    tileWeight s lam x =
      (switchWeight lam * pairings lam (x 0) (x 1) (x 2) (x 3) : ℝ) := by
  have key : ∀ p q : ℝ, p = lam / 2 ∧ q = -(lam / 2) ∨ p = -(lam / 2) ∧ q = lam / 2 →
      Complex.exp (Complex.I * (p : ℝ)) + Complex.exp (Complex.I * (q : ℝ)) =
        2 * Complex.cos (lam / 2) := by
    rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rw [Complex.two_cos] <;> push_cast
    · ring_nf
    · rw [add_comm]; ring_nf
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℂ, ∀ u : ℝ,
      Complex.exp (Complex.I * (s * lam / 4 * u : ℝ)) = E u := ⟨_, fun _ ↦ rfl⟩
  have h0 : E 0 = 1 := by rw [← hE]; simp
  have h2 : E 2 + E (-2) = 2 * Complex.cos (lam / 2) := by
    rw [← hE, ← hE]
    refine key _ _ ?_
    rcases hs with rfl | rfl
    exacts [Or.inl ⟨by ring, by ring⟩, Or.inr ⟨by ring, by ring⟩]
  have h2' : E (-2) + E 2 = 2 * Complex.cos (lam / 2) := by rw [add_comm, h2]
  have c1 : (∀ d, x (partner true d) = !x d) ↔ x 3 = !x 0 ∧ x 2 = !x 1 := by
    rw [forall_four, partner_true.1, partner_true.2.1, partner_true.2.2.1, partner_true.2.2.2]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> simp
  have c0 : (∀ d, x (partner false d) = !x d) ↔ x 1 = !x 0 ∧ x 3 = !x 2 := by
    rw [forall_four, partner_false.1, partner_false.2.1, partner_false.2.2.1, partner_false.2.2.2]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> simp
  rw [tileWeight, Fintype.sum_bool]
  simp only [hE, c1, c0, Fin.sum_univ_four, turn_true.1, turn_true.2.1, turn_true.2.2.1,
    turn_true.2.2.2, turn_false.1, turn_false.2.1, turn_false.2.2.1, turn_false.2.2.2]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> norm_num [pairings, h0, h2, h2']

/-- Both winding expansions of a tile agree. -/
theorem tileWeight_neg {lam : ℝ} (_h₀ : 0 < lam) (_h₁ : lam < π / 2) (c : Fin 4 → Bool) :
    tileWeight (-1) lam c = tileWeight 1 lam c ∧ (tileWeight 1 lam c).im = 0 := by
  rw [tileWeight_eq (Or.inr rfl), tileWeight_eq (Or.inl rfl)]
  exact ⟨rfl, Complex.ofReal_im _⟩

/-- The weight of a tile, read from any side on. -/
theorem tileWeight_shift (lam : ℝ) (x : Fin 4 → Bool) (d : Fin 4) : tileWeight 1 lam x =
    (switchWeight lam * pairings lam (x d) (x (d + 1)) (x (d + 2)) (x (d + 3)) : ℝ) := by
  rw [tileWeight_eq (Or.inl rfl)]
  refine congrArg (fun p : ℝ ↦ ((switchWeight lam * p : ℝ) : ℂ)) ?_
  fin_cases d
  · rfl
  · exact (pairings_cycle ..).symm
  · exact ((pairings_cycle ..).trans (pairings_cycle ..)).symm
  · exact pairings_cycle ..

/-- The image of a direction under the reflection in a line of the given axis. -/
def flipDir (axis : Bool) (d : Fin 4) : Fin 4 := if axis then ![0, 3, 2, 1] d else ![2, 1, 0, 3] d

/-- The weight of a tile in the mirror image with all arrows reversed. -/
theorem tileWeight_flip (lam : ℝ) (axis : Bool) (x : Fin 4 → Bool) :
    tileWeight 1 lam (fun d ↦ !x (flipDir axis d)) = conj (tileWeight 1 lam x) := by
  rw [tileWeight_eq (Or.inl rfl), tileWeight_eq (Or.inl rfl), Complex.conj_ofReal, pairings_not]
  refine congrArg (fun p : ℝ ↦ ((switchWeight lam * p : ℝ) : ℂ)) ?_
  cases axis
  · exact (pairings_mirror ..).trans ((pairings_cycle ..).trans (pairings_cycle ..))
  · exact pairings_mirror ..

/-! ### Table 1 -/

private theorem arcWeight_of {lam δ x : ℝ} (h : (δ - 1 / 2) * lam = x) :
    Diagram.arcWeight lam δ = |cos x| / sin lam := by rw [Diagram.arcWeight, h]

namespace Diagram
variable {lam : ℝ}

private theorem sin_pos' (h₀ : 0 < lam) (h₁ : lam < π / 2) : 0 < sin lam :=
  sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])

/-- The arcs which cut off no mark. The first side is high, or low. -/
theorem arcWeight_plain (h₀ : 0 < lam) (h₁ : lam < π / 2) :
    arcWeight lam (π / (2 * lam) - 3 / 2) = 2 * cos lam ∧
      arcWeight lam (-(π / (2 * lam) - 3 / 2)) = 1 := by
  have hs := sin_pos' h₀ h₁
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₁⟩
  constructor
  · rw [arcWeight_of (x := π / 2 - 2 * lam) (by field_simp; ring), cos_pi_div_two_sub, sin_two_mul,
      abs_of_pos (by positivity)]
    field_simp
  · rw [arcWeight_of (x := -(π / 2 - lam)) (by field_simp; ring), cos_neg, cos_pi_div_two_sub,
      abs_of_pos hs, div_self hs.ne']

/-- The marks `b` and `d₀`, with the drop `s`, in an even and in an odd copy. -/
theorem arcWeight_s (h₀ : 0 < lam) (h₁ : lam < π / 2) :
    arcWeight lam (π / (2 * lam) - 1 / 2) = 1 ∧ arcWeight lam (-(π / (2 * lam) - 1 / 2)) = 0 := by
  have hs := sin_pos' h₀ h₁
  constructor
  · rw [arcWeight_of (x := π / 2 - lam) (by field_simp; ring), cos_pi_div_two_sub, abs_of_pos hs,
      div_self hs.ne']
  · rw [arcWeight_of (x := -(π / 2)) (by field_simp; ring), cos_neg, cos_pi_div_two, abs_zero,
      zero_div]

/-- The mark `c`, with the drop `t = 1 - s`, in an even and in an odd copy. -/
theorem arcWeight_t (h₀ : 0 < lam) (h₁ : lam < π / 2) :
    arcWeight lam (3 / 2 - π / (2 * lam)) = 1 ∧
      arcWeight lam (-(3 / 2 - π / (2 * lam))) = 2 * cos lam := by
  have h := arcWeight_plain h₀ h₁
  rw [neg_sub] at h ⊢
  exact h.symm

/-- The mark `p`, with the drop `-s` and a complete string of angle `lam + π`: the weights are those
of `b`. -/
theorem arcWeight_p (h₀ : 0 < lam) (h₁ : lam < π / 2) :
    arcWeight lam (-(π / (2 * lam) - 1 / 2) - (lam + π) / lam) = 1 ∧
      arcWeight lam (π / (2 * lam) - 1 / 2 + (lam + π) / lam) = 0 := by
  have hs := sin_pos' h₀ h₁
  constructor
  · rw [arcWeight_of (x := -(lam + π / 2 + π)) (by field_simp; ring), cos_neg, cos_add_pi,
      cos_add_pi_div_two, neg_neg, abs_of_pos hs, div_self hs.ne']
  · rw [arcWeight_of (x := π / 2 + π) (by field_simp; ring), cos_add_pi, cos_pi_div_two, neg_zero,
      abs_zero, zero_div]

/-- The mark `p` **without** the string, that is, for arcs beyond a marked step near `p`: the weight
is `1` in an odd copy. -/
theorem arcWeight_p_without_string (h₀ : 0 < lam) (h₁ : lam < π / 2) :
    arcWeight lam (-(π / (2 * lam) - 1 / 2)) = 0 ∧ arcWeight lam (π / (2 * lam) - 1 / 2) = 1 :=
  (arcWeight_s h₀ h₁).symm

/-! ### Sides -/

/-- The condition of `Fits` at one side. -/
def FitsAt (D : Diagram M) (f : Flag M) (b b' : Bool) : Prop := D.wall f = false →
  match D.source f with
  | none => b' = !b
  | some s => b = s.1

theorem fits_iff {D : Diagram M} {c : Flag M → Bool} :
    D.Fits c ↔ ∀ f, D.FitsAt f (c f) (c (opp f)) := by
  refine forall_congr' fun f ↦ ?_
  unfold FitsAt
  cases D.source f <;> rfl

theorem sideWeight_congr {D D' : Diagram M} {f : Flag M} (hw : D.wall f = D'.wall f)
    (hb : D.base f = D'.base f) (hh : D.high f = D'.high f) (hs : D.string f = D'.string f)
    (ho : D.source f = D'.source f) (b : Bool) : D.sideWeight lam f b = D'.sideWeight lam f b := by
  simp only [sideWeight, phase, hw, hb, hh, hs, ho]

theorem fitsAt_congr {D D' : Diagram M} {f : Flag M} (hw : D.wall f = D'.wall f)
    (ho : D.source f = D'.source f) (b b' : Bool) : D.FitsAt f b b' ↔ D'.FitsAt f b b' := by
  simp only [FitsAt, hw, ho]

end Diagram

theorem opp_opp (f : Flag M) : opp (opp f) = f := by
  obtain ⟨⟨x, y⟩, d⟩ := f
  fin_cases d <;> simp [opp, move, dir]

end StatMech.Tiles
