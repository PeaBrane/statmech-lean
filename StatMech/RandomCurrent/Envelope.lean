module

public import StatMech.RandomCurrent.Averaged
public import StatMech.RandomCurrent.TorusFree
public import StatMech.RandomCurrent.TorusTranslation
public import StatMech.RandomCurrent.Infrared
import Mathlib.Tactic.FunProp

/-!
# Taking the free envelope in a quadratic infrared bound

Each pair in a finite test set may come from a different box. We compare those finitely
many boxes to one periodic system, then approximate each supremum independently.
-/
@[expose] public section
noncomputable section
open Finset Filter
namespace StatMech.RandomCurrent.Box
open Torus NearestNeighbor

theorem continuous_free {n : ℕ} (a b : Vertex n) :
    Continuous (fun β => free β a b) := by
  simp_rw [free_eq_expectation, expectation]
  have hw (σ : Vertex n → Bit) : Continuous (fun β => nearestWeight β 0 σ) := by
    unfold nearestWeight
    fun_prop
  refine Continuous.div ?_ ?_ ?_
  · exact continuous_finsetSum _ fun σ _ => continuous_const.mul (hw σ)
  · exact continuous_finsetSum _ fun σ _ => hw σ
  · intro β
    exact (sum_pos (fun σ _ => Real.exp_pos _) univ_nonempty).ne'

theorem placement_comparison {x y : Site} (p : Placement x y) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : Vertex (2 * (n + 1)), coord a - coord b = x - y →
      free β p.a p.b ≤ two β a b := by
  filter_upwards [eventually_ge_atTop p.size] with n hn
  intro a b hab
  refine (free_le_two hβ (show p.size < 2 * (n+1) by omega) p.a p.b).trans_eq ?_
  apply two_of_coord_sub_eq
  rw [hab]
  funext i
  exact p.displacement i

theorem sum_envelope_le (β : ℝ) (B : Finset Site) {M : ℝ}
    (h : ∀ p : ∀ x y : Site, Placement x y,
      ∑ x ∈ B, ∑ y ∈ B, free β (p x y).a (p x y).b ≤ M) :
    ∑ x ∈ B, ∑ y ∈ B, envelope β x y ≤ M := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((B.card : ℝ) ^ 2 + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have approx (x y : Site) :
      ∃ p : Placement x y, envelope β x y - δ < free β p.a p.b :=
    exists_lt_of_lt_ciSup (f := fun p : Placement x y => free β p.a p.b)
      (sub_lt_self _ hd)
  choose p hp using approx
  calc
    _ ≤ ∑ x ∈ B, ∑ y ∈ B, (free β (p x y).a (p x y).b + δ) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => (sub_lt_iff_lt_add.mp (hp x y)).le
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      refine add_le_add (h p) ?_
      rw [← mul_assoc, ← sq]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
        (mul_div_cancel₀ ε (by positivity))

theorem envelope_self (β : ℝ) (x : Site) : envelope β x x = 1 := by
  have h (p : Placement x x) : free β p.a p.b = 1 := by
    have he : p.a = p.b := by
      funext i
      have hi := p.displacement i
      apply Fin.ext
      omega
    rw [he, free, pair_self, corr, div_self (Z_zero_pos_signed _ _).ne']
  simp [envelope, h]

end StatMech.RandomCurrent.Box
