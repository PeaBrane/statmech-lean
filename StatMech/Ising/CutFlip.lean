module

public import StatMech.Finite.Cut
public import StatMech.Ising.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Pair spin configurations by flipping an entire shore. This integrates the
orientation of each cut exactly, even when several shores overlap. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tilt

variable {V E I : Type*}

/-- Signed energy in the satisfied-bond convention. -/
def cutEnergy (a : E → ℝ) (C : Finset E) (y : E → Bool) :=
  ∑ e ∈ C, a e * sign (y e)

/-- These tests agree after summing the two orientations with Gibbs weights. -/
def Paired (β : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x, exp (β * x) * f x + exp (β * -x) * f (-x) =
    exp (β * x) * g x + exp (β * -x) * g (-x)

private theorem sum_pair {Ω : Type*} [Fintype Ω] (T : Ω → Ω) (ht : Function.Involutive T)
    (f g : Ω → ℝ) (h : ∀ x, f x + f (T x) = g x + g (T x)) :
    ∑ x, f x = ∑ x, g x := by
  have he := sum_congr (s₁ := univ) rfl (fun x _ ↦ h x)
  rw [sum_add_distrib, sum_add_distrib,
    show ∑ x, f (T x) = ∑ x, f x from Equiv.sum_comp ht.toPerm f,
    show ∑ x, g (T x) = ∑ x, g x from Equiv.sum_comp ht.toPerm g] at he
  linarith

variable [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

private def flip (A : Finset V) (σ : V → Bool) : V → Bool :=
  fun v ↦ σ v ^^ decide (v ∈ A)

private theorem satisfaction_flip (A : Finset V) (J : E → Bool) (σ : V → Bool) (e : E) :
    satisfaction G J (flip A σ) e =
      if e ∈ G.cut A then !(satisfaction G J σ e) else satisfaction G J σ e := by
  simp only [G.mem_cut, satisfaction, flip]
  cases decide (G.src e ∈ A) <;> cases decide (G.dst e ∈ A) <;> simp

variable [Fintype V] {β : ℝ} (a : E → ℝ) (n : ℝ)

/-- A paired replacement preserves every real partition tilt, with any outside factor. -/
theorem cut_transfer (A : Finset V) {f g : ℝ → ℝ} (hp : Paired β f g)
    (w : (E → Bool) → ℝ) (hw : ∀ y z, (∀ e, e ∉ G.cut A → y e = z e) → w y = w z) :
    tilted G β a n (fun y ↦ f (cutEnergy a (G.cut A) y) * w y) =
    tilted G β a n (fun y ↦ g (cutEnergy a (G.cut A) y) * w y) := by
  have hi : Function.Involutive (flip A) := by
    intro σ
    funext v
    simp [flip]
  unfold tilted
  congr 1
  apply sum_congr rfl
  intro J _
  congr 1
  simp only [Weight.expect, smul_eq_mul]
  congr 1
  apply sum_pair _ hi
  intro σ
  let y := satisfaction G J σ
  let z := satisfaction G J (flip A σ)
  let C := G.cut A
  have ho (e : E) (he : e ∉ C) : z e = y e :=
    (satisfaction_flip G A J σ e).trans (ite_eq_right he)
  have hb : cutEnergy a C z = -cutEnergy a C y := by
    rw [cutEnergy, cutEnergy, ← sum_neg_distrib]
    refine sum_congr rfl fun e he ↦ ?_
    have hz : z e = !(y e) := (satisfaction_flip G A J σ e).trans (ite_eq_left he)
    rw [hz]
    cases y e <;> simp [sign]
  have hr : cutEnergy a (univ \ C) z = cutEnergy a (univ \ C) y := by
    exact sum_congr rfl fun e he ↦ by rw [ho e (mem_sdiff.mp he).2]
  have hmass (s : V → Bool) :
      (spins G β a J).mass s = exp (β * cutEnergy a (univ \ C) (satisfaction G J s)) *
        exp (β * cutEnergy a C (satisfaction G J s)) := by
    rw [← exp_add, ← mul_add, cutEnergy, cutEnergy, sum_sdiff (subset_univ C)]
    rfl
  rw [hmass σ, hmass (flip A σ)]
  change _ * (_ * w y) + _ * (f (cutEnergy a C z) * w z) =
    _ * (_ * w y) + _ * (g (cutEnergy a C z) * w z)
  simp only [show G.cut A = C from rfl, show satisfaction G J (flip A σ) = z from rfl,
    show satisfaction G J σ = y from rfl, hw z y ho, hr, hb]
  linear_combination exp (β * cutEnergy a (univ \ C) y) * w y * hp (cutEnergy a C y)

omit [Fintype V] [DecidableEq E] in
private theorem energy_unchanged {A B : Finset V} (hd : Disjoint (G.cut A) (G.cut B))
    {y z : E → Bool} (he : ∀ e, e ∉ G.cut A → y e = z e) :
    cutEnergy a (G.cut B) y = cutEnergy a (G.cut B) z :=
  sum_congr rfl fun e h ↦ by rw [he e (fun h' ↦ disjoint_left.mp hd h' h)]

variable (A : I → Finset V) {s : Finset I} {f g : I → ℝ → ℝ}

private theorem transfer_aux
    (hd : (s : Set I).PairwiseDisjoint (fun i ↦ G.cut (A i)))
    (hp : ∀ i ∈ s, Paired β (f i) (g i)) (w : (E → Bool) → ℝ)
    (hw : ∀ i ∈ s, ∀ y z, (∀ e, e ∉ G.cut (A i) → y e = z e) → w y = w z) :
    tilted G β a n (fun y ↦ (∏ i ∈ s, f i (cutEnergy a (G.cut (A i)) y)) * w y) =
    tilted G β a n (fun y ↦ (∏ i ∈ s, g i (cutEnergy a (G.cut (A i)) y)) * w y) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert i s hi ih =>
    have hdis (j : I) (hj : j ∈ s) : Disjoint (G.cut (A i)) (G.cut (A j)) :=
      hd (mem_insert_self i s) (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    have hx := cut_transfer G a n (A i) (hp i (mem_insert_self _ _))
      (fun y ↦ (∏ j ∈ s, f j (cutEnergy a (G.cut (A j)) y)) * w y)
      (fun y z he ↦ congrArg₂ (· * ·)
        (prod_congr rfl fun j hj ↦ congrArg (f j) (energy_unchanged G a (hdis j hj) he))
        (hw i (mem_insert_self _ _) y z he))
    have hy := ih (fun _ hj _ hk ↦ hd (mem_insert_of_mem hj) (mem_insert_of_mem hk))
      (fun j hj ↦ hp j (mem_insert_of_mem hj))
      (fun y ↦ g i (cutEnergy a (G.cut (A i)) y) * w y)
      (fun j hj y z he ↦ congrArg₂ (· * ·)
        (congrArg (g i) (energy_unchanged G a (hdis j hj).symm he))
        (hw j (mem_insert_of_mem hj) y z he))
    simp only [prod_insert hi, mul_assoc]
    refine hx.trans ?_
    simpa only [mul_left_comm (g i _)] using hy

/-- Simultaneous transfer requires edge-disjoint cuts. The shores may intersect. -/
theorem cuts_transfer
    (hd : (s : Set I).PairwiseDisjoint (fun i ↦ G.cut (A i)))
    (hp : ∀ i ∈ s, Paired β (f i) (g i)) :
    tilted G β a n (fun y ↦ ∏ i ∈ s, f i (cutEnergy a (G.cut (A i)) y)) =
    tilted G β a n (fun y ↦ ∏ i ∈ s, g i (cutEnergy a (G.cut (A i)) y)) := by
  simpa only [mul_one] using
    transfer_aux G a n A hd hp (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl)

end StatMech.Tilt
