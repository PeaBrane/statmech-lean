module

public import StatMech.CFT.SpinPolynomial
public import StatMech.CFT.Multiplicity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Restricting the two chiral spectra by reachability from the vacuum

The ten possible labels of the unitary classification at c = 4/5 are
external input. The six reachable candidates and the upper list of joint
weights follow from the shift rule, spin generation and integral rotation.
-/
@[expose] public section
noncomputable section
open scoped Matrix
namespace StatMech.ThreeState.Kac

/-- The first six entries agree with the path order in FourSpin. -/
def label : Fin 10 → ℤ := ![1,19,7,13,3,9,2,4,8,14]
def emb (i : Fin 6) : Fin 10 := i.castLE (by decide)
def weight (i : Fin 10) := kacWeight (label i)

theorem weight_emb (i : Fin 6) : weight (emb i) = (scaledWeight i : ℂ) / 15 := by
  have he : ∀ j, label (emb j) ^ 2 - 1 = 8 * scaledWeight j := by decide
  have hc : (label (emb i) : ℂ) ^ 2 - 1 = 8 * (scaledWeight i : ℂ) := by
    exact_mod_cast he i
  rw [weight, kacWeight, hc]
  ring

/-- Integer presentation of the six roots of the null polynomial. -/
def Step (x y : ℤ) : Prop :=
  ([-16, -6, -4, 4, 6, 16] : List ℤ).any fun j ↦ decide (y = x+j ∨ y = -(x+j))

instance (x y : ℤ) : Decidable (Step x y) := by unfold Step; infer_instance

theorem step_iff (i j : Fin 10) : Step (label i) (label j) ↔ SpinShift (label i) (weight j) := by
  rw [Step, weight, spinShift_int_iff, List.any_eq_true]
  simp only [decide_eq_true_eq]

theorem preserves_six {i j : Fin 10} (h : SpinShift (label i) (weight j)) (hi : i.val < 6) :
    j.val < 6 := by
  have ht : ∀ x, (label x % 2 = 1 ↔ x.val < 6) := by decide
  exact (ht j).mp (h.parity.trans ((ht i).mpr hi))

theorem joint {i j : Fin 6} (h : ∃ n : ℤ, weight (emb i) - weight (emb j) = n) :
    NeutralLabel i j ∨ ChargedLabel i j := by
  obtain ⟨n, hn⟩ := h
  rw [weight_emb, weight_emb] at hn
  have he : (scaledWeight i : ℂ) - scaledWeight j = 15 * (n:ℂ) := by
    linear_combination 15 * hn
  have hd : 15 ∣ scaledWeight i - scaledWeight j := ⟨n, by exact_mod_cast he⟩
  have ht : ∀ x y, 15 ∣ scaledWeight x - scaledWeight y →
      NeutralLabel x y ∨ ChargedLabel x y := by decide
  exact ht i j hd

abbrev Labels := Fin 10 × Fin 10

/-- Only the primary-module projections of the physical model are used.
The labels can have arbitrary multiplicities, including zero. -/
structure Radial (I H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  vac : H
  insert : I → H →ₗ[ℂ] H
  proj : Labels → H →L[ℂ] H
  split : ∀ v, ∑ j, proj j v = v
  start : ∀ i, proj i vac ≠ 0 → i = (0,0)
  integral : ∀ i, proj i ≠ 0 → ∃ n : ℤ, weight i.1 - weight i.2 = n

namespace Radial
variable {I H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (A : Radial I H)

def word (l : List I) : H := l.foldr (fun a v ↦ A.insert a v) A.vac

def Generated : Prop :=
  (Submodule.span ℂ (Set.range A.word)).topologicalClosure = ⊤

def Allowed : Prop :=
  ∀ (s : I) (i j : Labels) (v : H), A.proj j (A.insert s (A.proj i v)) ≠ 0 →
    SpinShift (label i.1) (weight j.1) ∧ SpinShift (label i.2) (weight j.2)

theorem word_support (h : A.Allowed) (l : List I) (j : Labels)
    (hne : A.proj j (A.word l) ≠ 0) : j.1.val < 6 ∧ j.2.val < 6 := by
  induction l generalizing j with
  | nil =>
    rw [A.start j hne]
    decide
  | cons s l ih =>
    change A.proj j (A.insert s (A.word l)) ≠ 0 at hne
    rw [← A.split (A.word l), map_sum, map_sum] at hne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hp := ih i (fun e ↦ hi (by rw [e, map_zero, map_zero]))
    obtain ⟨hu,hv⟩ := h s i j _ hi
    exact ⟨preserves_six hu hp.1, preserves_six hv hp.2⟩

theorem sees_word (hd : A.Generated) {j : Labels} (hn : A.proj j ≠ 0) :
    ∃ l, A.proj j (A.word l) ≠ 0 := by
  classical
  by_contra! h
  have hs : Submodule.span ℂ (Set.range A.word) ≤ LinearMap.ker (A.proj j).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact h l
  have hc := Submodule.topologicalClosure_minimal _ hs (A.proj j).isClosed_ker
  rw [show (Submodule.span ℂ (Set.range A.word)).topologicalClosure = ⊤ from hd] at hc
  apply hn
  ext x
  exact hc (Submodule.mem_top (R := ℂ) (x := x))

/-- The upper list of joint weights on the entire generated closure. -/
theorem upper_list (hd : A.Generated) (h : A.Allowed) (j : Labels) (hn : A.proj j ≠ 0) :
    ∃ i k : Fin 6, j = (emb i, emb k) ∧ (NeutralLabel i k ∨ ChargedLabel i k) := by
  obtain ⟨l, hl⟩ := A.sees_word hd hn
  obtain ⟨hi,hk⟩ := A.word_support h l j hl
  exact ⟨⟨_, hi⟩, ⟨_, hk⟩, rfl, joint (A.integral j hn)⟩

end Radial
end StatMech.ThreeState.Kac
