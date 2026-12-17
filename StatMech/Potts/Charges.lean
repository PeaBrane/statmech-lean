module

public import StatMech.Potts.Coupling
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Fourier moments of cluster colors. Marks can repeat and charges need not be units. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech

variable {I J C : Type*} [Fintype I] [CommRing C] [Fintype C]

/-- Multiple insertions can be placed at the same site. -/
def spinWord (χ : AddChar C ℂ) (x : I → J) (a : I → C) (σ : J → C) : ℂ :=
  ∏ i, χ (σ (x i) * a i)

def fiberCharge [DecidableEq J] (x : I → J) (a : I → C) (b : J) : C :=
  ∑ i with x i = b, a i

omit [Fintype I] [Fintype C] in
lemma character_sum (χ : AddChar C ℂ) (s : Finset I) (f : I → C) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, χ.map_add_eq_mul, ih]

variable [DecidableEq J] [Fintype J]

omit [Fintype C] in
theorem word_by_fibers (χ : AddChar C ℂ) (x : I → J) (a : I → C) (σ : J → C) :
    spinWord χ x a σ = ∏ b, χ (σ b * fiberCharge x a b) := by
  unfold spinWord
  rw [← prod_fiberwise univ x (fun i => χ (σ (x i) * a i))]
  apply prod_congr rfl
  intro b _
  rw [fiberCharge, mul_sum, character_sum]
  exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- Character orthogonality is applied independently on every block. -/
theorem sum_spinWord {χ : AddChar C ℂ} (hχ : χ.IsPrimitive) (x : I → J) (a : I → C) :
    (∑ σ : J → C, spinWord χ x a σ) =
      if ∀ b, fiberCharge x a b = 0 then
        (Fintype.card C : ℂ) ^ Fintype.card J else 0 := by
  simp_rw [word_by_fibers]
  rw [← Fintype.prod_sum (fun b c => χ (c * fiberCharge x a b))]
  simp_rw [fun b => AddChar.sum_mulShift (fiberCharge x a b) hχ, Nat.cast_ite, Nat.cast_zero]
  rw [Fintype.prod_ite_zero (f := fun _ : J => (Fintype.card C : ℂ))]
  simp

namespace Network

variable {V E : Type*} [Fintype V] (G : Network V E)

/-- Every open cluster has total charge zero, including clusters without marks. -/
def Neutral (A : Finset E) (x : I → V) (a : I → C) : Prop :=
  ∀ b, fiberCharge (G.block A ∘ x) a b = 0

theorem conditional_word {χ : AddChar C ℂ} (hχ : χ.IsPrimitive) (A : Finset E)
    (x : I → V) (a : I → C) :
    G.colorMean A (spinWord χ x a) = if G.Neutral A x a then 1 else 0 := by
  unfold colorMean
  change _ • (∑ c : G.Cluster A → C, spinWord χ (G.block A ∘ x) a c) = _
  rw [sum_spinWord hχ, Complex.real_smul]
  by_cases h : G.Neutral A x a
  · rw [ite_eq_left h]
    unfold Neutral at h
    rw [ite_eq_left h]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
  rw [ite_eq_right h]
  unfold Neutral at h
  rw [ite_eq_right h, mul_zero]

variable [Fintype E]

theorem multipoint (v : E → ℝ) (hv : ∀ e, 0 ≤ v e)
    {χ : AddChar C ℂ} (hχ : χ.IsPrimitive) (x : I → V) (a : I → C) :
    (G.potts v hv C).expect (spinWord χ x a) =
      (G.fk v hv (Fintype.card C) (by positivity)).expect
        (fun A => if G.Neutral A x a then (1 : ℂ) else 0) := by
  rw [G.edwards_sokal v hv]
  simp_rw [G.conditional_word hχ]

theorem nonneutral_vanishes (v : E → ℝ) (hv : ∀ e, 0 ≤ v e)
    {χ : AddChar C ℂ} (hχ : χ.IsPrimitive) (x : I → V) (a : I → C)
    (h : ∑ i, a i ≠ 0) :
    (G.potts v hv C).expect (spinWord χ x a) = 0 := by
  have hn (A : Finset E) : ¬ G.Neutral A x a := by
    intro he
    apply h
    rw [← sum_fiberwise univ (G.block A ∘ x) a]
    exact sum_eq_zero fun b _ => he b
  rw [G.multipoint v hv hχ]
  simp_rw [fun A => ite_eq_right (hn A) (t := (1 : ℂ)) (e := 0)]
  exact Weight.expect_const _ _

end Network
end StatMech
