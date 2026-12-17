module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Local finite tensor decompositions with independent right germs. No regularity
of the factors is needed once identities hold in independent variables. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace StatMech

/-- The only constant linear combination vanishing in a neighborhood is the trivial one. -/
def IndependentAt {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    (B : ι → X → ℂ) (x : X) : Prop :=
  ∀ c : ι → ℂ, (∀ᶠ w in 𝓝 x, ∑ i, c i * B i w = 0) → ∀ i, c i = 0

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*} [Fintype ι]

/-- After polarization, independence of the right germs detects every left coefficient. -/
theorem extract_left {B : ι → Y → ℂ} {x : X} {y : Y} {L : X → ι → ℂ}
    (hi : IndependentAt B y) (hz : ∀ᶠ p in 𝓝 (x, y), ∑ i, L p.1 i * B i p.2 = 0) :
    ∀ᶠ z in 𝓝 x, ∀ i, L z i = 0 := by
  rw [nhds_prod_eq] at hz
  exact hz.curry.mono fun z h ↦ hi (L z) h

omit [Fintype ι] in
private theorem reduce_span (B : ι → Y → ℂ) (y : Y) (s : Finset ι) (A : ι → ι → ℂ)
    (h : ∀ᶠ w in 𝓝 y, ∀ i, B i w = ∑ j ∈ s, A i j * B j w) :
    ∃ (t : Finset ι) (C : ι → t → ℂ), IndependentAt (fun j : t ↦ B j.val) y ∧
      ∀ᶠ w in 𝓝 y, ∀ i, B i w = ∑ j : t, C i j * B j.val w := by
  classical
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases hi : IndependentAt (fun j : s ↦ B j.val) y
    · refine ⟨s, fun i j ↦ A i j.val, hi, h.mono fun w hw i ↦ ?_⟩
      exact (hw i).trans (sum_coe_sort s (fun j ↦ A i j * B j w)).symm
    unfold IndependentAt at hi
    obtain ⟨c, hc⟩ := not_forall.mp hi
    obtain ⟨hz, hn⟩ := not_imp.mp hc
    obtain ⟨p, hp⟩ := not_forall.mp hn
    let d (j : ι) := if hj : j ∈ s then c ⟨j, hj⟩ else 0
    have hd : d p.val ≠ 0 := by simpa [d] using hp
    have hzero : ∀ᶠ w in 𝓝 y, ∑ j ∈ s, d j * B j w = 0 := by
      refine hz.mono fun w hw ↦ ?_
      rw [← sum_coe_sort]
      simpa [d] using hw
    -- Subtract a multiple of the same relation from every row to clear column p.
    refine ih (s.erase p.val) (erase_ssubset p.property)
      (fun i j ↦ A i j - A i p.val / d p.val * d j) ?_
    refine (h.and hzero).mono fun w hw i ↦ ?_
    rw [sum_erase _ (by rw [div_mul_cancel₀ _ hd, sub_self, zero_mul])]
    simpa only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, hw.2, mul_zero, sub_zero]
      using hw.1 i

/-- Select a basis from the original right factors. A single matrix represents every
original factor on a common neighborhood. If all the germs vanish the basis may be empty. -/
theorem exists_independentAt_basis (B : ι → Y → ℂ) (y : Y) :
    ∃ (s : Finset ι) (A : ι → s → ℂ), IndependentAt (fun j : s ↦ B j.val) y ∧
      ∀ᶠ w in 𝓝 y, ∀ i, B i w = ∑ j : s, A i j * B j.val w := by
  classical
  refine reduce_span B y univ (fun i j ↦ if i = j then 1 else 0) ?_
  exact Eventually.of_forall fun w i ↦ by simp

/-- Reduce the right family of a local tensor, keeping the transformed left factors
as explicit linear combinations with constant coefficients. -/
theorem minimal_tensor (L : X → ι → ℂ) (B : ι → Y → ℂ) (x : X) (y : Y) :
    ∃ (s : Finset ι) (A : ι → s → ℂ), IndependentAt (fun j : s ↦ B j.val) y ∧
      ∀ᶠ p in 𝓝 (x, y), ∑ i, L p.1 i * B i p.2 =
        ∑ j : s, (∑ i, L p.1 i * A i j) * B j.val p.2 := by
  obtain ⟨s, A, hi, h⟩ := exists_independentAt_basis B y
  refine ⟨s, A, hi, ?_⟩
  rw [nhds_prod_eq]
  refine (tendsto_snd.eventually h).mono fun p hp ↦ ?_
  simp only [sum_mul, mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ by rw [← mul_sum, hp i]

end StatMech
