module

public import StatMech.Analysis.Polarization
public import StatMech.Analysis.MinimalTensor
import Mathlib.Analysis.Analytic.Constructions

/-! Extraction of holomorphic coefficients from identities on the real slice. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace StatMech

variable {n : ℕ} {ι : Type*} [Fintype ι] {y : Fin n → ℂ}
  {L : (Fin n → ℂ) → ι → ℂ} {B : ι → (Fin n → ℂ) → ℂ}

theorem polarize_sum (hl : ∀ i, AnalyticAt ℂ (fun z ↦ L z i) y)
    (hb : ∀ i, AnalyticAt ℂ (B i) (star y))
    (hz : ∀ᶠ z in 𝓝 y, ∑ i, L z i * B i (star z) = 0) :
    ∀ᶠ p in 𝓝 (y, star y), ∑ i, L p.1 i * B i p.2 = 0 := by
  refine polarize (H := fun p ↦ ∑ i, L p.1 i * B i p.2) ?_ hz
  exact univ.analyticAt_fun_sum fun i _ ↦
    ((hl i).comp (x := (y, star y)) (f := Prod.fst) analyticAt_fst).mul
      ((hb i).comp (x := (y, star y)) (f := Prod.snd) analyticAt_snd)

/-- In a right-independent frame every left coefficient vanishes. -/
theorem extract_real (hl : ∀ i, AnalyticAt ℂ (fun z ↦ L z i) y)
    (hb : ∀ i, AnalyticAt ℂ (B i) (star y)) (hi : IndependentAt B (star y))
    (hz : ∀ᶠ z in 𝓝 y, ∑ i, L z i * B i (star z) = 0) :
    ∀ᶠ z in 𝓝 y, ∀ i, L z i = 0 :=
  extract_left (L := L) hi (polarize_sum hl hb hz)

/-- With redundant factors, first compress to a basis of right germs.
Only the corresponding linear combinations of left coefficients must vanish. -/
theorem extract_minimal (hl : ∀ i, AnalyticAt ℂ (fun z ↦ L z i) y)
    (hb : ∀ i, AnalyticAt ℂ (B i) (star y))
    (hz : ∀ᶠ z in 𝓝 y, ∑ i, L z i * B i (star z) = 0) :
    ∃ (s : Finset ι) (A : ι → s → ℂ), IndependentAt (fun j : s ↦ B j.val) (star y) ∧
      (∀ᶠ w in 𝓝 (star y), ∀ i, B i w = ∑ j : s, A i j * B j.val w) ∧
      ∀ᶠ z in 𝓝 y, ∀ j : s, ∑ i, L z i * A i j = 0 := by
  obtain ⟨s, A, hi, he⟩ := exists_independentAt_basis B (star y)
  refine ⟨s, A, hi, he, extract_left (L := fun z j ↦ ∑ i, L z i * A i j) hi ?_⟩
  filter_upwards [polarize_sum hl hb hz, continuous_snd.continuousAt.eventually he] with p hp hA
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, ← hA]
  exact hp

end StatMech
