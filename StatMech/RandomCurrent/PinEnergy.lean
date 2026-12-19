module

public import StatMech.RandomCurrent.Box
import Mathlib.Tactic.Ring

/-! Restricting the plus-boundary Ising weight to a translated cube. After the energy of
the aligned configuration is subtracted, the remaining terms depend only on flipped
sites and on adjacent pairs of flipped sites. They survive translation exactly. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Box

variable {m n : ℕ}

theorem translation_injective (f : Vertex m → Vertex n) (v : Fin 3 → ℕ)
    (hf : ∀ x i, (f x i).val = v i + (x i).val) : Function.Injective f := by
  intro x y h
  funext i
  apply Fin.ext
  exact Nat.add_left_cancel ((hf x i).symm.trans (h ▸ hf y i))

private theorem shifted_sum (i : Fin 3) (F : Vertex n → ℝ) :
    (∑ x : Vertex n, if (x i).val + 1 < n then F (step i x) else 0) =
    ∑ x : Vertex n, if 0 < (x i).val then F x else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun x _ ↦ step i x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, by rw [step_of_lt (mem_filter.mp hx).2]; omega⟩
  · intro x hx y hy he
    funext j
    have h := congrFun he j
    by_cases hj : j = i
    · subst j
      have heq := congrArg Fin.val h
      rw [step_of_lt (mem_filter.mp hx).2, step_of_lt (mem_filter.mp hy).2] at heq
      exact Fin.ext (Nat.succ.inj heq)
    simpa only [step_of_ne x hj, step_of_ne y hj] using h
  · intro y hy
    have hy0 := (mem_filter.mp hy).2
    let x : Vertex n := fun j ↦ if j = i then ⟨(y i).val - 1, by omega⟩ else y j
    have hx : (x i).val = (y i).val - 1 := by simp [x]
    have hlt : (x i).val + 1 < n := by omega
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, hlt⟩, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      apply Fin.ext
      rw [step_of_lt hlt]
      omega
    rw [step_of_ne x hj]
    simp [x, hj]

private def ends (i : Fin 3) (x : Vertex n) : ℕ :=
  (if (x i).val = 0 then 1 else 0) + (if (x i).val + 1 = n then 1 else 0)

private def term (s : Vertex n → ℝ) (i : Fin 3) (x : Vertex n) : ℝ :=
  2 * (s x - 1) + if (x i).val + 1 < n then (s x - 1) * (s (step i x) - 1) else 0

private theorem directional (σ : Vertex n → Bit) (i : Fin 3) :
    (∑ x : Vertex n, (spin (σ x) * spin (σ (step i x)) + (ends i x : ℝ) * spin (σ x))) =
      (∑ x : Vertex n, (1 + (ends i x : ℝ))) + ∑ x, term (spin ∘ σ) i x := by
  have h := shifted_sum i (fun x ↦ spin (σ x) - 1)
  rw [← sum_add_distrib]
  have hz := sub_eq_zero.mpr h
  rw [← add_zero (∑ x, (1 + (ends i x : ℝ) + term (spin ∘ σ) i x))]
  conv_rhs => rhs; rw [← hz]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  unfold ends term
  by_cases hi : (x i).val + 1 < n
  case' pos =>
    have he : (x i).val + 1 ≠ n := by omega
    simp only [ite_eq_left hi, ite_eq_right he]
  case' neg =>
    have he : (x i).val + 1 = n := by omega
    simp only [ite_eq_right hi, ite_eq_left he, step_of_ge (le_of_not_gt hi), spin_mul_self]
  all_goals
    by_cases h0 : (x i).val = 0
    · simp [h0]
      ring
    · simp [h0, show 0 < (x i).val by omega]
      ring

private def baseline (n : ℕ) : ℝ := ∑ i : Fin 3, ∑ x : Vertex n, (1 + (ends i x : ℝ))

private def deviation (s : Vertex n → ℝ) : ℝ := ∑ i : Fin 3, ∑ x, term s i x

private theorem box_weight (β : ℝ) (σ : Option (Vertex n) → Bit) :
    spinWeight (fullGraph n) (fullCoupling n β) σ =
      Real.exp (β * (baseline n + deviation (spin ∘ relative σ))) := by
  rw [fullGraph, fullCoupling, spinWeight_ghost, fieldWeight, spinWeight, ← Real.exp_add]
  congr 1
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ x : Vertex n, β * (spin (relative σ x) * spin (relative σ (step i x)))) +
    (∑ x : Vertex n, β * (↑(∑ i, ends i x) : ℝ) * spin (relative σ x)) = _
  simp only [Nat.cast_sum, mul_assoc, ← mul_sum, ← mul_add]
  congr 1
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Vertex n))), ← sum_add_distrib, baseline, deviation,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  exact directional _ i

private theorem translated_term (f : Vertex m → Vertex n) (v : Fin 3 → ℕ)
    (hf : ∀ x i, (f x i).val = v i + (x i).val)
    {s : Vertex m → ℝ} {t : Vertex n → ℝ} (hin : ∀ x, t (f x) = s x)
    (hout : ∀ y, y ∉ Set.range f → t y = 1) (i : Fin 3) (x : Vertex m) :
    term s i x = term t i (f x) := by
  unfold term
  rw [hin]
  by_cases hx : (x i).val + 1 < m
  · have hfi := hf (step i x) i
    rw [step_of_lt hx] at hfi
    have ht : (f x i).val + 1 < n := by
      have := (f (step i x) i).isLt
      rw [hf]
      omega
    have he : step i (f x) = f (step i x) := by
      funext j
      apply Fin.ext
      rw [hf]
      by_cases hj : j = i
      · subst j
        rw [step_of_lt ht, step_of_lt hx, hf, Nat.add_assoc]
      rw [step_of_ne _ hj, step_of_ne _ hj, hf]
    rw [ite_eq_left hx, ite_eq_left ht, he, hin]
  · rw [ite_eq_right hx]
    by_cases ht : (f x i).val + 1 < n
    · have h : step i (f x) ∉ Set.range f := by
        rintro ⟨y, hy⟩
        have he := congrArg Fin.val (congrFun hy i)
        rw [hf, step_of_lt ht, hf] at he
        omega
      rw [ite_eq_left ht, hout _ h, sub_self, mul_zero]
    rw [ite_eq_right ht]

private theorem translated_deviation (f : Vertex m → Vertex n) (v : Fin 3 → ℕ)
    (hf : ∀ x i, (f x i).val = v i + (x i).val)
    {s : Vertex m → ℝ} {t : Vertex n → ℝ} (hin : ∀ x, t (f x) = s x)
    (hout : ∀ y, y ∉ Set.range f → t y = 1) :
    deviation s = deviation t := by
  apply sum_congr rfl
  intro i _
  apply Fintype.sum_of_injective f (translation_injective f v hf) _ _ _
    (translated_term f v hf hin hout i)
  intro y hy
  simp [term, hout y hy]

/-- Pinning every exterior vertex to the ghost preserves the smaller box's Boltzmann
weight up to the ratio of the two aligned weights. The inverse temperature can be signed. -/
theorem exists_weight_factor (f : Vertex m → Vertex n) (v : Fin 3 → ℕ)
    (hf : ∀ x i, (f x i).val = v i + (x i).val) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Option (Vertex m) → Bit) (τ : Option (Vertex n) → Bit),
      τ none = σ none → (∀ x, τ (some (f x)) = σ (some x)) →
      (∀ y, y ∉ Set.range f → τ (some y) = τ none) →
      spinWeight (fullGraph n) (fullCoupling n β) τ =
        C * spinWeight (fullGraph m) (fullCoupling m β) σ := by
  refine ⟨Real.exp (β * (baseline n - baseline m)), Real.exp_pos _, ?_⟩
  intro σ τ hg hin hout
  have h : deviation (spin ∘ relative σ) = deviation (spin ∘ relative τ) := by
    refine translated_deviation f v hf ?_ ?_
    · intro x
      simp [relative, hin x, hg]
    · intro y hy
      simp [relative, hout y hy, ZModModule.add_self]
  rw [box_weight, box_weight, h, ← Real.exp_add]
  congr 1
  ring

end StatMech.RandomCurrent.Box
