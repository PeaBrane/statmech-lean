module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reflection positivity for a finite spin sum

A reflection pairs the two open halves of a finite set. Fixing all spins on the
separating row leaves two independent sums over the same assignments.
-/
@[expose] public section
open scoped ComplexOrder ComplexConjugate

namespace StatMech

variable {V C : Type*}

/-- Record the spins on the row, the reflected lower half, and the upper half. -/
private def splitSpins (ρ : V → V) (h : V → ℤ) (hi : Function.Involutive ρ)
    (hr : ∀ x, h (ρ x) = -h x) :
    (V → C) ≃ ({x // h x = 0} → C) × ({x // 0 < h x} → C) × ({x // 0 < h x} → C) where
  toFun σ := (fun x ↦ σ x, fun x ↦ σ (ρ x), fun x ↦ σ x)
  invFun a x := if hz : h x = 0 then a.1 ⟨x, hz⟩
    else if hp : 0 < h x then a.2.2 ⟨x, hp⟩
    else a.2.1 ⟨ρ x, by rw [hr]; omega⟩
  left_inv σ := by
    funext x
    dsimp
    split
    · rfl
    split
    · rfl
    rw [hi x]
  right_inv a := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext x
      simp [x.property]
    · funext x
      have hn : h (ρ x) < 0 := by rw [hr]; exact neg_neg_of_pos x.property
      simp [hn.ne, hn.not_gt, hi x]
    · funext x
      simp [x.property, x.property.ne']

/-- A finite reflection fixing the row gives a nonnegative sum for every observable
supported in the closed upper half. Each row assignment contributes a squared modulus. -/
theorem reflection_sum_sq_nonneg [Fintype V] [DecidableEq V] [Fintype C]
    (ρ : V → V) (h : V → ℤ) (hi : Function.Involutive ρ) (hr : ∀ x, h (ρ x) = -h x)
    (hf : ∀ x, h x = 0 → ρ x = x) (g : (V → C) → ℂ)
    (hg : ∀ σ τ, (∀ x, 0 ≤ h x → σ x = τ x) → g σ = g τ) :
    0 ≤ ∑ σ : V → C, conj (g (σ ∘ ρ)) * g σ := by
  let e := splitSpins (C := C) ρ h hi hr
  let G (a : {x // h x = 0} → C) (b : {x // 0 < h x} → C) := g (e.symm (a, b, b))
  have hG (σ : V → C) : g σ = G (fun x ↦ σ x) (fun x ↦ σ x) := by
    apply hg
    intro x hx
    rcases hx.eq_or_lt with hz | hp
    · simp [e, splitSpins, hz.symm]
    simp [e, splitSpins, hp, hp.ne']
  have hs := Fintype.sum_equiv e (fun σ ↦ conj (g (σ ∘ ρ)) * g σ)
    (fun a ↦ conj (G a.1 a.2.1) * G a.1 a.2.2) (by
      intro σ
      rw [hG (σ ∘ ρ), hG σ]
      have hrow : (fun x : {x // h x = 0} ↦ (σ ∘ ρ) x) = fun x ↦ σ x.val := by
        funext x
        rw [Function.comp_apply, hf _ x.property]
      rw [hrow]
      rfl)
  rw [hs, Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hpos : 0 ≤ conj (∑ b, G a b) * (∑ b, G a b) := star_mul_self_nonneg _
  rw [map_sum, Finset.sum_mul_sum] at hpos
  exact hpos

end StatMech
