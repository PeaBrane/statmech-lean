module

public import StatMech.Potts.Charges
public import StatMech.Potts.Association
public import StatMech.Finite.Probability
public import Mathlib.Data.Fintype.Sum

/-! Correlation inequalities for products of characters of finite Potts spins.
Neutrality is increasing in the bonds. Two neutral lists of marks stay neutral
when concatenated, even if their site maps overlap. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech

theorem Weight.expect_indicator {Ω : Type*} [Fintype Ω] (μ : Weight Ω) (P : Ω → Prop) :
    μ.expect (fun a ↦ if P a then (1 : ℂ) else 0) =
      ↑(μ.expect (fun a ↦ if P a then (1 : ℝ) else 0)) := by
  simp only [Weight.expect, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_sum]
  refine congrArg _ (sum_congr rfl ?_)
  intro a _
  split <;> simp

/-- The real indicator of an increasing event is increasing. -/
theorem monotone_event {α : Type*} [Preorder α] {P : α → Prop} (hp : Monotone P) :
    Monotone (fun x ↦ if P x then (1 : ℝ) else 0) := by
  intro x y h
  by_cases hx : P x
  · simp [hx, show P y from hp h hx]
  simp [hx]
  split <;> simp

namespace Network
variable {V E I J C : Type*} (G : Network V E)
  [Fintype I] [Fintype J] [CommRing C]

/-- When components merge, their charges add. -/
theorem neutral_mono [Fintype V] (x : I → V) (a : I → C) :
    Monotone (fun A ↦ G.Neutral A x a) := by
  intro A B hAB h b
  let t := univ.filter fun i ↦ G.block B (x i) = b
  change ∑ i ∈ t, a i = 0
  rw [← sum_fiberwise t (G.block A ∘ x) a]
  apply sum_eq_zero
  intro c _
  by_cases hc : ∃ i ∈ t, G.block A (x i) = c
  · obtain ⟨i, hi, rfl⟩ := hc
    have he : t.filter (fun j ↦ (G.block A ∘ x) j = G.block A (x i)) =
        univ.filter (fun j ↦ (G.block A ∘ x) j = G.block A (x i)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, Function.comp_apply, t]
      exact and_iff_right_of_imp fun hj ↦
        Eq.trans (G.linked_mono A hAB hj) (mem_filter.mp hi).2
    rw [he]
    exact h _
  exact sum_eq_zero fun i hi ↦ False.elim (hc ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩)

theorem neutral_append {A : Finset E} {x : I → V} {a : I → C} {y : J → V} {b : J → C}
    (hx : G.Neutral A x a) (hy : G.Neutral A y b) :
    G.Neutral A (Sum.elim x y) (Sum.elim a b) := by
  intro c
  have he : fiberCharge (G.block A ∘ Sum.elim x y) (Sum.elim a b) c =
      fiberCharge (G.block A ∘ x) a c + fiberCharge (G.block A ∘ y) b c := by
    simp only [fiberCharge, sum_filter, Fintype.sum_sum_type]
    rfl
  rw [he, hx c, hy c, add_zero]

variable [Fintype V] [Fintype E] {v w : E → ℝ}

/-- Positive association followed by inclusion of the intersection into a target event. -/
theorem fk_event_product (hv : ∀ e, 0 ≤ v e) {q : ℝ} (hq : 1 ≤ q)
    {P Q R : Finset E → Prop} (hp : Monotone P) (hq' : Monotone Q)
    (hr : ∀ A, P A → Q A → R A) :
    let μ := G.fk v hv q (zero_lt_one.trans_le hq)
    μ.expect (fun A ↦ if P A then (1 : ℝ) else 0) *
      μ.expect (fun A ↦ if Q A then (1 : ℝ) else 0) ≤
      μ.expect (fun A ↦ if R A then (1 : ℝ) else 0) := by
  refine (G.fk_positive_association hv hq (monotone_event hp) (monotone_event hq')).trans ?_
  apply Weight.expect_mono
  intro A
  split_ifs <;> norm_num
  exact ‹¬R A› (hr A ‹P A› ‹Q A›)

variable [Fintype C] {χ : AddChar C ℂ}

theorem multipoint_re (hv : ∀ e, 0 ≤ v e) (hχ : χ.IsPrimitive) (x : I → V) (a : I → C) :
    ((G.potts v hv C).expect (spinWord χ x a)).re =
      (G.fk v hv (Fintype.card C) (by positivity)).expect
        (fun A ↦ if G.Neutral A x a then (1 : ℝ) else 0) := by
  rw [G.multipoint v hv hχ, Weight.expect_indicator, Complex.ofReal_re]

/-- Increasing any ferromagnetic activities increases every character moment. -/
theorem multipoint_mono (hv : ∀ e, 0 ≤ v e) (hvw : v ≤ w)
    (hχ : χ.IsPrimitive) (x : I → V) (a : I → C) :
    ((G.potts v hv C).expect (spinWord χ x a)).re ≤
      ((G.potts w (fun e ↦ (hv e).trans (hvw e)) C).expect (spinWord χ x a)).re := by
  have hq : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  rw [G.multipoint_re hv hχ, G.multipoint_re _ hχ]
  exact G.fk_stochastic_mono hv hvw hq le_rfl (monotone_event (G.neutral_mono x a))

/-- A Griffiths inequality of arbitrary order for two character words. -/
theorem multipoint_product (hv : ∀ e, 0 ≤ v e) (hχ : χ.IsPrimitive)
    (x : I → V) (a : I → C) (y : J → V) (b : J → C) :
    let μ := G.potts v hv C
    (μ.expect (spinWord χ x a)).re * (μ.expect (spinWord χ y b)).re ≤
      (μ.expect (fun σ ↦ spinWord χ x a σ * spinWord χ y b σ)).re := by
  have hq : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  have he : (fun σ ↦ spinWord χ x a σ * spinWord χ y b σ) =
      spinWord χ (Sum.elim x y) (Sum.elim a b) := by
    funext σ
    simp [spinWord, Fintype.prod_sum_type]
  dsimp only
  rw [he, G.multipoint_re hv hχ, G.multipoint_re hv hχ, G.multipoint_re hv hχ]
  exact G.fk_event_product hv hq (G.neutral_mono x a) (G.neutral_mono y b)
    (fun _ ↦ G.neutral_append)

end Network
end StatMech
