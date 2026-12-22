module

public import StatMech.Potts.Association
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The color of one site given the spins outside a region

Fix the spins outside a finite region of a network. Send all outside sites to one vertex.
The conditional bond weight is then the wired random-cluster weight restricted to the bond
sets that allow a coloring with the given outside spins, a decreasing event. By positive
association the restriction lowers the probability that a site is connected to the outside.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Tilt

variable {V W E C : Type*} (G : Network V E) (j : W ↪ V)

/-- Keep the region, given as the range of `j`, and send every other site to `none`. -/
def wired : Network (Option W) E where
  src e := Function.partialInv j (G.src e)
  dst e := Function.partialInv j (G.dst e)

/-- The two spin configurations agree off the region. -/
def Agree (τ σ : V → C) : Prop := ∀ y, (∀ w, j w ≠ y) → σ y = τ y

/-- The bonds allow a coloring with the prescribed spins off the region. -/
def Extends (τ : V → C) (A : Finset E) : Prop := ∃ σ, G.Compatible A σ ∧ Agree j τ σ

theorem inv_apply (w : W) : Function.partialInv j (j w) = some w :=
  Function.partialInv_left j.injective w

theorem inv_none {y : V} (h : ∀ w, j w ≠ y) : Function.partialInv j y = none := by
  simp [Function.partialInv, h]

theorem extends_anti (τ : V → C) {A B : Finset E} (h : A ⊆ B) (hb : Extends G j τ B) :
    Extends G j τ A := by
  obtain ⟨σ, hs, ht⟩ := hb
  exact ⟨σ, fun e he ↦ hs e (h he), ht⟩

variable [AddCommGroup C]

/-- Differences from one extension are the compatible colorings of the wired network that
vanish at the outside vertex. -/
def diffEquiv {τ σ₀ : V → C} {A : Finset E} (hc : G.Compatible A σ₀) (ha : Agree j τ σ₀) :
    {ρ : Option W → C // (wired G j).Compatible A ρ ∧ ρ none = 0} ≃
      {σ : V → C // G.Compatible A σ ∧ Agree j τ σ} := by
  have key (σ : V → C) (hσ : Agree j τ σ) (y : V) :
      (Function.partialInv j y).elim 0 (fun w ↦ σ (j w) - σ₀ (j w)) = σ y - σ₀ y := by
    by_cases h : ∃ w, j w = y
    · obtain ⟨w, rfl⟩ := h
      rw [inv_apply]
      rfl
    · rw [inv_none j (not_exists.mp h), hσ y (not_exists.mp h), ha y (not_exists.mp h), sub_self]
      rfl
  exact {
    toFun ρ := ⟨fun y ↦ ρ.1 (Function.partialInv j y) + σ₀ y,
      fun e he ↦ congrArg₂ (· + ·) (ρ.2.1 e he) (hc e he),
      fun y hy ↦ by simp [inv_none j hy, ρ.2.2, ha y hy]⟩
    invFun σ := ⟨fun o ↦ o.elim 0 (fun w ↦ σ.1 (j w) - σ₀ (j w)),
      fun e he ↦ by
        change (Function.partialInv j (G.src e)).elim _ _ =
          (Function.partialInv j (G.dst e)).elim _ _
        rw [key σ.1 σ.2.2, key σ.1 σ.2.2, σ.2.1 e he, hc e he], rfl⟩
    left_inv ρ := by
      apply Subtype.ext
      funext o
      cases o with
      | none => exact ρ.2.2.symm
      | some w => simp [inv_apply]
    right_inv σ := by
      apply Subtype.ext
      funext y
      change (Function.partialInv j y).elim _ _ + σ₀ y = _
      rw [key σ.1 σ.2.2, sub_add_cancel] }

/-- A compatible coloring is its value at `o` plus one that vanishes there. -/
def baseEquiv {U : Type*} (H : Network U E) (A : Finset E) (o : U) :
    C × {ρ : U → C // H.Compatible A ρ ∧ ρ o = 0} ≃ {ρ : U → C // H.Compatible A ρ} where
  toFun p := ⟨fun u ↦ p.2.1 u + p.1, fun e he ↦ congrArg (· + p.1) (p.2.2.1 e he)⟩
  invFun ρ := (ρ.1 o, ⟨fun u ↦ ρ.1 u - ρ.1 o,
    fun e he ↦ congrArg (· - ρ.1 o) (ρ.2 e he), sub_self _⟩)
  left_inv p := by
    refine Prod.ext (by simp [p.2.2.2]) (Subtype.ext (funext fun u ↦ ?_))
    simp [p.2.2.2]
  right_inv ρ := Subtype.ext (funext fun u ↦ by simp)

variable [Fintype V] [Fintype W] [Fintype C]

/-- Each admissible bond set has `q ^ (clusters - 1)` extensions of the outside spins. -/
theorem sum_extend (τ : V → C) (A : Finset E) :
    (∑ σ : V → C, if G.Compatible A σ ∧ Agree j τ σ then (1 : ℝ) else 0) =
      (Fintype.card C : ℝ)⁻¹ * ((Fintype.card C : ℝ) ^ (wired G j).count A *
        if Extends G j τ A then 1 else 0) := by
  by_cases h : Extends G j τ A
  · obtain ⟨σ₀, hc, ha⟩ := h
    have hq : (Fintype.card C : ℝ) ≠ 0 := by positivity
    have h₁ := Fintype.card_congr (baseEquiv (C := C) (wired G j) A none)
    rw [Fintype.card_prod, Fintype.card_congr (diffEquiv G j hc ha)] at h₁
    have h₂ : Fintype.card {ρ : Option W → C // (wired G j).Compatible A ρ} =
        Fintype.card C ^ (wired G j).count A := by
      convert (wired G j).count_compatible A C
    rw [h₂] at h₁
    rw [ite_eq_left ⟨σ₀, hc, ha⟩, mul_one, eq_inv_mul_iff_mul_eq₀ hq, ← Nat.cast_pow, ← h₁,
      Nat.cast_mul, Fintype.card_subtype, sum_boole]
  · rw [ite_eq_right h, mul_zero, mul_zero]
    exact sum_eq_zero fun σ _ ↦ ite_eq_right fun hs ↦ h ⟨σ, hs⟩

omit [Fintype W] in
/-- Off the cluster of the outside, the color of a site is uniform. -/
theorem sum_extend_color (τ : V → C) (A : Finset E) (x : W) (a : C) :
    (∑ σ : V → C, if (G.Compatible A σ ∧ Agree j τ σ) ∧ σ (j x) = a then (1 : ℝ) else 0) ≤
      ((Fintype.card C : ℝ)⁻¹ + (1 - (Fintype.card C : ℝ)⁻¹) *
        if (wired G j).Linked A (some x) none then 1 else 0) *
        ∑ σ : V → C, if G.Compatible A σ ∧ Agree j τ σ then (1 : ℝ) else 0 := by
  have hq : (Fintype.card C : ℝ) ≠ 0 := by positivity
  by_cases h : (wired G j).Linked A (some x) none
  · rw [ite_eq_left h, mul_one, add_sub_cancel, one_mul]
    refine sum_le_sum fun σ _ ↦ ?_
    by_cases h₁ : G.Compatible A σ ∧ Agree j τ σ <;> by_cases h₂ : σ (j x) = a <;> simp [h₁, h₂]
  rw [ite_eq_right h, mul_zero, add_zero]
  let n (b : C) : ℝ :=
    ∑ σ : V → C, if (G.Compatible A σ ∧ Agree j τ σ) ∧ σ (j x) = b then (1 : ℝ) else 0
  have hn (b : C) : n b = n a := by
    let s (t : C) (y : V) : C :=
      if (wired G j).Linked A (Function.partialInv j y) (some x) then t else 0
    have hs (t : C) : G.Compatible A (s t) := by
      intro e he
      have := (wired G j).edge_linked A he
      unfold Network.Linked at this
      change (wired G j).block A (Function.partialInv j (G.src e)) =
        (wired G j).block A (Function.partialInv j (G.dst e)) at this
      exact if_congr (by unfold Network.Linked; rw [this]) rfl rfl
    have ho (t : C) (y : V) (hy : ∀ w, j w ≠ y) : s t y = 0 := by
      simp only [s, inv_none j hy]
      exact ite_eq_right fun hl ↦ h hl.symm
    have hx (t : C) : s t (j x) = t := by
      simp only [s, inv_apply]
      exact ite_eq_left rfl
    have move (t : C) (σ : V → C) (hσ : G.Compatible A σ ∧ Agree j τ σ) :
        G.Compatible A (σ + s t) ∧ Agree j τ (σ + s t) :=
      ⟨fun e he ↦ congrArg₂ (· + ·) (hσ.1 e he) (hs t e he),
        fun y hy ↦ by simp [ho t y hy, hσ.2 y hy]⟩
    have neg (t : C) : s (-t) = -s t := by
      funext y
      simp only [s, Pi.neg_apply]
      split <;> simp
    refine Fintype.sum_equiv (Equiv.addRight (s (a - b))) _ _ fun σ ↦ ?_
    refine if_congr ⟨fun hσ ↦ ⟨move _ _ hσ.1, ?_⟩, fun hσ ↦ ⟨?_, ?_⟩⟩ rfl rfl
    · simp [hx, hσ.2]
    · have := move (-(a - b)) _ hσ.1
      rwa [neg, Equiv.coe_addRight, add_neg_cancel_right] at this
    · have := hσ.2
      simp only [Equiv.coe_addRight, Pi.add_apply, hx] at this
      rw [eq_sub_of_add_eq this, sub_sub_cancel]
  have ht : (∑ σ : V → C, if G.Compatible A σ ∧ Agree j τ σ then (1 : ℝ) else 0) =
      ∑ b, n b := by
    simp only [n]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ ↦ ?_
    by_cases h₁ : G.Compatible A σ ∧ Agree j τ σ <;> simp [h₁]
  rw [ht, sum_congr rfl fun b _ ↦ hn b, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hq, one_mul]

variable [Fintype E] (v : E → ℝ)

omit [AddCommGroup C] in
theorem sum_outside (P : (V → C) → Prop) [DecidablePred P] :
    (∑ σ, if P σ then G.spinMass v σ else 0) =
      ∑ A, Network.bondMass v A * ∑ σ, if G.Compatible A σ ∧ P σ then (1 : ℝ) else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  by_cases h : P σ
  · rw [ite_eq_left h, ← G.sum_bonds v σ]
    refine sum_congr rfl fun A _ ↦ ?_
    by_cases hc : G.Compatible A σ <;> simp [Network.joint, h, hc]
  · simp [h]

/-- The largest conditional probability of a color at `x`, over all spins off the region. -/
def bound (C : Type*) [Fintype C] [Nonempty C] (hv : ∀ e, 0 ≤ v e) (x : W) : ℝ :=
  (Fintype.card C : ℝ)⁻¹ + (1 - (Fintype.card C : ℝ)⁻¹) *
    ((wired G j).fk v hv (Fintype.card C) (by positivity)).expect
      fun A ↦ if (wired G j).Linked A (some x) none then (1 : ℝ) else 0

/-- Conditionally on the spins off a region, a color at `x` has probability at most
`1/q + (1 - 1/q)` times the wired probability that `x` is connected to the outside. -/
theorem color_le (hv : ∀ e, 0 ≤ v e) (τ : V → C) (x : W) (a : C) :
    (∑ σ, if Agree j τ σ ∧ σ (j x) = a then G.spinMass v σ else 0) ≤
      bound G j v C hv x * ∑ σ, if Agree j τ σ then G.spinMass v σ else 0 := by
  let q : ℝ := Fintype.card C
  have hq : 0 < q := by positivity
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  let μ := (wired G j).fk v hv q hq
  let g (A : Finset E) : ℝ :=
    q⁻¹ + (1 - q⁻¹) * if (wired G j).Linked A (some x) none then 1 else 0
  let D (A : Finset E) : ℝ := if Extends G j τ A then 1 else 0
  have hg : Monotone g := by
    intro A B h
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ ?_) _
    · by_cases ha : (wired G j).Linked A (some x) none
      · simp [ha, (wired G j).linked_mono A h ha]
      · rw [ite_eq_right ha]
        split <;> simp
    · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1)
  have hD : Monotone fun A ↦ -D A := by
    intro A B h
    refine neg_le_neg ?_
    by_cases hb : Extends G j τ B
    · simp [D, hb, extends_anti G j τ h hb]
    · simp only [D, ite_eq_right hb]
      split <;> simp
  have hb : bound G j v C hv x = μ.expect g := by
    rw [bound, μ.expect_add, μ.expect_const]
    congr 1
    exact (μ.expect_smul (F := ℝ) _ _).symm
  have hcov : μ.expect (fun A ↦ g A * D A) ≤ μ.expect g * μ.expect D := by
    have h := (wired G j).fk_positive_association hv hq1 hg hD
    have h₁ (f : Finset E → ℝ) : μ.expect (fun A ↦ -f A) = -μ.expect f := by
      simpa using μ.expect_smul (-1) f
    change μ.expect g * μ.expect (fun A ↦ -D A) ≤ μ.expect (fun A ↦ g A * -D A) at h
    simp_rw [mul_neg] at h
    rw [h₁, h₁, mul_neg] at h
    exact neg_le_neg_iff.mp h
  have hsum (f : Finset E → ℝ) :
      ∑ A, Network.bondMass v A * (f A * (q⁻¹ * (q ^ (wired G j).count A * D A))) =
        q⁻¹ * (μ.total * μ.expect fun A ↦ f A * D A) := by
    unfold Weight.expect
    rw [smul_eq_mul, mul_inv_cancel_left₀ μ.total_pos.ne', mul_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    change _ = q⁻¹ * (Network.bondMass v A * q ^ (wired G j).count A * _)
    ring
  have hd := hsum fun _ ↦ 1
  simp only [one_mul] at hd
  rw [hb, sum_outside G v, sum_outside G v]
  simp_rw [← and_assoc]
  calc
    _ ≤ ∑ A, Network.bondMass v A * (g A * (q⁻¹ * (q ^ (wired G j).count A * D A))) := by
      refine sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun e _ ↦ hv e)
      rw [← sum_extend G j τ A]
      exact sum_extend_color G j τ A x a
    _ = q⁻¹ * (μ.total * μ.expect fun A ↦ g A * D A) := hsum g
    _ ≤ q⁻¹ * (μ.total * (μ.expect g * μ.expect D)) := by
      have := μ.total_pos
      gcongr
    _ = μ.expect g * (q⁻¹ * (μ.total * μ.expect D)) := by ring
    _ = _ := by
      rw [← hd]
      congr 1
      exact sum_congr rfl fun A _ ↦ by rw [sum_extend G j τ A]

/-- The one-site bound in expectation, against a nonnegative function of the outside spins. -/
theorem expect_color_le (hv : ∀ e, 0 ≤ v e) (x : W) (a : C) (F : (V → C) → ℝ)
    (h₀ : ∀ σ, 0 ≤ F σ) (hF : ∀ τ σ, Agree j τ σ → F σ = F τ) :
    (G.potts v hv C).expect (fun σ ↦ (if σ (j x) = a then 1 else 0) * F σ) ≤
      bound G j v C hv x * (G.potts v hv C).expect F := by
  -- Every configuration agrees with equally many boundary conditions.
  let K : ℝ := ∑ ρ : V → C, if Agree j 0 ρ then 1 else 0
  have hK : 0 < K := by
    refine sum_pos' (fun _ _ ↦ by split <;> simp) ⟨0, mem_univ _, ?_⟩
    simp [Agree]
  have count (σ : V → C) : (∑ τ : V → C, if Agree j τ σ then (1 : ℝ) else 0) = K := by
    refine Fintype.sum_equiv (Equiv.subRight σ) _ _ fun τ ↦ if_congr ?_ rfl rfl
    exact forall₂_congr fun y _ ↦ by simp [sub_eq_zero, eq_comm]
  have average (f : (V → C) → ℝ) :
      ∑ τ, F τ * (∑ σ, if Agree j τ σ then f σ else 0) = K * ∑ σ, f σ * F σ := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← count σ, sum_mul]
    refine sum_congr rfl fun τ _ ↦ ?_
    by_cases h : Agree j τ σ
    · simp [h, hF τ σ h, mul_comm]
    · simp [h]
  have h := sum_le_sum fun τ (_ : τ ∈ univ) ↦
    mul_le_mul_of_nonneg_left (color_le G j v hv τ x a) (h₀ τ)
  simp_rw [mul_left_comm (F _) (bound G j v C hv x)] at h
  rw [← mul_sum, average] at h
  have he (τ : V → C) : (∑ σ, if Agree j τ σ ∧ σ (j x) = a then G.spinMass v σ else 0) =
      ∑ σ, if Agree j τ σ then (if σ (j x) = a then G.spinMass v σ else 0) else 0 :=
    sum_congr rfl fun σ _ ↦ by rw [ite_and]
  simp_rw [he] at h
  rw [average, mul_left_comm] at h
  have h := le_of_mul_le_mul_left h hK
  unfold Weight.expect
  simp only [smul_eq_mul]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h)
    (inv_nonneg.mpr (G.potts v hv C).total_pos.le)
  refine sum_congr rfl fun σ _ ↦ ?_
  change G.spinMass v σ * _ = _
  split <;> simp

end StatMech.Cubic.Tilt
