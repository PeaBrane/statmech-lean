module

public import StatMech.RandomCurrent.Edge
public import StatMech.Finite.Bernoulli
public import StatMech.Finite.Product
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Section 7 of the Ising one-arm paper. After fixing the two parities, an edge of
the smaller graph is open with probability `tanh² t` if both parities vanish, and surely
open otherwise. We also keep the exterior bonds, with their single-current law. -/
@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.RandomCurrent

/-- An exterior edge carries just the second current, so its even multiplicity
vanishes with probability `1 / cosh t`. -/
def openProb (t : ℝ) (inside : Bool) (p r : Bit) : Set.Icc (0 : ℝ) 1 :=
  if p = 0 ∧ r = 0 then
    ⟨1 - (Real.cosh (if inside then t else 0) * Real.cosh t)⁻¹,
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
        (Real.one_le_cosh _) (Real.one_le_cosh t))),
      sub_le_self _ (by positivity)⟩
  else ⟨1, zero_le_one, le_rfl⟩

theorem openProb_even (t : ℝ) : (openProb t true 0 0).val = Real.tanh t ^ 2 := by
  simp only [openProb, and_self, ↓reduceIte, ← sq, Real.tanh_eq_sinh_div_cosh, div_pow,
    Real.sinh_sq, sub_div, one_div]
  rw [div_self (pow_ne_zero _ (Real.cosh_pos t).ne')]

theorem openProb_exterior_even (t : ℝ) :
    (openProb t false 0 0).val = 1 - (Real.cosh t)⁻¹ := by
  simp [openProb]

theorem openProb_odd (t : ℝ) (inside : Bool) {p r : Bit} (h : p ≠ 0 ∨ r ≠ 0) :
    (openProb t inside p r).val = 1 := by
  rw [openProb, ite_eq_right (not_and_or.mpr h)]

theorem tanh_sq_le_openProb (t : ℝ) (p r : Bit) :
    Real.tanh t ^ 2 ≤ (openProb t true p r).val := by
  by_cases h : p = 0 ∧ r = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact (openProb_even t).ge
  rw [openProb_odd t true (not_and_or.mp h)]
  exact (Real.tanh_sq_lt_one t).le

theorem openProb_pos {t : ℝ} (ht : 0 < t) (p r : Bit) :
    0 < (openProb t true p r).val := by
  apply lt_of_lt_of_le _ (tanh_sq_le_openProb t p r)
  rw [Real.tanh_eq_sinh_div_cosh]
  exact pow_pos (div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)) _

theorem joint_eq_bernoulli (t : ℝ) (inside : Bool) (p r : Bit) (b : Bool) :
    joint t inside p r b = single (if inside then t else 0) p * single t r *
      (Weight.bernoulli (openProb t inside p r)).prob b := by
  have hprob (q : Set.Icc (0 : ℝ) 1) :
      (Weight.bernoulli q).prob b = if b then q.val else 1 - q.val := by
    simp [Weight.prob, Weight.total, Weight.bernoulli]
  rw [hprob]
  by_cases h : p = 0 ∧ r = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hne := mul_ne_zero (Real.cosh_pos (if inside then t else 0)).ne' (Real.cosh_pos t).ne'
    cases b <;>
      simp [joint, single, openProb, mul_sub, -mul_inv_rev, mul_inv_cancel₀ hne]
  cases b <;> simp [joint, openProb, h]

variable {E : Type*} [Fintype E] [DecidableEq E]

def environment (J : E → ℝ) (I : Finset E) (p r : E → Bit) : Weight (E → Bool) :=
  Weight.product fun e ↦ Weight.bernoulli (openProb (J e) (decide (e ∈ I)) (p e) (r e))

/-- Exact factorization even for parities with zero weight. -/
theorem jointMass_eq_bernoulli (J : E → ℝ) (I : Finset E) (p r : E → Bit) (b : E → Bool) :
    jointMass J I p r b = mass (mask I J) p * mass J r * (environment J I p r).prob b := by
  simp only [jointMass, joint_eq_bernoulli, environment, Weight.product_prob, mass,
    mask, prod_mul_distrib, decide_eq_true_eq]

theorem environment_law (J : E → ℝ) (I : Finset E) (p r : E → Bit) (b : E → Bool)
    (h : 0 < ∑ x, jointMass J I p r x) :
    jointMass J I p r b / (∑ x, jointMass J I p r x) = (environment J I p r).prob b := by
  simp only [jointMass_eq_bernoulli, ← mul_sum, Weight.sum_prob, mul_one] at h ⊢
  rw [mul_div_cancel_left₀ _ h.ne']

/-- A cylinder in a finite product has the probability given by its specified coordinates. -/
theorem product_assignment {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ : E → Weight Ω)
    (s : Finset E) (z : E → Ω) :
    (∑ x : E → Ω, if ∀ e ∈ s, x e = z e then (Weight.product μ).prob x else 0) =
      ∏ e ∈ s, (μ e).prob (z e) := by
  let f (e : E) (y : Ω) := if e ∈ s ∧ y ≠ z e then 0 else (μ e).prob y
  have heq (x : E → Ω) :
      (if ∀ e ∈ s, x e = z e then (Weight.product μ).prob x else 0) = ∏ e, f e (x e) := by
    split
    next h =>
      rw [Weight.product_prob]
      exact prod_congr rfl fun e _ ↦ (ite_eq_right (fun hn ↦ hn.2 (h e hn.1))).symm
    next h =>
      push Not at h
      obtain ⟨e, he, hne⟩ := h
      exact (prod_eq_zero (mem_univ e) (by simp [f, he, hne])).symm
  have marginal (e : E) : ∑ y, f e y = if e ∈ s then (μ e).prob (z e) else 1 := by
    by_cases h : e ∈ s
    · simp [f, h, Ne, ite_not]
    simp [f, h, Weight.sum_prob]
  simp_rw [heq]
  rw [← Fintype.prod_sum (κ := fun _ : E ↦ Ω) f]
  simp_rw [marginal, prod_ite_mem, univ_inter]

/-- Unnormalized mass with the two parities and the bond indicators on `s` prescribed. -/
def assignedMass (J : E → ℝ) (I : Finset E) (p r : E → Bit) (s : Finset E) (z : E → Bool) :=
  ∑ b : E → Bool, if ∀ e ∈ s, b e = z e then jointMass J I p r b else 0

theorem assignedMass_eq_prod (J : E → ℝ) (I : Finset E) (p r : E → Bit)
    (s : Finset E) (z : E → Bool) :
    assignedMass J I p r s z = mass (mask I J) p * mass J r *
      ∏ e ∈ s, (Weight.bernoulli (openProb (J e) (decide (e ∈ I)) (p e) (r e))).prob (z e) := by
  unfold assignedMass
  rw [← product_assignment (fun e ↦
    Weight.bernoulli (openProb (J e) (decide (e ∈ I)) (p e) (r e))) s z, mul_sum]
  exact sum_congr rfl fun b _ ↦ by rw [jointMass_eq_bernoulli, mul_ite, mul_zero]; rfl

/-- Parity structure for an arbitrary set of interior bonds, also after observing the
bond states on any disjoint set. In particular this set may contain all ghost bonds. -/
theorem conditional_bonds (J : E → ℝ) (I : Finset E) (p r : E → Bit)
    {s u : Finset E} (z : E → Bool) (hs : s ⊆ I) (hu : Disjoint u s)
    (h : 0 < assignedMass J I p r u z) :
    assignedMass J I p r (u ∪ s) z / assignedMass J I p r u z =
      ∏ e ∈ s, (Weight.bernoulli (openProb (J e) true (p e) (r e))).prob (z e) := by
  rw [div_eq_iff h.ne', mul_comm _ (assignedMass ..)]
  rw [assignedMass_eq_prod, assignedMass_eq_prod, prod_union hu, ← mul_assoc]
  congr 1
  exact prod_congr rfl fun e he ↦ by rw [decide_eq_true (hs he)]

variable {V : Type*}

/-- Condition on the parity configuration in both currents, preserving the source restrictions. -/
theorem sector_sum_environment (G : Network V E) (J : E → ℝ) (I : Finset E)
    (a c : (V → Bit) → Bit) (f : (E → Bool) → ℝ) :
    ∑ b, sector G J I a c b * f b =
      ∑ p : E → Bit, ∑ r : E → Bit, if flux G p = a ∧ flux G r = c then
        mass (mask I J) p * mass J r * (environment J I p r).expect f else 0 := by
  unfold sector
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases h : flux G p = a ∧ flux G r = c
  · simp only [ite_eq_left h, jointMass_eq_bernoulli, Weight.expect_prob, mul_sum, mul_assoc]
  simp [h]

theorem sector_le_of_environment_le (G : Network V E) {J : E → ℝ} (I : Finset E)
    (a c : (V → Bit) → Bit) (hJ : ∀ e, 0 ≤ J e) {f g : (E → Bool) → ℝ}
    (h : ∀ p r, flux G p = a → flux G r = c →
      (environment J I p r).expect f ≤ (environment J I p r).expect g) :
    ∑ b, sector G J I a c b * f b ≤ ∑ b, sector G J I a c b * g b := by
  rw [sector_sum_environment, sector_sum_environment]
  refine sum_le_sum fun p _ ↦ sum_le_sum fun r _ ↦ ?_
  split
  next hr =>
    have hm (e : E) : 0 ≤ mask I J e := by unfold mask; split; exact hJ _; exact le_rfl
    exact mul_le_mul_of_nonneg_left (h p r hr.1 hr.2)
      (mul_nonneg (mass_nonneg hm p) (mass_nonneg hJ r))
  exact le_rfl

/-- Insert a prescribed family of open edges, retaining all other indicators. -/
def forceOpen (s : Finset E) (b : E → Bool) : E → Bool :=
  fun e ↦ if e ∈ s then true else b e

theorem environment_forceOpen_le (J : E → ℝ) (I : Finset E) (p r : E → Bit)
    {s : Finset E} (hs : s ⊆ I) (f : (E → Bool) → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∏ e ∈ s, Real.tanh (J e) ^ 2) * (environment J I p r).expect (fun b ↦ f (forceOpen s b)) ≤
      (environment J I p r).expect f := by
  let μ := fun e ↦ Weight.bernoulli (openProb (J e) (decide (e ∈ I)) (p e) (r e))
  have step (e : E) (he : e ∈ I) (g : (E → Bool) → ℝ) (hg : ∀ b, 0 ≤ g b) :
      Real.tanh (J e) ^ 2 * (Weight.product μ).expect (fun b ↦ g (Function.update b e true)) ≤
        (Weight.product μ).expect g := by
    have hl := (Weight.product μ).expect_smul (Real.tanh (J e) ^ 2)
      (fun b ↦ g (Function.update b e true))
    simp only [smul_eq_mul] at hl
    rw [← hl, ← Weight.resample μ μ e (fun _ _ ↦ rfl) g]
    refine Weight.expect_mono _ fun b ↦ ?_
    rw [show μ e = Weight.bernoulli (openProb (J e) true (p e) (r e)) by simp [μ, he],
      Weight.bernoulli_expect]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (tanh_sq_le_openProb _ _ _) (hg _))
      (mul_nonneg (sub_nonneg.mpr (openProb _ _ _ _).property.2) (hg _))
  induction s using Finset.induction_on with
  | empty =>
    have h0 (b : E → Bool) : forceOpen ∅ b = b := by funext i; simp [forceOpen]
    simp [h0]
  | @insert e s he ih =>
    have hforce (b : E → Bool) :
        forceOpen (insert e s) b = forceOpen s (Function.update b e true) := by
      funext i
      by_cases hi : i = e
      · simp [hi, forceOpen]
      simp [forceOpen, hi]
    rw [prod_insert he, mul_comm (Real.tanh (J e) ^ 2), mul_assoc]
    simp only [hforce]
    refine le_trans ?_ (ih (subset_trans (subset_insert _ _) hs))
    exact mul_le_mul_of_nonneg_left
      (step e (hs (mem_insert_self ..)) (fun b ↦ f (forceOpen s b)) (fun _ ↦ hf _))
      (prod_nonneg fun _ _ ↦ sq_nonneg _)

/-- Insertion tolerance for the full law at arbitrary sources. The observable need
only be nonnegative. No order assumption on the occupied bonds is needed. -/
theorem sector_forceOpen_le (G : Network V E) {J : E → ℝ} {I : Finset E}
    (a c : (V → Bit) → Bit) (hJ : ∀ e, 0 ≤ J e) {s : Finset E} (hs : s ⊆ I)
    (f : (E → Bool) → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∏ e ∈ s, Real.tanh (J e) ^ 2) * (∑ b, sector G J I a c b * f (forceOpen s b)) ≤
      ∑ b, sector G J I a c b * f b := by
  rw [mul_sum]
  simp only [mul_left_comm (∏ e ∈ s, Real.tanh (J e) ^ 2) (sector _ _ _ _ _ _)]
  apply sector_le_of_environment_le G I a c hJ
  intro p r _ _
  have hl := (environment J I p r).expect_smul (∏ e ∈ s, Real.tanh (J e) ^ 2)
    (fun b ↦ f (forceOpen s b))
  simp only [smul_eq_mul] at hl
  rw [hl]
  exact environment_forceOpen_le J I p r hs f hf

end StatMech.RandomCurrent
