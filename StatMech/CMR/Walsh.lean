module

public import StatMech.CMR.Blue
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finite Walsh expansions of odd two-replica observables

A separate spin flip in either replica removes the even terms in that replica. The same
finite expansion applies for every value of the disorder parameter. Its coefficients depend
continuously on that parameter when the observable does.
-/

@[expose] public section
noncomputable section
open Finset

namespace StatMech.CMR.Walsh

variable {V : Type*}

def character (A : Finset V) (σ : V → Bool) : ℝ := ∏ i ∈ A, spin (σ i)

theorem abs_character (A : Finset V) (σ : V → Bool) : |character A σ| = 1 := by
  have h (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin, Tilt.sign]
  simp [character, Finset.abs_prod, h]

theorem character_reverse (A : Finset V) (σ : V → Bool) :
    character A (reverse σ) = (-1) ^ A.card * character A σ := by
  have h (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin, Tilt.sign]
  simp only [character, reverse, h, prod_neg]

variable [Fintype V] [DecidableEq V]

def transform (f : (V → Bool) → ℝ) (A : Finset V) : ℝ :=
  (∑ σ, f σ * character A σ) / Fintype.card (V → Bool)

theorem kernel (σ τ : V → Bool) :
    ∑ A : Finset V, character A σ * character A τ =
      if σ = τ then (Fintype.card (V → Bool) : ℝ) else 0 := by
  have hp : ∑ A : Finset V, character A σ * character A τ =
      ∏ i, (1 + spin (σ i) * spin (τ i)) := by
    simp only [prod_one_add, powerset_univ, prod_mul_distrib, character]
  rw [hp]
  split
  next h =>
    subst τ
    have he (b : Bool) : 1 + spin b * spin b = 2 := by cases b <;> norm_num [spin, Tilt.sign]
    simp [he]
  next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ i) ?_
    cases hx : σ i <;> cases hy : τ i <;> simp_all [spin, Tilt.sign]

theorem inversion (f : (V → Bool) → ℝ) (σ : V → Bool) :
    f σ = ∑ A, transform f A * character A σ := by
  unfold transform
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, kernel]
  simp [mul_ite]

theorem transform_bound (f : (V → Bool) → ℝ) (hf : ∀ σ, |f σ| ≤ 1) (A : Finset V) :
    |transform f A| ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card (V → Bool) := by positivity
  rw [transform, abs_div, abs_of_pos hc, div_le_iff₀ hc, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul, abs_character, mul_one, sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) fun σ _ ↦ hf σ

theorem transform_zero (f : (V → Bool) → ℝ) (hf : ∀ σ, f (reverse σ) = -f σ)
    {A : Finset V} (ha : Even A.card) : transform f A = 0 := by
  have hr : Function.Involutive (@reverse V) := by intro σ; funext i; simp [reverse]
  have h := Equiv.sum_comp (hr.toPerm reverse) (fun σ ↦ f σ * character A σ)
  change ∑ σ, f (reverse σ) * character A (reverse σ) = ∑ σ, f σ * character A σ at h
  simp only [hf, character_reverse, ha.neg_one_pow, one_mul, neg_mul, sum_neg_distrib] at h
  rw [transform, show ∑ σ, f σ * character A σ = 0 by linarith, zero_div]

def oddSets (V : Type*) [Fintype V] : Finset (Finset V) :=
  univ.filter fun A ↦ Odd A.card

theorem odd_inversion (f : (V → Bool) → ℝ) (hf : ∀ σ, f (reverse σ) = -f σ)
    (σ : V → Bool) : f σ = ∑ A ∈ oddSets V, transform f A * character A σ := by
  refine (inversion f σ).trans (sum_subset (filter_subset _ _) ?_).symm
  intro A hA h
  have ha : Even A.card := by simpa [← Nat.not_even_iff_odd] using h
  rw [transform_zero f hf ha, zero_mul]

variable (f : (V → Bool) → (V → Bool) → ℝ)

def coeff (A B : Finset V) := transform (fun τ ↦ transform (fun σ ↦ f σ τ) A) B

theorem coeff_bound (hf : ∀ σ τ, |f σ τ| ≤ 1) (A B : Finset V) : |coeff f A B| ≤ 1 :=
  transform_bound _ (fun τ ↦ transform_bound _ (fun σ ↦ hf σ τ) A) B

/-- Only pairs of odd sets occur, with one character in each replica. -/
theorem odd_expansion (h₁ : ∀ σ τ, f (reverse σ) τ = -f σ τ)
    (h₂ : ∀ σ τ, f σ (reverse τ) = -f σ τ) (σ τ : V → Bool) :
    f σ τ = ∑ A ∈ oddSets V, ∑ B ∈ oddSets V,
      coeff f A B * character A σ * character B τ := by
  refine (odd_inversion (fun σ ↦ f σ τ) (fun σ ↦ h₁ σ τ) σ).trans ?_
  refine sum_congr rfl fun A _ ↦ ?_
  have hr (ρ : V → Bool) :
      transform (fun s ↦ f s (reverse ρ)) A = -transform (fun s ↦ f s ρ) A := by
    simp only [transform, h₂, neg_mul, sum_neg_distrib, neg_div]
  rw [odd_inversion (fun ρ ↦ transform (fun s ↦ f s ρ) A) hr τ, sum_mul]
  exact sum_congr rfl fun B _ ↦ mul_right_comm _ _ _

/-- Continuity in an arbitrary disorder parameter. -/
theorem continuous_coeff {X : Type*} [TopologicalSpace X]
    (g : X → (V → Bool) → (V → Bool) → ℝ) (hg : ∀ σ τ, Continuous fun J ↦ g J σ τ)
    (A B : Finset V) : Continuous fun J ↦ coeff (g J) A B := by
  unfold coeff transform
  fun_prop

section Event

variable {E : Type*} [Fintype E] [DecidableEq E] (G : Network V E) (k : E → ℝ)
  (η : E → Bool) (o : V) (event : Finset (Finset E))

/-- A signed conditional event probability. For a radius event, take all bond
configurations containing a path from o to the chosen boundary inside the finite network. -/
def signedEvent (σ τ : V → Bool) : ℝ :=
  spin (σ o ^^ τ o) * ∑ A ∈ event, bondMass G k η σ τ A

omit [Fintype V] [DecidableEq V] in
theorem bond_total (σ τ : V → Bool) : ∑ A, bondMass G k η σ τ A = 1 := by
  let p := openProb G k η σ τ
  have ht := Fintype.prod_add p (fun e ↦ 1 - p e)
  have hs : ∏ e, (p e + (1 - p e)) = 1 := by simp
  refine Eq.trans ?_ (ht.symm.trans hs)
  refine sum_congr rfl fun A _ ↦ ?_
  rw [bondMass, prod_ite]
  have h : univ.filter (fun e ↦ e ∉ A) = Aᶜ := by ext; simp
  simp only [h, filter_mem_eq_inter, univ_inter, p]

omit [Fintype V] [DecidableEq V] in
theorem event_probability (hk : ∀ e, 0 ≤ k e) (σ τ : V → Bool) :
    (∑ A ∈ event, bondMass G k η σ τ A) ∈ Set.Icc (0 : ℝ) 1 := by
  have hn (A) : 0 ≤ bondMass G k η σ τ A := by
    refine prod_nonneg fun e _ ↦ ?_
    have h : 0 ≤ openProb G k η σ τ e ∧ openProb G k η σ τ e ≤ 1 :=
      blue_range (hk e) _ _ _
    split
    · exact h.1
    · exact sub_nonneg.mpr h.2
  exact ⟨sum_nonneg (fun A _ ↦ hn A),
    (sum_le_sum_of_subset_of_nonneg (subset_univ event) fun A _ _ ↦ hn A).trans_eq
      (bond_total G k η σ τ)⟩

omit [Fintype V] [DecidableEq V] in
theorem signedEvent_bound (hk : ∀ e, 0 ≤ k e) (σ τ : V → Bool) :
    |signedEvent G k η o event σ τ| ≤ 1 := by
  have hs (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin, Tilt.sign]
  obtain ⟨hl, hu⟩ := event_probability G k η event hk σ τ
  rw [signedEvent, abs_mul, hs, one_mul, abs_of_nonneg hl]
  exact hu

/-- The signed blue observable is odd in each replica even for a general finite bond event. -/
theorem signedEvent_expansion (σ τ : V → Bool) :
    signedEvent G k η o event σ τ = ∑ A ∈ oddSets V, ∑ B ∈ oddSets V,
      coeff (signedEvent G k η o event) A B * character A σ * character B τ := by
  have hx (a b : Bool) : ((!a) ^^ (!b)) = (a ^^ b) := by cases a <;> cases b <;> rfl
  have h₁ (a b : Bool) : spin ((!a) ^^ b) = -spin (a ^^ b) := by
    cases a <;> cases b <;> simp [spin, Tilt.sign]
  have h₂ (a b : Bool) : spin (a ^^ (!b)) = -spin (a ^^ b) := by
    cases a <;> cases b <;> simp [spin, Tilt.sign]
  refine odd_expansion _ (fun s t ↦ ?_) (fun s t ↦ ?_) σ τ
  · simp only [signedEvent, bondMass, openProb, reverse, hx, h₁, neg_mul]
  · simp only [signedEvent, bondMass, openProb, reverse, hx, h₂, neg_mul]

theorem signedEvent_coeff_bound (hk : ∀ e, 0 ≤ k e) (A B : Finset V) :
    |coeff (signedEvent G k η o event) A B| ≤ 1 :=
  coeff_bound _ (signedEvent_bound G k η o event hk) A B

/-- The signed coupling determines the strength and satisfaction sign. -/
def observable (β : ℝ) (J : E → ℝ) :=
  signedEvent G (fun e ↦ β * |J e|) (fun e ↦ decide (J e < 0)) o event

/-- Writing the activation probability using a positive part makes continuity at zero
coupling explicit, even though the coupling sign changes there. -/
theorem blue_eq_posPart (β j : ℝ) (a b : Bool) :
    blue (β * |j|) (decide (j < 0)) a b =
      if a = b then 1 - Real.exp (-4 * (β * max (spin a * j) 0)) else 0 := by
  rcases lt_or_ge j 0 with hj | hj
  · cases a <;> cases b <;>
      simp [blue, spin, Tilt.sign, hj, abs_of_neg hj, max_eq_right hj.le,
        max_eq_left (neg_nonneg.mpr hj.le)]
  · cases a <;> cases b <;>
      simp [blue, spin, Tilt.sign, not_lt.mpr hj, abs_of_nonneg hj, max_eq_left hj,
        max_eq_right (neg_nonpos.mpr hj)]

omit [Fintype V] [DecidableEq V] in
theorem continuous_observable (β : ℝ) (σ τ : V → Bool) :
    Continuous fun J ↦ observable G o event β J σ τ := by
  unfold observable signedEvent
  refine continuous_const.mul (continuous_finsetSum _ fun A _ ↦ ?_)
  unfold bondMass
  refine continuous_finsetProd _ fun e _ ↦ ?_
  have he : Continuous fun J : E → ℝ ↦
      openProb G (fun i ↦ β * |J i|) (fun i ↦ decide (J i < 0)) σ τ e := by
    unfold openProb
    simp only [blue_eq_posPart]
    split <;> fun_prop
  by_cases h : e ∈ A
  · simpa only [ite_eq_left h] using he
  · simp only [ite_eq_right h]
    exact continuous_const.sub he

/-- For every positive-temperature real disorder law the coefficients of the
conditional signed arm observable are continuous and uniformly bounded by one. -/
theorem observable_coeff {β : ℝ} (hβ : 0 ≤ β) (A B : Finset V) :
    Continuous (fun J ↦ coeff (observable G o event β J) A B) ∧
    ∀ J, |coeff (observable G o event β J) A B| ≤ 1 :=
  ⟨continuous_coeff _ (continuous_observable G o event β) A B, fun J ↦
    signedEvent_coeff_bound G _ _ o event (fun e ↦ mul_nonneg hβ (abs_nonneg (J e))) A B⟩

/-- Enumerate the odd pairs once for the whole disorder family. This form matches the
finite summation index in the radius expansion used for the reverse implication. -/
theorem finite_expansion {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (n : ℕ) (A B : Fin n → Finset V) (c : Fin n → (E → ℝ) → ℝ),
      (∀ i, Odd (A i).card ∧ Odd (B i).card) ∧
      (∀ i, Continuous (c i) ∧ ∀ J, |c i J| ≤ 1) ∧
      ∀ J σ τ, observable G o event β J σ τ =
        ∑ i, c i J * character (A i) σ * character (B i) τ := by
  let X := ↥(oddSets V) × ↥(oddSets V)
  let e := (Fintype.equivFin X).symm
  let a := fun i ↦ (e i).1.val
  let b := fun i ↦ (e i).2.val
  refine ⟨Fintype.card X, a, b, fun i J ↦ coeff (observable G o event β J) (a i) (b i),
    fun i ↦ ⟨(mem_filter.mp (e i).1.prop).2, (mem_filter.mp (e i).2.prop).2⟩,
    fun i ↦ observable_coeff G o event hβ (a i) (b i), ?_⟩
  intro J σ τ
  let g := fun A B ↦ coeff (observable G o event β J) A B * character A σ * character B τ
  have ht := e.sum_comp (fun p : X ↦ g p.1.val p.2.val)
  refine Eq.trans ?_ ht.symm
  rw [Fintype.sum_prod_type]
  simp_rw [sum_coe_sort]
  rw [sum_coe_sort (oddSets V) (fun A ↦ ∑ B ∈ oddSets V, g A B)]
  exact signedEvent_expansion G (fun i ↦ β * |J i|) (fun i ↦ decide (J i < 0)) o event σ τ

/-- The signed indicator minus its conditional mean over blue activation coins. -/
def residual (σ τ : V → Bool) (A : Finset E) : ℝ :=
  (if A ∈ event then spin (σ o ^^ τ o) else 0) - signedEvent G k η o event σ τ

omit [Fintype V] [DecidableEq V] in
theorem residual_bound (hk : ∀ e, 0 ≤ k e) (σ τ : V → Bool) (A : Finset E) :
    |residual G k η o event σ τ A| ≤ 1 := by
  obtain ⟨hl, hu⟩ := event_probability G k η event hk σ τ
  unfold residual signedEvent
  split <;> cases h : σ o ^^ τ o <;> simp only [spin, Tilt.sign, Bool.false_eq_true,
    ite_true, ite_false, one_mul, neg_one_mul, abs_le] <;> constructor <;> linarith

omit [Fintype V] [DecidableEq V] in
theorem residual_centered (σ τ : V → Bool) :
    ∑ A, bondMass G k η σ τ A * residual G k η o event σ τ A = 0 := by
  simp only [residual, mul_sub, sum_sub_distrib, ← sum_mul, bond_total, one_mul,
    mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter, signedEvent]
  ring

omit [Fintype V] [DecidableEq V] in
/-- After conditioning on spins and disorder, an observable using an independent
block of coins has zero product moment with the centered residual. -/
theorem residual_orthogonal (σ τ : V → Bool) {X : Type*} [Fintype X] (w f : X → ℝ) :
    ∑ x, ∑ A, (w x * bondMass G k η σ τ A) * (f x * residual G k η o event σ τ A) = 0 := by
  refine sum_eq_zero fun x _ ↦ ?_
  simp_rw [mul_mul_mul_comm (w x) _ (f x), ← mul_sum, residual_centered, mul_zero]

/-- The unaveraged signed indicator splits into bounded activation noise and a finite
sum of odd-odd spin terms. The number and supports of terms are independent of J. -/
theorem event_decomposition {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (n : ℕ) (A B : Fin n → Finset V) (c : Fin n → (E → ℝ) → ℝ),
      (∀ i, Odd (A i).card ∧ Odd (B i).card) ∧
      (∀ i, Continuous (c i) ∧ ∀ J, |c i J| ≤ 1) ∧
      ∀ (J : E → ℝ) (σ τ : V → Bool) (F : Finset E),
        let r := residual G (fun e ↦ β * |J e|) (fun e ↦ decide (J e < 0)) o event σ τ F
        |r| ≤ 1 ∧ (if F ∈ event then spin (σ o ^^ τ o) else 0) =
          r + ∑ i, c i J * character (A i) σ * character (B i) τ := by
  obtain ⟨n, A, B, c, ho, hc, he⟩ := finite_expansion G o event hβ
  refine ⟨n, A, B, c, ho, hc, fun J σ τ F ↦ ⟨?_, ?_⟩⟩
  · exact residual_bound G _ _ o event (fun e ↦ mul_nonneg hβ (abs_nonneg (J e))) σ τ F
  · rw [← he]
    exact (sub_add_cancel _ _).symm

end Event

end StatMech.CMR.Walsh
