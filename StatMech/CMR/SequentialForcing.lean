module

public import StatMech.Potts.HistoryComparison
public import StatMech.Potts.ResponseTree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Sequential forcing in a finite binary law

A configuration is its set of plus sites. Two densities use the same list of queries and
the same original conditional probabilities. Multiplying them forces the union of their
pins and leaves an inverse probability at each common pin. Comparison along the three
ordered pairs of answers then bounds the product moment by the second moment on the
intersection.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.CMR.SequentialForcing
open Reveal

variable {E : Type*} {H K : Finset E → Prop} {i : E} {l : List E}

/-- Every answer pattern on the remaining list is compatible with this history. -/
private def Free (l : List E) (H : Finset E → Prop) : Prop :=
  ∀ X : Finset E, ∃ Y, H Y ∧ ∀ i ∈ l, i ∈ Y ↔ i ∈ X

private theorem free_root (l : List E) : Free l (fun _ ↦ True) :=
  fun X ↦ ⟨X, trivial, fun _ _ ↦ Iff.rfl⟩

variable [DecidableEq E]

private theorem Free.plus (h : Free (i :: l) H) (hi : i ∉ l) :
    Free l (fun X ↦ H X ∧ i ∈ X) := by
  intro X
  obtain ⟨Y, hY, he⟩ := h (insert i X)
  refine ⟨Y, ⟨hY, (he i (by simp)).2 (mem_insert_self _ _)⟩, fun j hj ↦ ?_⟩
  have hji : j ≠ i := fun hji ↦ hi (hji ▸ hj)
  simpa [hji] using he j (List.mem_cons_of_mem i hj)

private theorem Free.minus (h : Free (i :: l) H) (hi : i ∉ l) :
    Free l (fun X ↦ H X ∧ i ∉ X) := by
  intro X
  obtain ⟨Y, hY, he⟩ := h (X.erase i)
  refine ⟨Y, ⟨hY, fun hy ↦ notMem_erase _ _ ((he i (by simp)).1 hy)⟩, fun j hj ↦ ?_⟩
  have hji : j ≠ i := fun hji ↦ hi (hji ▸ hj)
  simpa [hji] using he j (List.mem_cons_of_mem i hj)

variable [Fintype E] {μ : Weight (Finset E)}

omit [DecidableEq E] in
private theorem pos_of_mem (hμ : ∀ X, 0 < μ.mass X) {X : Finset E} (hx : H X) :
    0 < event μ H := by
  rw [event_sum]
  apply sum_pos'
  · intro Y _
    split
    · exact μ.prob_nonneg Y
    exact le_rfl
  refine ⟨X, mem_univ _, ?_⟩
  rw [ite_eq_left hx, Weight.prob]
  exact mul_pos (inv_pos.mpr μ.total_pos) (hμ X)

omit [DecidableEq E] in
private theorem Free.pos (h : Free l H) (hμ : ∀ X, 0 < μ.mass X) : 0 < event μ H := by
  obtain ⟨_, hx, _⟩ := h ∅
  exact pos_of_mem hμ hx

private theorem Free.open_pos (h : Free (i :: l) H) (hi : i ∉ l)
    (hμ : ∀ X, 0 < μ.mass X) : 0 < Reveal.openProb μ H i :=
  div_pos ((h.plus hi).pos hμ) (h.pos hμ)

/-- The actual conditional kernels increase for ordered pasts along this order.
The three continuations correspond to the three coordinatewise ordered pairs of bits. -/
def OrderedKernels (μ : Weight (Finset E)) :
    List E → (Finset E → Prop) → (Finset E → Prop) → Prop
  | [], _, _ => True
  | i :: l, H, K =>
    Reveal.openProb μ H i ≤ Reveal.openProb μ K i ∧
    OrderedKernels μ l (fun X ↦ H X ∧ i ∈ X) (fun X ↦ K X ∧ i ∈ X) ∧
    OrderedKernels μ l (fun X ↦ H X ∧ i ∉ X) (fun X ↦ K X ∧ i ∈ X) ∧
    OrderedKernels μ l (fun X ↦ H X ∧ i ∉ X) (fun X ↦ K X ∧ i ∉ X)

private theorem ordered_of_holley (hμ : ∀ X, 0 < μ.mass X) (h : Holley μ μ)
    (hl : l.Nodup) (hH : Free l H) (hK : Free l K) (ho : OrderedHistories H K) :
    OrderedKernels μ l H K := by
  induction l generalizing H K with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have he := (h.under ho (hH.pos hμ) (hK.pos hμ)).open_le i
    rw [condition_event, condition_event] at he
    exact ⟨he, ih ht (hH.plus hi) (hK.plus hi) (ho.open_open i),
      ih ht (hH.minus hi) (hK.plus hi) (ho.closed_open i),
      ih ht (hH.minus hi) (hK.minus hi) (ho.closed_closed i)⟩

/-- A positive log-supermodular law has increasing kernels for every site order. -/
theorem orderedKernels_of_holley (hμ : ∀ X, 0 < μ.mass X) (hl : l.Nodup) (h : Holley μ μ) :
    OrderedKernels μ l (fun _ ↦ True) (fun _ ↦ True) :=
  ordered_of_holley hμ h hl (free_root l) (free_root l) OrderedHistories.root

variable (μ)

/-- Conditional density of forcing the remaining pins in `A` to plus. The denominator at
each pin conditions on all earlier answers, including those at unpinned sites. -/
def densityFrom (A : Finset E) : List E → (Finset E → Prop) → Finset E → ℝ
  | [], _, _ => 1
  | i :: l, H, X =>
    if i ∈ X then
      (if i ∈ A then (Reveal.openProb μ H i)⁻¹ else 1) *
        densityFrom A l (fun Y ↦ H Y ∧ i ∈ Y) X
    else (if i ∈ A then 0 else 1) * densityFrom A l (fun Y ↦ H Y ∧ i ∉ Y) X

/-- Sequential forcing density for the pins of `A` queried by `l`. -/
def density (l : List E) (A : Finset E) : Finset E → ℝ :=
  densityFrom μ A l (fun _ ↦ True)

/-- Force `U` and charge the reciprocal of the original plus probability on `I`.
For the product moment these are the union and the intersection, respectively. -/
def cost (U I : Finset E) : List E → (Finset E → Prop) → ℝ
  | [], _ => 1
  | i :: l, H =>
    let q := Reveal.openProb μ H i
    let p := if i ∈ U then 1 else q
    (if i ∈ I then q⁻¹ else 1) *
      (p * cost U I l (fun X ↦ H X ∧ i ∈ X) +
       (1 - p) * cost U I l (fun X ↦ H X ∧ i ∉ X))

variable {μ}

private theorem cost_step (A B : Finset E) (hq : 0 < Reveal.openProb μ H i) (l : List E) :
    let q := Reveal.openProb μ H i
    cost μ (A ∪ B) (A ∩ B) (i :: l) H =
      q * ((if i ∈ A then q⁻¹ else 1) * (if i ∈ B then q⁻¹ else 1)) *
        cost μ (A ∪ B) (A ∩ B) l (fun X ↦ H X ∧ i ∈ X) +
      (1 - q) * ((if i ∈ A then 0 else 1) * (if i ∈ B then 0 else 1)) *
        cost μ (A ∪ B) (A ∩ B) l (fun X ↦ H X ∧ i ∉ X) := by
  rw [cost]
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [ha, hb, ← mul_assoc, mul_inv_cancel₀ hq.ne']

private theorem sum_mul_eq_cost (hμ : ∀ X, 0 < μ.mass X) (hl : l.Nodup)
    (hH : Free l H) (A B : Finset E) :
    (∑ X, if H X then μ.prob X * (densityFrom μ A l H X * densityFrom μ B l H X)
      else 0) = event μ H * cost μ (A ∪ B) (A ∩ B) l H := by
  induction l generalizing H with
  | nil => simp [densityFrom, cost, event_sum]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    rw [cost_step A B (hH.open_pos hi hμ), mul_add, ← mul_assoc, ← mul_assoc,
      mass_mul_openProb, ← mul_assoc (event μ H), ← mul_assoc (event μ H),
      mass_mul_compl_openProb, mul_right_comm (event μ _) _ (cost μ _ _ _ _),
      mul_right_comm (event μ _) _ (cost μ _ _ _ _),
      ← ih ht (hH.plus hi), ← ih ht (hH.minus hi), sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun X _ ↦ ?_
    by_cases hx : H X
    · by_cases hix : i ∈ X <;> simp [densityFrom, hx, hix, mul_assoc, mul_left_comm, mul_comm]
    simp [hx]

/-- The product under the original finite weight equals the expected cost under the
sampler forcing the union. This identity requires no monotonicity. -/
theorem expect_mul_eq_cost (hμ : ∀ X, 0 < μ.mass X) (hl : l.Nodup) (A B : Finset E) :
    μ.expect (fun X ↦ density μ l A X * density μ l B X) =
      cost μ (A ∪ B) (A ∩ B) l (fun _ ↦ True) := by
  simpa [density, event, Weight.expect_prob, μ.sum_prob] using
    sum_mul_eq_cost hμ hl (free_root l) A B

private theorem cost_empty (μ : Weight (Finset E)) (U : Finset E) (l : List E)
    (H : Finset E → Prop) : cost μ U ∅ l H = 1 := by
  induction l generalizing H with
  | nil => rfl
  | cons i l ih => simp [cost, ih]

/-- Disjoint pin sets have product moment exactly one, even for a dependent law. -/
theorem expect_mul_of_disjoint (hμ : ∀ X, 0 < μ.mass X) (hl : l.Nodup) {A B : Finset E}
    (hd : Disjoint A B) : μ.expect (fun X ↦ density μ l A X * density μ l B X) = 1 := by
  rw [expect_mul_eq_cost hμ hl, disjoint_iff_inter_eq_empty.mp hd, cost_empty]

@[simp] theorem density_empty (μ : Weight (Finset E)) (l : List E) (X : Finset E) :
    density μ l ∅ X = 1 := by
  suffices ∀ H, densityFrom μ ∅ l H X = 1 from this _
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih => simp [densityFrom, ih]

/-- Sequential forcing has mean one for any positive finite law. -/
theorem expect_density (hμ : ∀ X, 0 < μ.mass X) (hl : l.Nodup) (A : Finset E) :
    μ.expect (density μ l A) = 1 := by
  simpa using expect_mul_of_disjoint hμ hl (disjoint_empty_right (s := A))

private theorem forced_nonneg (μ : Weight (Finset E)) (U : Finset E) (H : Finset E → Prop)
    (i : E) : 0 ≤ if i ∈ U then 1 else Reveal.openProb μ H i := by
  split
  · exact zero_le_one
  exact openProb_nonneg μ H i

private theorem forced_le_one (μ : Weight (Finset E)) (U : Finset E) (H : Finset E → Prop)
    (i : E) : (if i ∈ U then 1 else Reveal.openProb μ H i) ≤ 1 := by
  split
  · exact le_rfl
  exact openProb_le_one μ H i

private theorem charge_nonneg (μ : Weight (Finset E)) (I : Finset E) (H : Finset E → Prop)
    (i : E) : 0 ≤ if i ∈ I then (Reveal.openProb μ H i)⁻¹ else 1 := by
  split
  · exact inv_nonneg.mpr (openProb_nonneg μ H i)
  exact zero_le_one

theorem cost_nonneg (μ : Weight (Finset E)) (U I : Finset E) (l : List E)
    (H : Finset E → Prop) : 0 ≤ cost μ U I l H := by
  induction l generalizing H with
  | nil => exact zero_le_one
  | cons i l ih =>
    exact mul_nonneg (charge_nonneg μ I H i)
      (add_nonneg (mul_nonneg (forced_nonneg μ U H i) (ih _))
        (mul_nonneg (sub_nonneg.mpr (forced_le_one μ U H i)) (ih _)))

/-- Split a unit of mass among the three ordered pairs of bits. -/
private theorem mix_le {q p a b c d : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1)
    (hac : a ≤ c) (had : a ≤ d) (hbd : b ≤ d) :
    p * a + (1 - p) * b ≤ q * c + (1 - q) * d := by
  have hoo := mul_le_mul_of_nonneg_left hac hq
  have hco := mul_le_mul_of_nonneg_left had (sub_nonneg.mpr hqp)
  have hcc := mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hp)
  linear_combination hoo + hco + hcc

private theorem cost_anti (hμ : ∀ X, 0 < μ.mass X) (hl : l.Nodup)
    (hH : Free l H) (ho : OrderedKernels μ l H K) {U V I : Finset E} (hVU : V ⊆ U) :
    cost μ U I l K ≤ cost μ V I l H := by
  induction l generalizing H K with
  | nil => exact le_rfl
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    obtain ⟨hqp, hoo, hco, hcc⟩ := ho
    rw [cost, cost]
    apply mul_le_mul
    · by_cases h : i ∈ I
      · simpa only [h, ↓reduceIte] using inv_anti₀ (hH.open_pos hi hμ) hqp
      simp [h]
    · refine mix_le (forced_nonneg μ V H i) ?_ (forced_le_one μ U K i) ?_ ?_ ?_
      · by_cases hv : i ∈ V
        · simp [hv, hVU hv]
        rw [ite_eq_right hv]
        split
        · exact openProb_le_one μ H i
        exact hqp
      · exact ih ht (hH.plus hi) hoo
      · exact ih ht (hH.minus hi) hco
      · exact ih ht (hH.minus hi) hcc
    · exact add_nonneg (mul_nonneg (forced_nonneg μ U K i) (cost_nonneg μ U I l _))
        (mul_nonneg (sub_nonneg.mpr (forced_le_one μ U K i)) (cost_nonneg μ U I l _))
    exact charge_nonneg μ I H i

/-- Increasing conditional probabilities along the chosen order suffice. -/
theorem expect_mul_le_inter_sq_of_ordered (hμ : ∀ X, 0 < μ.mass X) (hl : l.Nodup)
    (ho : OrderedKernels μ l (fun _ ↦ True) (fun _ ↦ True)) (A B : Finset E) :
    μ.expect (fun X ↦ density μ l A X * density μ l B X) ≤
      μ.expect (fun X ↦ density μ l (A ∩ B) X ^ 2) := by
  simp only [sq, expect_mul_eq_cost hμ hl, union_idempotent, inter_self]
  exact cost_anti hμ hl (free_root l) ho (inter_subset_left.trans subset_union_left)

/-- In a positive log-supermodular law, the cost of two sequential tests is bounded by
the second moment for their common pins, in the same order. -/
theorem expect_mul_le_inter_sq (hμ : ∀ X, 0 < μ.mass X) (hl : l.Nodup) (h : Holley μ μ)
    (A B : Finset E) :
    μ.expect (fun X ↦ density μ l A X * density μ l B X) ≤
      μ.expect (fun X ↦ density μ l (A ∩ B) X ^ 2) :=
  expect_mul_le_inter_sq_of_ordered hμ hl (orderedKernels_of_holley hμ hl h) A B

/-! ## The forced law and conditioning on the pins -/

theorem density_nonneg (μ : Weight (Finset E)) (l : List E) (A X : Finset E) :
    0 ≤ density μ l A X := by
  suffices ∀ H, 0 ≤ densityFrom μ A l H X from this _
  induction l with
  | nil => exact fun _ ↦ zero_le_one
  | cons i l ih =>
    intro H
    rw [densityFrom]
    split
    · exact mul_nonneg (charge_nonneg μ A H i) (ih _)
    exact mul_nonneg (by split <;> simp) (ih _)

/-- If all pins are queried, the density is supported on the all-plus pin event. -/
theorem density_eq_zero (μ : Weight (Finset E)) {A X : Finset E} (hA : ∀ i ∈ A, i ∈ l)
    (hx : ¬ A ⊆ X) : density μ l A X = 0 := by
  obtain ⟨j, hj, hjx⟩ := not_subset.mp hx
  have hjl := hA j hj
  clear hA
  suffices ∀ H, densityFrom μ A l H X = 0 from this _
  induction l with
  | nil => simp at hjl
  | cons i l ih =>
    rcases List.mem_cons.mp hjl with rfl | h
    · simp [densityFrom, hj, hjx]
    simp [densityFrom, ih h]

/-- Product of the two densities, pointwise and before integrating. -/
theorem density_mul_density (μ : Weight (Finset E)) (l : List E) (A B X : Finset E) :
    density μ l A X * density μ l B X =
      density μ l (A ∪ B) X * density μ l (A ∩ B) X := by
  suffices ∀ H, densityFrom μ A l H X * densityFrom μ B l H X =
      densityFrom μ (A ∪ B) l H X * densityFrom μ (A ∩ B) l H X from this _
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih =>
    intro H
    by_cases hx : i ∈ X <;>
      simp only [densityFrom, hx, ↓reduceIte] <;>
      rw [mul_mul_mul_comm, ih, mul_mul_mul_comm _ (densityFrom μ (A ∪ B) l _ X)] <;>
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb]

variable (hμ : ∀ X, 0 < μ.mass X) (hl : l.Nodup)

/-- Sequentially forced law `P_A`, as a probability weight on the same configurations. -/
def law (A : Finset E) : Weight (Finset E) where
  mass X := μ.prob X * density μ l A X
  nonneg X := mul_nonneg (μ.prob_nonneg X) (density_nonneg μ l A X)
  pos := by rw [← μ.expect_prob, expect_density hμ hl]; exact zero_lt_one

theorem law_prob (A X : Finset E) :
    (law hμ hl A).prob X = μ.prob X * density μ l A X := by
  have ht : (law hμ hl A).total = 1 := by
    simpa only [law, Weight.total, Weight.expect_prob] using expect_density hμ hl A
  rw [Weight.prob, ht, inv_one, one_mul]
  rfl

theorem law_expect (A : Finset E) (f : Finset E → ℝ) :
    (law hμ hl A).expect f = μ.expect (fun X ↦ density μ l A X * f X) := by
  simp only [Weight.expect_prob, law_prob, mul_assoc]

/-- Probability of following the answers of `X` from history `H`. A pin forces plus.
Every other query samples from the original law given the answers so far. -/
def pathProb (μ : Weight (Finset E)) (A X : Finset E) : List E → (Finset E → Prop) → ℝ
  | [], _ => 1
  | i :: l, H =>
    let p := if i ∈ A then 1 else Reveal.openProb μ H i
    if i ∈ X then p * pathProb μ A X l (fun Y ↦ H Y ∧ i ∈ Y)
    else (1 - p) * pathProb μ A X l (fun Y ↦ H Y ∧ i ∉ Y)

include hμ hl in
private theorem pathProb_eq (A X : Finset E) (hH : Free l H) (hx : H X)
    (hd : ∀ Y, H Y → (∀ j ∈ l, j ∈ Y ↔ j ∈ X) → Y = X) :
    event μ H * pathProb μ A X l H = μ.prob X * densityFrom μ A l H X := by
  induction l generalizing H with
  | nil =>
    simp only [pathProb, densityFrom, mul_one, event_sum]
    rw [sum_eq_single_of_mem X (mem_univ _), ite_eq_left hx]
    intro Y _ hne
    exact ite_eq_right (fun hy ↦ hne (hd Y hy (by simp)))
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    by_cases hix : i ∈ X
    · have ho := ih ht (hH.plus hi) ⟨hx, hix⟩ (by
        rintro Y ⟨hy, hiy⟩ he
        exact hd Y hy (by simpa [hix, hiy] using he))
      rw [← mass_mul_openProb, mul_assoc] at ho
      by_cases ha : i ∈ A
      · apply mul_left_cancel₀ (hH.open_pos hi hμ).ne'
        simp only [pathProb, densityFrom, ha, hix, ↓reduceIte, one_mul]
        rw [mul_left_comm, ho, mul_left_comm, mul_inv_cancel_left₀ (hH.open_pos hi hμ).ne']
      simpa only [pathProb, densityFrom, ha, hix, ↓reduceIte, one_mul] using ho
    have hc := ih ht (hH.minus hi) ⟨hx, hix⟩ (by
      rintro Y ⟨hy, hiy⟩ he
      exact hd Y hy (by simpa [hix, hiy] using he))
    rw [← mass_mul_compl_openProb, mul_assoc] at hc
    by_cases ha : i ∈ A
    · simp [pathProb, densityFrom, ha, hix]
    simpa only [pathProb, densityFrom, ha, hix, ↓reduceIte, one_mul] using hc

/-- On a complete order the density construction gives exactly the sequential sampler. -/
theorem law_prob_eq_pathProb (hall : ∀ i, i ∈ l) (A X : Finset E) :
    (law hμ hl A).prob X = pathProb μ A X l (fun _ ↦ True) := by
  rw [law_prob]
  have hp := pathProb_eq hμ hl A X (free_root l) trivial
    (fun _ _ he ↦ Finset.ext fun i ↦ he i (hall i))
  simpa [density, event] using hp.symm

theorem expect_mul_eq_law (A B : Finset E) :
    μ.expect (fun X ↦ density μ l A X * density μ l B X) =
      (law hμ hl (A ∪ B)).expect (density μ l (A ∩ B)) := by
  rw [law_expect]
  exact congrArg μ.expect (funext (density_mul_density μ l A B))

/-- Once the test pins are forced, forcing any additional sites can only decrease the
expected test density. This compares samplers without assuming the density is globally
decreasing. -/
theorem law_expect_density_anti (ho : OrderedKernels μ l (fun _ ↦ True) (fun _ ↦ True))
    {U V I : Finset E} (hIV : I ⊆ V) (hVU : V ⊆ U) :
    (law hμ hl U).expect (density μ l I) ≤ (law hμ hl V).expect (density μ l I) := by
  rw [law_expect, law_expect, expect_mul_eq_cost hμ hl, expect_mul_eq_cost hμ hl,
    union_eq_left.mpr (hIV.trans hVU), inter_eq_right.mpr (hIV.trans hVU),
    union_eq_left.mpr hIV, inter_eq_right.mpr hIV]
  exact cost_anti hμ hl (free_root l) ho hVU

omit [DecidableEq E] in
include hμ in
theorem pins_pos (A : Finset E) : 0 < event μ (fun X ↦ A ⊆ X) :=
  pos_of_mem hμ (X := A) (Finset.Subset.refl A)

/-- The reference law `R_A` conditions the original law on all pins being plus. -/
def pinned (A : Finset E) : Weight (Finset E) :=
  condition μ (fun X ↦ A ⊆ X) (pins_pos hμ A)

/-- Exact second-moment identity with the finite likelihood ratio `dP_A / dR_A`.
The ratio is zero off the support of both laws. -/
theorem expect_sq_eq_pinned (A : Finset E) (hA : ∀ i ∈ A, i ∈ l) :
    μ.expect (fun X ↦ density μ l A X ^ 2) =
      (event μ (fun X ↦ A ⊆ X))⁻¹ *
        (pinned hμ A).expect (fun X ↦ ((law hμ hl A).prob X / (pinned hμ A).prob X) ^ 2) := by
  have ht : (pinned hμ A).total = event μ (fun X ↦ A ⊆ X) := (event_sum μ _).symm
  rw [Weight.expect_prob, Weight.expect_prob, mul_sum]
  refine sum_congr rfl fun X _ ↦ ?_
  have hr : (pinned hμ A).prob X =
      (event μ (fun X ↦ A ⊆ X))⁻¹ * (if A ⊆ X then μ.prob X else 0) := by
    rw [Weight.prob, ht]
    by_cases hx : A ⊆ X <;> simp [pinned, condition, hx]
  rw [law_prob, hr]
  by_cases hx : A ⊆ X
  · have he := pins_pos hμ A
    have hp : 0 < μ.prob X := mul_pos (inv_pos.mpr μ.total_pos) (hμ X)
    simp only [hx, ↓reduceIte]
    field_simp
  simp [density_eq_zero μ hA hx, hx]

end StatMech.CMR.SequentialForcing
