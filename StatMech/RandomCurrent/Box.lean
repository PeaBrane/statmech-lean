module

public import StatMech.RandomCurrent.Spin

/-! The three-dimensional cubic Ising box, with one edge slot per vertex and positive
direction. An outward slot stays put, so its spin factor is constant. The field counts
both signs of missing nearest neighbors and implements plus boundary conditions. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Box

abbrev Vertex (n : ℕ) := Fin 3 → Fin n
abbrev Edge (n : ℕ) := Fin 3 × Vertex n

variable {n : ℕ}

def step (i : Fin 3) (x : Vertex n) (j : Fin 3) : Fin n :=
  if j = i then if h : (x i).val + 1 < n then ⟨(x i).val + 1, h⟩ else x i else x j

def graph (n : ℕ) : Network (Vertex n) (Edge n) where
  src := Prod.snd
  dst := fun e ↦ step e.1 e.2

def fullGraph (n : ℕ) := ghostNetwork (graph n)

def interior (n : ℕ) : Finset (Edge n ⊕ Vertex n) := univ.map .inl

def missing (x : Vertex n) : ℕ :=
  ∑ i, ((if (x i).val = 0 then 1 else 0) + (if (x i).val + 1 = n then 1 else 0))

def coupling (n : ℕ) (β : ℝ) : Edge n → ℝ := fun _ ↦ β

def field (n : ℕ) (β : ℝ) (x : Vertex n) : ℝ := β * missing x

def fullCoupling (n : ℕ) (β : ℝ) := ghostCoupling (coupling n β) (field n β)

@[simp] theorem card_vertex (n : ℕ) : Fintype.card (Vertex n) = n ^ 3 := by
  simp [Vertex]

@[simp] theorem card_edge (n : ℕ) : Fintype.card (Edge n) = 3 * n ^ 3 := by
  change Fintype.card (Fin 3 × Vertex n) = _
  rw [Fintype.card_prod, Fintype.card_fin, card_vertex]

@[simp] theorem card_interior (n : ℕ) : #(interior n) = 3 * n ^ 3 := by
  rw [interior, card_map, card_univ, card_edge]

@[simp] theorem inl_mem_interior (e : Edge n) : Sum.inl e ∈ interior n := by
  simp [interior, mem_map]

@[simp] theorem inr_notMem_interior (x : Vertex n) : Sum.inr x ∉ interior n := by
  simp [interior, mem_map]

@[simp] theorem step_of_ne {i j : Fin 3} (x : Vertex n) (h : j ≠ i) :
    step i x j = x j := by simp [step, h]

theorem step_of_lt {i : Fin 3} {x : Vertex n} (h : (x i).val + 1 < n) :
    (step i x i).val = (x i).val + 1 := by simp [step, h]

theorem step_of_ge {i : Fin 3} {x : Vertex n} (h : n ≤ (x i).val + 1) :
    step i x = x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [step, Nat.not_lt.mpr h]
  · exact step_of_ne x hj

theorem fullCoupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (e : Edge n ⊕ Vertex n) :
    0 ≤ fullCoupling n β e := by
  cases e with
  | inl e => exact hβ
  | inr v => exact mul_nonneg hβ (Nat.cast_nonneg _)

theorem fullCoupling_interior (β : ℝ) {e : Edge n ⊕ Vertex n} (he : e ∈ interior n) :
    fullCoupling n β e = β := by
  cases e with
  | inl => rfl
  | inr x => exact False.elim (inr_notMem_interior x he)

def slice (n : ℕ) (i : Fin 3) (k : ℕ) : Finset (Vertex n) :=
  univ.filter fun x ↦ (x i).val = k

def boundary (n : ℕ) : Finset (Vertex n) :=
  univ.biUnion fun i ↦ slice n i 0 ∪ slice n i (n - 1)

theorem mem_boundary {x : Vertex n} :
    x ∈ boundary n ↔ ∃ i, (x i).val = 0 ∨ (x i).val + 1 = n := by
  simp only [boundary, mem_biUnion, mem_univ, true_and, mem_union, slice, mem_filter]
  apply exists_congr
  intro i
  have := (x i).isLt
  omega

theorem card_slice_le (n : ℕ) (i : Fin 3) (k : ℕ) : #(slice n i k) ≤ n ^ 2 := by
  by_cases hk : k < n
  · have h := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin n)) i
      (mem_univ (⟨k, hk⟩ : Fin n))
    simpa [slice, Vertex, Fin.ext_iff] using h.le
  · have h : slice n i k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hk ((mem_filter.mp hx).2 ▸ (x i).isLt)
    simp [h]

theorem card_boundary_le (n : ℕ) : #(boundary n) ≤ 6 * n ^ 2 := by
  unfold boundary
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, (n ^ 2 + n ^ 2) :=
      sum_le_sum fun i _ ↦ (card_union_le _ _).trans
        (Nat.add_le_add (card_slice_le n i 0) (card_slice_le n i (n - 1)))
    _ = _ := by simp [← two_mul, ← mul_assoc]

theorem field_eq_zero_of_notMem {x : Vertex n} (hx : x ∉ boundary n) (β : ℝ) :
    field n β x = 0 := by
  have hmiss : missing x = 0 := by
    apply sum_eq_zero
    intro i _
    have h : ¬ ((x i).val = 0 ∨ (x i).val + 1 = n) := fun hi ↦ hx (mem_boundary.mpr ⟨i, hi⟩)
    simp [(not_or.mp h).1, (not_or.mp h).2]
  simp [field, hmiss]

theorem card_field_support_le (n : ℕ) (β : ℝ) :
    #{x : Vertex n | field n β x ≠ 0} ≤ 6 * n ^ 2 := by
  refine (card_le_card ?_).trans (card_boundary_le n)
  intro x hx
  exact by_contra fun h ↦ (mem_filter.mp hx).2 (field_eq_zero_of_notMem h β)

def free (β : ℝ) (x y : Vertex n) : ℝ :=
  corr (graph n) (coupling n β) (pair x y)

def plus (β : ℝ) (x y : Vertex n) : ℝ :=
  corr (fullGraph n) (fullCoupling n β) (pair (some x) (some y))

def magnetization (β : ℝ) (x : Vertex n) : ℝ :=
  corr (fullGraph n) (fullCoupling n β) (pair (some x) none)

theorem corr_mask_eq_free (β : ℝ) (x y : Vertex n) :
    corr (fullGraph n) (mask (interior n) (fullCoupling n β)) (pair (some x) (some y)) =
      free β x y :=
  corr_mask_ghost_pair (graph n) (coupling n β) (field n β) x y

/-! ### Comparison with the nearest-neighbor Boltzmann weight -/

/-- Only genuine nearest-neighbor bonds contribute to the interaction. -/
def nearestWeight (β : ℝ) (h : Vertex n → ℝ) (σ : Vertex n → Bit) : ℝ :=
  Real.exp ((∑ e : Edge n with (e.2 e.1).val + 1 < n,
    β * (spin (σ e.2) * spin (σ (step e.1 e.2)))) + ∑ v, h v * spin (σ v))

def expectation (β : ℝ) (h : Vertex n → ℝ) (f : (Vertex n → Bit) → ℝ) : ℝ :=
  (∑ σ, f σ * nearestWeight β h σ) / ∑ σ, nearestWeight β h σ

/-- All outward slots together multiply the weight by a spin-independent factor. -/
theorem fieldWeight_eq (β : ℝ) (h : Vertex n → ℝ) (σ : Vertex n → Bit) :
    fieldWeight (graph n) (coupling n β) h σ =
      Real.exp (∑ e : Edge n with ¬ (e.2 e.1).val + 1 < n, β) * nearestWeight β h σ := by
  let p := fun e : Edge n ↦ (e.2 e.1).val + 1 < n
  let f := fun e : Edge n ↦ β * (spin (σ e.2) * spin (σ (step e.1 e.2)))
  have hs : (∑ e with ¬ p e, f e) = ∑ e : Edge n with ¬ p e, β := by
    refine sum_congr rfl fun e he ↦ ?_
    have hstep : step e.1 e.2 = e.2 := step_of_ge (le_of_not_gt (mem_filter.mp he).2)
    simp [f, hstep]
  change Real.exp (∑ e, f e) * _ = Real.exp (∑ e with ¬ p e, β) * _
  rw [← sum_filter_not_add_sum_filter univ p f, hs, Real.exp_add, mul_assoc, nearestWeight,
    Real.exp_add]

theorem expectation_eq_field (β : ℝ) (h : Vertex n → ℝ) (f : (Vertex n → Bit) → ℝ) :
    expectation β h f =
      (∑ σ, f σ * fieldWeight (graph n) (coupling n β) h σ) /
        ∑ σ, fieldWeight (graph n) (coupling n β) h σ := by
  let c := Real.exp (∑ e : Edge n with ¬ (e.2 e.1).val + 1 < n, β)
  have hw (σ : Vertex n → Bit) : f σ * fieldWeight (graph n) (coupling n β) h σ =
      c * (f σ * nearestWeight β h σ) := by
    rw [fieldWeight_eq, mul_left_comm]
  simp only [hw]
  simp only [fieldWeight_eq, ← mul_sum]
  exact (mul_div_mul_left _ _ (show c ≠ 0 from (Real.exp_pos _).ne')).symm

theorem free_eq_expectation (β : ℝ) (x y : Vertex n) :
    free β x y = expectation β 0 (fun σ ↦ spin (σ x) * spin (σ y)) := by
  rw [expectation_eq_field, free, corr_pair_eq_spin]
  simp [fieldWeight]

theorem plus_eq_expectation (β : ℝ) (x y : Vertex n) :
    plus β x y = expectation β (field n β) (fun σ ↦ spin (σ x) * spin (σ y)) := by
  rw [expectation_eq_field]
  exact corr_ghost_pair_eq_spin (graph n) (coupling n β) (field n β) x y

theorem magnetization_eq_expectation (β : ℝ) (x : Vertex n) :
    magnetization β x = expectation β (field n β) (fun σ ↦ spin (σ x)) := by
  rw [expectation_eq_field]
  exact corr_ghost_eq_magnetization (graph n) (coupling n β) (field n β) x

end StatMech.RandomCurrent.Box
