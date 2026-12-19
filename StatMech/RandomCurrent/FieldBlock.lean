module

public import StatMech.RandomCurrent.FieldMoment

/-! # Transfer of the odd-cluster bound to disjoint blocks

The difference and its upper bound are separately linear in each inserted observable.
This proves the bound for positive linear combinations of spins in disjoint blocks and
for limits of their moments. Existence of a convergent approximation is a separate input.
-/
@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace StatMech.RandomCurrent

/-- The two-sided bound of Lemma 6.1 at the level of moment functions. -/
def FieldEstimate {I : Type*} [DecidableEq I] (m z : Finset I → ℝ) (A : Finset I) : Prop :=
  0 ≤ m A - z A ∧ m A - z A ≤ ∑ x ∈ A, m {x} * m (A.erase x)

namespace FieldBlock

variable {V E I K : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (J : E → ℝ) (h : V → ℝ)

/-- A product of observables under the finite Ising law in a field. -/
def moment (f : I → (V → Bit) → ℝ) (A : Finset I) : ℝ :=
  ∑ σ, (∏ i ∈ A, f i σ) * (fieldWeight G J h σ / ∑ τ, fieldWeight G J h τ)

theorem moment_spin (e : I ↪ V) (A : Finset I) :
    moment G J h (fun i σ ↦ spin (σ (e i))) A = fieldMoment G J h (A.map e) := by
  simp only [moment, fieldMoment, prod_map, div_eq_mul_inv, sum_mul, mul_assoc]

variable [DecidableEq I]

theorem estimate_spin (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (e : I ↪ V) (A : Finset I) :
    FieldEstimate (moment G J h (fun i σ ↦ spin (σ (e i))))
      (moment G J 0 (fun i σ ↦ spin (σ (e i)))) A := by
  unfold FieldEstimate
  simp only [moment_spin, map_erase, map_singleton]
  simpa only [sum_map] using fieldMoment_bound G J h hJ hh (A.map e)

variable [Fintype K] {i : I} {f : I → (V → Bit) → ℝ} {g : K → I → (V → Bit) → ℝ}
    (hc : ∀ k j, j ≠ i → g k j = f j)

include hc in
omit [DecidableEq I] [Fintype K] in
theorem moment_fixed {A : Finset I} (hi : i ∉ A) (k : K) :
    moment G J h (g k) A = moment G J h f A := by
  unfold moment
  refine sum_congr rfl fun σ _ ↦ congrArg (· * _) (prod_congr rfl fun j hj ↦ ?_)
  rw [hc k j (ne_of_mem_of_not_mem hj hi)]

include hc in
theorem moment_linear {w : K → ℝ} (hl : ∀ σ, f i σ = ∑ k, w k * g k i σ)
    {A : Finset I} (hi : i ∈ A) :
    moment G J h f A = ∑ k, w k * moment G J h (g k) A := by
  unfold moment
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset K))]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← mul_prod_erase A (fun j ↦ f j σ) hi, hl, sum_mul, sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  have he : (∏ j ∈ A.erase i, g k j σ) = ∏ j ∈ A.erase i, f j σ := by
    refine prod_congr rfl fun j hj ↦ ?_
    rw [hc k j (mem_erase.mp hj).1]
  rw [← mul_prod_erase A (fun j ↦ g k j σ) hi, he]
  simp only [mul_assoc]

include hc in
theorem estimate_linear {w : K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hl : ∀ σ, f i σ = ∑ k, w k * g k i σ) {A : Finset I} (hi : i ∈ A)
    (hb : ∀ k, FieldEstimate (moment G J h (g k)) (moment G J 0 (g k)) A) :
    FieldEstimate (moment G J h f) (moment G J 0 f) A := by
  unfold FieldEstimate
  rw [moment_linear G J h hc hl hi, moment_linear G J 0 hc hl hi, ← sum_sub_distrib]
  simp only [← mul_sub]
  refine ⟨sum_nonneg fun k _ ↦ mul_nonneg (hw k) (hb k).1, ?_⟩
  refine (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hb k).2 (hw k)).trans_eq ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  by_cases hx' : x = i
  · subst x
    rw [moment_linear G J h hc hl (mem_singleton_self i), sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [moment_fixed G J h hc (notMem_erase i A) k, mul_assoc]
  have hi' : i ∈ A.erase x := mem_erase.mpr ⟨Ne.symm hx', hi⟩
  have hin : i ∉ ({x} : Finset I) := by simpa using Ne.symm hx'
  rw [moment_linear G J h hc hl hi', mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [moment_fixed G J h hc hin k, mul_left_comm]


/-- A block can have any nonnegative normalization. The embedding makes different
blocks disjoint, so every term in the multilinear expansion uses distinct spins. -/
def block (e : I × K ↪ V) (w : I → K → ℝ) (j : I) (σ : V → Bit) : ℝ :=
  ∑ k, w j k * spin (σ (e (j, k)))

theorem estimate_block [Nonempty K] (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (e : I × K ↪ V) (w : I → K → ℝ) (hw : ∀ j k, 0 ≤ w j k) (A : Finset I) :
    FieldEstimate (moment G J h (block e w)) (moment G J 0 (block e w)) A := by
  let mix (S : Finset I) (τ : I → K) (j : I) (σ : V → Bit) :=
    if j ∈ S then block e w j σ else spin (σ (e (j, τ j)))
  have step (S : Finset I) (hs : S ⊆ A) (τ : I → K) :
      FieldEstimate (moment G J h (mix S τ)) (moment G J 0 (mix S τ)) A := by
    induction S using Finset.induction_on generalizing τ with
    | empty =>
      let u : I ↪ V := ⟨fun j ↦ e (j, τ j), fun a b h ↦ congrArg Prod.fst (e.injective h)⟩
      have he : mix ∅ τ = fun j σ ↦ spin (σ (u j)) := by
        funext j σ
        simp only [mix, notMem_empty, ite_false]
        rfl
      rw [he]
      exact estimate_spin G J h hJ hh u A
    | @insert i S hi ih =>
      let g := fun k ↦ mix S (Function.update τ i k)
      have hc : ∀ k j, j ≠ i → g k j = mix (insert i S) τ j := by
        intro k j hj
        funext σ
        simp [g, mix, hj]
      refine estimate_linear G J h hc (hw i) ?_ (hs (mem_insert_self i S)) ?_
      · intro σ
        simp [g, mix, block, hi]
      · exact fun k ↦ ih ((subset_insert i S).trans hs) (Function.update τ i k)
  obtain ⟨k⟩ := ‹Nonempty K›
  have hb := step A (Subset.refl _) (fun _ ↦ k)
  have he (j : I) (hj : j ∈ A) : mix A (fun _ ↦ k) j = block e w j := by
    funext σ
    simp only [mix, ite_eq_left hj]
  have hm (u : V → ℝ) (B : Finset I) (hB : B ⊆ A) :
      moment G J u (mix A (fun _ ↦ k)) B = moment G J u (block e w) B := by
    unfold moment
    refine sum_congr rfl fun σ _ ↦ congrArg (· * _) (prod_congr rfl fun j hj ↦ ?_)
    rw [he j (hB hj)]
  unfold FieldEstimate at hb ⊢
  rw [hm h A (Subset.refl _), hm 0 A (Subset.refl _)] at hb
  refine ⟨hb.1, hb.2.trans_eq (sum_congr rfl fun x hx ↦ ?_)⟩
  rw [hm h {x} (singleton_subset_iff.mpr hx), hm h _ (erase_subset x A)]

end FieldBlock

/-- Transfer the estimate along any simultaneous moment approximation, for example
a Griffiths–Simon sequence of finite block spins with and without field. -/
theorem FieldEstimate.of_tendsto {I D : Type*} [DecidableEq I]
    {l : Filter D} [l.NeBot] {m z : D → Finset I → ℝ} {m' z' : Finset I → ℝ}
    {A : Finset I} (hb : ∀ n, FieldEstimate (m n) (z n) A)
    (hm : ∀ B, Tendsto (fun n ↦ m n B) l (𝓝 (m' B)))
    (hz : Tendsto (fun n ↦ z n A) l (𝓝 (z' A))) :
    FieldEstimate m' z' A := by
  have hd := (hm A).sub hz
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hd fun n ↦ (hb n).1,
    le_of_tendsto_of_tendsto' hd
      (tendsto_finsetSum A fun x _ ↦ (hm {x}).mul (hm (A.erase x))) fun n ↦ (hb n).2⟩

end StatMech.RandomCurrent
