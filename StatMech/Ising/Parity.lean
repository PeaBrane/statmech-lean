module

public import StatMech.Ising.Disorder
public import Mathlib.Data.Finset.SymmDiff

/-! Graph parity for the finite-to-infinite overlap comparison. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped symmDiff
namespace StatMech.Interpolation

variable {V E : Type} [DecidableEq E] (G : Network V E)

def spinProduct (S : Finset V) (σ : V → Bool) : ℝ := ∏ v ∈ S, Tilt.sign (σ v)

def edgeBit (e : E) (σ : V → Bool) := σ (G.src e) ^^ σ (G.dst e)

def edgeProduct (F : Finset E) (σ : V → Bool) : ℝ := ∏ e ∈ F, Tilt.sign (edgeBit G e σ)

private theorem sign_sq (a : Bool) : Tilt.sign a * Tilt.sign a = 1 := by
  cases a <;> norm_num [Tilt.sign]

theorem edgeProduct_symmDiff (F H : Finset E) (σ : V → Bool) :
    edgeProduct G (F ∆ H) σ = edgeProduct G F σ * edgeProduct G H σ := by
  have hs : F ∩ H ⊆ F ∪ H := (inter_subset_left).trans subset_union_left
  unfold edgeProduct
  rw [← prod_union_inter, ← prod_sdiff hs, mul_assoc, ← prod_mul_distrib,
    prod_eq_one (s := F ∩ H) (fun _ _ ↦ sign_sq _), mul_one, symmDiff_eq_sup_sdiff_inf]

theorem edge_path [Fintype E] {i j : V} (h : G.Linked univ i j) :
    ∃ F, ∀ σ, edgeProduct G F σ = Tilt.sign (σ i) * Tilt.sign (σ j) := by
  have r : Relation.EqvGen (G.step univ) i j := Quotient.exact h
  clear h
  induction r with
  | rel i j h =>
    obtain ⟨e, _, rfl, rfl⟩ := h
    exact ⟨{e}, fun σ ↦ by simp [edgeProduct, edgeBit, Tilt.sign_xor]⟩
  | refl i =>
    exact ⟨∅, fun σ ↦ by rw [sign_sq]; simp [edgeProduct]⟩
  | symm _ _ _ ih =>
    obtain ⟨F, hF⟩ := ih
    exact ⟨F, fun σ ↦ by rw [hF, mul_comm]⟩
  | trans _ _ _ _ _ ih ij =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨H, hH⟩ := ij
    refine ⟨F ∆ H, fun σ ↦ ?_⟩
    rw [edgeProduct_symmDiff, hF, hH, mul_assoc, ← mul_assoc _ _ (Tilt.sign _), sign_sq, one_mul]

private theorem support_paths [Fintype E] (i : V) (S : Finset V)
    (hl : ∀ j ∈ S, G.Linked univ i j) :
    ∃ F, ∀ σ, edgeProduct G F σ = ∏ j ∈ S, (Tilt.sign (σ i) * Tilt.sign (σ j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, fun _ ↦ by simp [edgeProduct]⟩
  | @insert j S hj ih =>
    obtain ⟨F, hF⟩ := ih (fun v hv ↦ hl v (mem_insert_of_mem hv))
    obtain ⟨H, hH⟩ := edge_path G (hl j (mem_insert_self _ _))
    exact ⟨H ∆ F, fun σ ↦ by rw [edgeProduct_symmDiff, hH, hF, prod_insert hj]⟩

/-- Pair each vertex of an odd support with the same anchor. Repeated edges cancel. -/
theorem odd_paths [Fintype E] (i : V) (S : Finset V) (hs : Odd S.card)
    (hl : ∀ j ∈ S, G.Linked univ i j) :
    ∃ F, ∀ σ, edgeProduct G F σ = Tilt.sign (σ i) * spinProduct S σ := by
  obtain ⟨F, hF⟩ := support_paths G i S hl
  refine ⟨F, fun σ ↦ ?_⟩
  rw [hF, prod_mul_distrib, prod_const, spinProduct]
  congr 1
  cases σ i <;> simp [Tilt.sign, hs.neg_one_pow]

def pairSpin (i j : V) (σ : V → Bool) := Tilt.sign (σ i) * Tilt.sign (σ j)

def pairProduct (S T : Finset V) (σ : V → Bool) := spinProduct S σ * spinProduct T σ

def restricted (H : Finset E) (e : H) (σ : V → Bool) := edgeBit G e σ

/-- Pointwise parity identity, valid also for intersecting supports and overlapping paths. -/
theorem marked_pair {i j : V} {S T : Finset V} {F H : Finset E}
    (hF : ∀ σ, edgeProduct G F σ = Tilt.sign (σ i) * spinProduct S σ)
    (hH : ∀ σ, edgeProduct G H σ = Tilt.sign (σ j) * spinProduct T σ) :
    marked (pairSpin i j) (restricted G (F ∆ H)) = pairProduct S T := by
  funext σ
  have h : ∏ e, bonds (restricted G (F ∆ H)) e σ = edgeProduct G (F ∆ H) σ :=
    prod_coe_sort (F ∆ H) (fun e ↦ Tilt.sign (edgeBit G e σ))
  rw [marked, h, edgeProduct_symmDiff, hF, hH, pairSpin, pairProduct]
  rw [mul_mul_mul_comm (Tilt.sign (σ i)) (spinProduct S σ),
    ← mul_assoc, mul_mul_mul_comm (Tilt.sign (σ i)) (Tilt.sign (σ j)), sign_sq, sign_sq,
    one_mul, one_mul]

theorem card_paths (F H : Finset E) : Fintype.card ↥(F ∆ H) ≤ F.card + H.card := by
  rw [Fintype.card_coe, symmDiff_eq_sup_sdiff_inf]
  exact (card_le_card sdiff_subset).trans (card_union_le _ _)

variable [Fintype V] [DecidableEq V] {D : Type} [MeasurableSpace D]

/-- Build a finite comparison instance from paths and an independent exterior score.
The disorder variables integrated in `averaged` are exactly the symmetric difference. -/
theorem finitePair_of_paths {i j : V} {S T : Finset V} {F H : Finset E} {N : ℕ}
    (hF : ∀ σ, edgeProduct G F σ = Tilt.sign (σ i) * spinProduct S σ)
    (hH : ∀ σ, edgeProduct G H σ = Tilt.sign (σ j) * spinProduct T σ)
    (hc : F.card + H.card ≤ N)
    (β : ℝ) (ν : Measure ℝ) (ξ : Measure D) [IsProbabilityMeasure ξ]
    (A : D → (V → Bool) → ℝ) (ha : ∀ σ, Measurable (fun y ↦ A y σ)) :
    FinitePair β ν N
      (averaged (pairProduct S T) β (restricted G (F ∆ H)) ν ξ A)
      (averaged (pairSpin i j) β (restricted G (F ∆ H)) ν ξ A) := by
  rw [← marked_pair G hF hH]
  refine FinitePair.mk _ _ ξ A ?_ ha ((card_paths F H).trans hc)
  intro σ
  unfold pairSpin
  cases σ i <;> cases σ j <;> norm_num [Tilt.sign]

variable [Fintype E] (β : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]

def networkMoment (O : (V → Bool) → ℝ) : ℝ :=
  ∫ J, corr O β (edgeBit G) (fun _ ↦ 0) J ∂(Measure.pi fun _ ↦ ν)

def remainder (R : Finset E) (J : {e // e ∉ R} → ℝ) (σ : V → Bool) : ℝ :=
  ∑ e, J e * Tilt.sign (edgeBit G e σ)

theorem split_network (O : (V → Bool) → ℝ) (hO : ∀ σ, |O σ| ≤ 1) (R : Finset E) :
    networkMoment G β ν O =
      averaged O β (restricted G R) ν (Measure.pi fun _ ↦ ν) (remainder G R) := by
  let q := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E ↦ ℝ) (fun e ↦ e ∈ R)
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : E ↦ ν) (fun e ↦ e ∈ R)
  have hh : Subtype.fintype (fun e ↦ e ∈ R) = Finset.Subtype.fintype R :=
    Subsingleton.elim _ _
  rw [hh] at hp
  let f := fun p : (R → ℝ) × ({e // e ∉ R} → ℝ) ↦
    corr O β (restricted G R) (remainder G R p.2) p.1
  have h : f ∘ q = corr O β (edgeBit G) (fun _ ↦ 0) := by
    funext J
    have hs (σ : V → Bool) :
        remainder G R (q J).2 σ + ∑ e, (q J).1 e * bonds (restricted G R) e σ =
          0 + ∑ e, J e * bonds (edgeBit G) e σ := by
      rw [zero_add, add_comm]
      have he := Fintype.sum_subtype_add_sum_subtype (fun e ↦ e ∈ R)
        (fun e ↦ J e * bonds (edgeBit G) e σ)
      rw [hh] at he
      exact he
    simp only [f, Function.comp_apply, corr, law, hs]
  have hi : Integrable f ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) := by
    apply (hp.integrable_comp_emb q.measurableEmbedding).mp
    rw [h]
    exact corr_integrable O β (edgeBit G) _ _ hO
  rw [networkMoment, ← h]
  exact (hp.integral_comp' f).trans (integral_prod_symm f hi)

/-- For the original iid Gibbs law on the full network, the odd product and anchor pair
are an interpolation instance. No disorder comparison is assumed. -/
theorem finitePair_network {i j : V} {S T : Finset V} {F H : Finset E} {N : ℕ}
    (hF : ∀ σ, edgeProduct G F σ = Tilt.sign (σ i) * spinProduct S σ)
    (hH : ∀ σ, edgeProduct G H σ = Tilt.sign (σ j) * spinProduct T σ)
    (hc : F.card + H.card ≤ N) :
    FinitePair β ν N (networkMoment G β ν (pairProduct S T))
      (networkMoment G β ν (pairSpin i j)) := by
  have hO (σ : V → Bool) : |pairSpin i j σ| ≤ 1 := by
    unfold pairSpin
    cases σ i <;> cases σ j <;> norm_num [Tilt.sign]
  have hP (σ : V → Bool) : |pairProduct S T σ| ≤ 1 := by
    rw [← marked_pair G hF hH]
    exact marked_bound _ _ hO σ
  rw [split_network G β ν _ hP (F ∆ H), split_network G β ν _ hO (F ∆ H)]
  refine finitePair_of_paths G hF hH hc β ν _ _ fun σ ↦ ?_
  unfold remainder
  fun_prop

end StatMech.Interpolation
