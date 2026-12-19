module

public import StatMech.CMR.LocalLimit
import StatMech.CMR.Walsh

/-! Normalization of the finite CMR experiment and support of its local limits. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
namespace StatMech.CMR

section Finite

variable {T E : Type*} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  (G : Network T E) (β : ℝ)

omit [DecidableEq E] in
theorem pairMass_total (η : E → Bool) : ∑ σ, ∑ τ, pairMass G β η σ τ = 1 := by
  simp only [pairMass, ← sum_div, ← mul_sum, ← sum_mul]
  change partitionSum G β η * partitionSum G β η / partitionSum G β η ^ 2 = 1
  rw [← sq, div_self (pow_ne_zero _ (partitionSum_pos G β η).ne')]

/-- Each fixed disorder has unit mass. The outer sign sum uses counting measure. -/
theorem annealedMass_total :
    ∑ σ, ∑ τ, ∑ η, ∑ A, annealedMass G β η σ τ A = (Fintype.card (E → Bool) : ℝ) := by
  have swap (σ : T → Bool) : ∑ τ, ∑ η, pairMass G β η σ τ = ∑ η, ∑ τ, pairMass G β η σ τ :=
    sum_comm
  simp only [annealedMass, ← mul_sum, Walsh.bond_total, mul_one, swap]
  rw [sum_comm]
  simp [pairMass_total]

theorem annealedMass_compatible {η : E → Bool} {σ τ : T → Bool} {A : Finset E}
    (hw : annealedMass G β η σ τ A ≠ 0) (e : E) (he : e ∈ A) :
    (σ (G.src e) ^^ τ (G.src e)) = (σ (G.dst e) ^^ τ (G.dst e)) := by
  have hp : openProb G (fun _ ↦ β) η σ τ e ≠ 0 := by
    intro h
    apply hw
    unfold annealedMass bondMass
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ e) (by simp [he, h]))
  unfold openProb blue at hp
  split at hp
  · rename_i h
    have hx (a b c d : Bool) : (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by decide +revert
    exact hx _ _ _ _ (h.1.trans h.2.symm)
  · exact (hp rfl).elim

end Finite

variable {V : Type*}

namespace LocalVolume
variable (F : LocalVolume V) (H : SimpleGraph V) (β : ℝ)

@[simp] theorem prob_true : F.prob H β (fun _ _ ↦ True) = 1 := by
  unfold prob
  simp only [ite_true, annealedMass_total]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

theorem graph_compatible {η : F.E → Bool} {σ τ : F.T → Bool} {A : Finset F.E}
    (hw : annealedMass F.G β η σ τ A ≠ 0) {x y : V} (h : (F.graph H A).Adj x y) :
    (σ (F.π x) ^^ τ (F.π x)) = (σ (F.π y) ^^ τ (F.π y)) := by
  obtain ⟨_, e, he, hxy⟩ := h
  have hc := annealedMass_compatible F.G β hw e he
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rwa [hx, hy] at hc
  · rw [hx, hy] at hc
    exact hc.symm

end LocalVolume

namespace LocalLimit
variable {Ω : Type*} [MeasurableSpace Ω] {H : SimpleGraph V} {β : ℝ} {D : ℕ}
  {μ : Measure Ω} [IsFiniteMeasure μ] {q : Ω → V → Bool} {b : Ω → SimpleGraph V}
  (L : LocalLimit H β D μ q b)

include L

/-- A finite-window constraint obeyed by every nonzero configuration in all
sufficiently large volumes also holds almost surely in the local limit. -/
theorem ae_of_local (K : Finset V) (P : (V → Bool) → SimpleGraph V → Prop) (hP : LocalOn K P)
    (h : ∀ᶠ n in atTop, ∀ σ τ η A, annealedMass (L.vol n).G β η σ τ A ≠ 0 →
      P (fun x ↦ σ ((L.vol n).π x) ^^ τ ((L.vol n).π x)) ((L.vol n).graph H A)) :
    ∀ᵐ ω ∂μ, P (q ω) (b ω) := by
  classical
  let bad := fun q b ↦ ¬P q b
  have hbad : LocalOn K bad := fun q b q' b' hq hb ↦ not_congr (hP q b q' b' hq hb)
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine tendsto_nhds_unique (L.conv K bad hbad) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with n hn
  unfold LocalVolume.prob
  symm
  refine div_eq_zero_iff.mpr (Or.inl ?_)
  refine sum_eq_zero fun σ _ ↦ sum_eq_zero fun τ _ ↦ sum_eq_zero fun η _ ↦ sum_eq_zero fun A _ ↦ ?_
  split
  · rename_i hno
    exact by_contra fun hw ↦ hno (hn σ τ η A hw)
  · rfl

variable [Countable V]

theorem support : ∀ᵐ ω ∂μ, b ω ≤ H ∧ ∀ x y, (b ω).Adj x y → q ω x = q ω y := by
  classical
  have h : ∀ᵐ ω ∂μ, ∀ x y, (b ω).Adj x y → H.Adj x y ∧ q ω x = q ω y := by
    refine ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦ ?_
    apply L.ae_of_local {x, y} (fun q b ↦ b.Adj x y → H.Adj x y ∧ q x = q y)
    · intro q b q' b' hq hb
      simp only [hb x (by simp) y (by simp), hq x (by simp), hq y (by simp)]
    · exact Eventually.of_forall fun n _ _ _ _ hw hxy ↦
        ⟨hxy.1, (L.vol n).graph_compatible H β hw hxy⟩
  filter_upwards [h] with ω hω
  exact ⟨SimpleGraph.le_iff_adj.mpr fun x y he ↦ (hω x y he).1, fun x y he ↦ (hω x y he).2⟩

theorem ae_le : ∀ᵐ ω ∂μ, b ω ≤ H := L.support.mono fun _ h ↦ h.1

theorem ae_compatible : ∀ᵐ ω ∂μ, ∀ x y, (b ω).Adj x y → q ω x = q ω y :=
  L.support.mono fun _ h ↦ h.2

end LocalLimit
end StatMech.CMR
