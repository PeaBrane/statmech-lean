module

public import StatMech.Finite.Bonds
public import StatMech.Finite.Weight
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Free-boundary Edwards–Sokal coupling, with possibly different activities on each edge. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E C : Type*} (G : Network V E) (v : E → ℝ)

/-- Edge activity can be set to exp(βJ) − 1. -/
def bondMass (A : Finset E) : ℝ := ∏ e ∈ A, v e

def joint (σ : V → C) (A : Finset E) : ℝ :=
  if G.Compatible A σ then bondMass v A else 0

variable [Fintype E]

def spinMass (σ : V → C) : ℝ :=
  ∏ e, ((if σ (G.src e) = σ (G.dst e) then v e else 0) + 1)

theorem sum_bonds (σ : V → C) : ∑ A, G.joint v σ A = G.spinMass v σ := by
  unfold spinMass
  rw [Fintype.prod_add]
  simp only [prod_const_one, mul_one, prod_ite_zero, joint, Compatible, bondMass]
  exact sum_congr rfl fun A _ => by
    split
    · exact ite_eq_left ‹_›
    · exact ite_eq_right ‹_›

variable [Fintype V]

/-- FK mass also makes sense for non-integer cluster weight. -/
def fkMass (q : ℝ) (A : Finset E) : ℝ := bondMass v A * q ^ G.count A

omit [Fintype E] in
theorem fkMass_nonneg (hv : ∀ e, 0 ≤ v e) {q : ℝ} (hq : 0 ≤ q) (A : Finset E) :
    0 ≤ G.fkMass v q A :=
  mul_nonneg (prod_nonneg fun e _ => hv e) (pow_nonneg hq _)

def fk (hv : ∀ e, 0 ≤ v e) (q : ℝ) (hq : 0 < q) : Weight (Finset E) where
  mass := G.fkMass v q
  nonneg := G.fkMass_nonneg v hv hq.le
  pos := by
    apply sum_pos' (fun A _ => G.fkMass_nonneg v hv hq.le A)
    exact ⟨∅, mem_univ _, by simpa [fkMass, bondMass] using pow_pos hq (G.count ∅)⟩

variable [Fintype C]

omit [Fintype E] in
theorem sum_compatible {F : Type*} [AddCommMonoid F] (A : Finset E) (f : (V → C) → F) :
    (∑ σ, if G.Compatible A σ then f σ else 0) =
      ∑ c : G.Cluster A → C, f (c ∘ G.block A) := by
  rw [← sum_filter, sum_subtype (p := G.Compatible A) _ (fun σ => by simp)]
  exact ((G.colorEquiv A C).sum_comp (fun σ => f σ.val)).symm

omit [Fintype E] in
theorem sum_spins (C : Type*) [Fintype C] (A : Finset E) :
    (∑ σ : V → C, G.joint v σ A) = G.fkMass v (Fintype.card C) A := by
  unfold joint
  rw [G.sum_compatible A (fun _ : V → C => bondMass v A)]
  simp [fkMass, count, mul_comm]

theorem partition (C : Type*) [Fintype C] :
    (∑ σ : V → C, G.spinMass v σ) = ∑ A, G.fkMass v (Fintype.card C) A := by
  simp_rw [← G.sum_bonds v]
  rw [sum_comm]
  simp_rw [G.sum_spins v C]

variable [Nonempty C]

def potts (hv : ∀ e, 0 ≤ v e) (C : Type*) [Fintype C] [Nonempty C] :
    Weight (V → C) where
  mass := G.spinMass v
  nonneg σ := by
    rw [← G.sum_bonds v]
    apply sum_nonneg
    intro A _
    unfold joint
    split
    · exact prod_nonneg fun e _ => hv e
    · exact le_rfl
  pos := by
    rw [G.partition v C]
    exact (G.fk v hv (Fintype.card C) (by positivity)).pos

variable {F : Type*} [AddCommMonoid F] [Module ℝ F]

/-- The finite arithmetic mean over all colors of every component. -/
def colorMean (A : Finset E) (f : (V → C) → F) : F :=
  ((Fintype.card C : ℝ) ^ G.count A)⁻¹ • ∑ c : G.Cluster A → C, f (c ∘ G.block A)

/-- Transfer any observable, with no conditioning on zero-probability bond sets. -/
theorem edwards_sokal (hv : ∀ e, 0 ≤ v e) (f : (V → C) → F) :
    (G.potts v hv C).expect f =
      (G.fk v hv (Fintype.card C) (by positivity)).expect (fun A => G.colorMean A f) := by
  apply Weight.marginal_transfer _ _ (G.joint v) (G.sum_bonds v) (G.sum_spins v C)
  intro A
  change _ = G.fkMass v (Fintype.card C) A • G.colorMean A f
  have hn : (Fintype.card C : ℝ) ^ G.count A ≠ 0 := by positivity
  unfold fkMass colorMean joint
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one, smul_sum]
  simp only [ite_smul, zero_smul]
  exact G.sum_compatible A (fun σ => bondMass v A • f σ)

end StatMech.Network
