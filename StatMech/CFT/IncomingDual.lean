module

public import StatMech.CFT.ProbeProducts

/-!
# The incoming dual in the matched probe basis

Section 12 of the revised three-state identification proof (identification.tex,
lines 110–129 and 154–158). In the reciprocal chart reflection reverses the
charges of the ordered probe. The exchange of the neutral probe contributes a
half-turn. The resulting sign converts a normalized three-leg amplitude to an
output coefficient. Nondegeneracy then determines the entire primary output.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState
namespace ProductSupport

/-- The joint spin is integral, even for the two off-diagonal thermal fields. -/
def jointSpin (z : Label) : ℤ := (scaledWeight (left z) - scaledWeight (right z)) / 15

theorem scaled_spin (z : Label) :
    scaledWeight (left z) - scaledWeight (right z) = 15 * jointSpin z := by
  revert z
  decide

theorem spin_weights (z : Label) :
    Kac.weight (Kac.emb (left z)) - Kac.weight (Kac.emb (right z)) = jointSpin z := by
  rw [Kac.weight_emb, Kac.weight_emb, ← sub_div, ← Int.cast_sub, scaled_spin]
  push_cast
  ring

/-- Half-turn on the two chiral leading powers, in the reciprocal coordinate. -/
def parity (z : Label) : ℂ := spinRotation (scaledWeight (left z) - scaledWeight (right z))

theorem parity_exchange (z : Label) : parity z * phase (right z) = phase (left z) := by
  unfold parity phase
  rw [← spinRotation_add]
  congr 1
  ring

theorem parity_rule (z : Label) :
    parity z = if jointSpin z % 2 = 0 then 1 else -1 := by
  have unit : spinRotation 0 = 1 := by simp [spinRotation]
  unfold parity
  rw [scaled_spin]
  split
  · rw [← unit, spinRotation_eq_iff]
    omega
  · rw [← unit, ← spinRotation_add_fifteen, spinRotation_eq_iff]
    omega

theorem parity_power (z : Label) : parity z = (-1 : ℂ) ^ jointSpin z := by
  have cases : ∀ i, jointSpin i = -3 ∨ jointSpin i = -1 ∨ jointSpin i = 0 ∨
      jointSpin i = 1 ∨ jointSpin i = 3 := by decide
  rw [parity_rule]
  rcases cases z with h | h | h | h | h <;> norm_num [h]

/-- The negative signs occur exactly at (0,3), (3,0), (2/5,7/5) and (7/5,2/5). -/
theorem parity_negative (z : Label) :
    parity z = -1 ↔ z = 1 ∨ z = 2 ∨ z = 5 ∨ z = 6 := by
  have odd : ∀ i, jointSpin i % 2 ≠ 0 ↔ i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 := by decide
  rw [parity_rule, ← odd]
  split <;> simp_all
  norm_num

@[simp] theorem parity_dual (z : Label) : parity (dual z) = parity z := by
  rw [parity, parity, (dual_data z).1, (dual_data z).2.1]

@[simp] theorem parity_sq (z : Label) : parity z * parity z = 1 := by
  rw [parity_rule]
  split <;> simp

theorem parity_ne (z : Label) : parity z ≠ 0 :=
  left_ne_zero_of_mul (show parity z * parity z ≠ 0 by rw [parity_sq]; exact one_ne_zero)

def reflected (z : Label) : Bool × Bool := (!(ordered z).1, !(ordered z).2)

variable {O : Orbit} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  (z : Label) (D : Generation.PairDictionary O (left z) (right z) M)

/-- Reflection and exchange on the raw probes. Equal-charge inputs require
no exchange. On a mixed pair the exchange relation fixes the whole sign. -/
theorem reflected_vector :
    D.vector (reflected z) = parity z • D.vector (ordered (dual z)) := by
  by_cases h : charge z = 0
  · have hd := (show ∀ i, charge i = 0 → dual i = i by decide) z h
    rw [hd]
    simp only [reflected, ordered, ite_eq_left h, Bool.not_true, Bool.not_false]
    apply smul_right_injective M (phase_ne_zero (right z))
    dsimp only
    rw [← D.reverse, smul_smul, mul_comm, parity_exchange]
  · have hc : ∀ i, charge i ≠ 0 → reflected i = ordered (dual i) ∧ jointSpin i = 0 := by
      decide
    rw [(hc z h).1, parity_rule, (hc z h).2]
    simp

/-- Normalize by the positive reflected norm of the actual pair coefficient. -/
def unitProbe (v : M) : M := (‖v‖ : ℂ)⁻¹ • v

theorem unit_dual :
    unitProbe (D.vector (reflected z)) = parity z • unitProbe (D.vector (ordered (dual z))) := by
  rw [reflected_vector z D, parity_rule]
  split <;> simp [unitProbe]

end ProductSupport

/-- On matched primary lines, agreement of the four-point ratios computed with
one exterior test identifies any other probe under the same linear map. -/
theorem ProbeSewing.map_probe_of_ratio {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (hV : Module.finrank ℂ V = 1)
    (hW : Module.finrank ℂ W = 1) (f : V →ₗ[ℂ] W) (p v : V) (q : V →ₗ[ℂ] ℂ)
    (p' v' : W) (q' : W →ₗ[ℂ] ℂ) (hp : f p = p') (hq : q p ≠ 0) (hq' : q' p' ≠ 0)
    (hr : q v / q p = q' v' / q' p') : f v = v' := by
  have hn : p ≠ 0 := fun he ↦ hq (by rw [he, map_zero])
  have hn' : p' ≠ 0 := fun he ↦ hq' (by rw [he, map_zero])
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hV hn v
  obtain ⟨b, rfl⟩ := exists_smul_eq_of_finrank_eq_one hW hn' v'
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_div_cancel_right₀ _ hq,
    mul_div_cancel_right₀ _ hq'] at hr
  rw [map_smul, hp, hr]

namespace ProbeSewing.Realization
open ProductSupport

variable {P : Probes Label} {F G : Correlations} (A : Realization P F) (B : Realization P G)

/-- Coordinates of the product of two primaries, testing against the incoming dual. -/
def primaryOutput (x y z : Label) : ℂ := parity z * A.primary 3 ![x, y, dual z]

theorem primaryOutput_eq (h : ∀ n, Agree F G n) (ha : ∀ i, A.norm i ≠ 0) :
    A.primaryOutput = B.primaryOutput := by
  funext x y z
  rw [primaryOutput, primaryOutput, A.primary_eq B h ha]

/-- Just the four- and six-spin entries suffice to transfer the normalized products. -/
theorem primaryOutput_eq_of_four_six (h₄ : Agree F G 4) (h₆ : Agree F G 6)
    (ha : ∀ i, A.norm i ≠ 0) : A.primaryOutput = B.primaryOutput := by
  funext x y z
  rw [primaryOutput, primaryOutput, A.primary_eq_at B h₄ h₆ ha ![x, y, dual z]]

theorem primaryOutput_from_six (ha : ∀ i, A.norm i ≠ 0) (x y z : Label) {c : ℂ}
    (hc : (P.tree 3 ![x, y, dual z]).Reads F c) :
    A.primaryOutput x y z = parity z *
      (c / (↑(A.norm x) * ↑(A.norm y) * ↑(A.norm (dual z)))) := by
  rw [primaryOutput, A.triple ha _ hc]
  rfl

theorem primaryOutput_support (x y z : Label) :
    A.primaryOutput x y z ≠ 0 ↔ A.support x y (dual z) := by
  rw [primaryOutput, mul_ne_zero_iff, and_iff_right (parity_ne z)]
  rfl

variable {O : Orbit} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- A normalized primary frame in a common vector space. The metric pairs an
ordered probe with its reflected probe. No incoming phase is assumed. -/
structure Frame (O : Orbit) (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℂ M] where
  basis : Module.Basis Label ℂ M
  pair : M →ₗ[ℂ] M →ₗ[ℂ] ℂ
  data : ∀ i j, Generation.PairDictionary O i j M
  ordered_basis : ∀ z, unitProbe ((data (left z) (right z)).vector (ordered z)) = basis z
  metric : ∀ i z, pair (basis i)
    (unitProbe ((data (left z) (right z)).vector (ProductSupport.reflected z))) =
      if i = z then 1 else 0

variable (K : Frame O M)

theorem Frame.incoming_metric (i z : Label) :
    parity z * K.pair (K.basis i) (K.basis (dual z)) = if i = z then 1 else 0 := by
  have hb := K.ordered_basis (dual z)
  rw [(dual_data z).1, (dual_data z).2.1] at hb
  have h := K.metric i z
  rw [unit_dual, hb, map_smul, smul_eq_mul] at h
  exact h

theorem Frame.coordinate (v : M) (z : Label) :
    K.basis.repr v z = parity z * K.pair v (K.basis (dual z)) := by
  have expand : K.pair v = ∑ i, K.basis.repr v i • K.pair (K.basis i) := by
    simpa only [map_sum, map_smul] using congrArg K.pair (K.basis.sum_repr v).symm
  rw [expand, LinearMap.sum_apply, Finset.mul_sum]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (parity z), K.incoming_metric]
  simp

/-- Recover the actual primary vector by testing it on the ordered unit probes. -/
theorem recover_primary (x y : Label) (v : M)
    (hv : ∀ i, K.pair v (K.basis i) = A.primary 3 ![x, y, i]) :
    v = ∑ z, A.primaryOutput x y z • K.basis z := by
  have hc (z) : K.basis.repr v z = A.primaryOutput x y z := by
    rw [K.coordinate, hv, primaryOutput]
  simpa only [hc] using (K.basis.sum_repr v).symm

/-- In a common normalized frame the output vectors themselves agree. -/
theorem transfer_primary (h : ∀ n, Agree F G n) (ha : ∀ i, A.norm i ≠ 0)
    (x y : Label) (v w : M)
    (hv : ∀ i, K.pair v (K.basis i) = A.primary 3 ![x, y, i])
    (hw : ∀ i, K.pair w (K.basis i) = B.primary 3 ![x, y, i]) : v = w := by
  rw [A.recover_primary K x y v hv, B.recover_primary K x y w hw, A.primaryOutput_eq B h ha]

/-- For different realizations use the linear equivalence matching the unit
probes. Agreement of just the four- and six-spin moments identifies the vectors. -/
theorem match_primary {O' : Orbit} {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    (L : Frame O' N) (h₄ : Agree F G 4) (h₆ : Agree F G 6) (ha : ∀ i, A.norm i ≠ 0)
    (x y : Label) (v : M) (w : N)
    (hv : ∀ i, K.pair v (K.basis i) = A.primary 3 ![x, y, i])
    (hw : ∀ i, L.pair w (L.basis i) = B.primary 3 ![x, y, i]) :
    K.basis.equiv L.basis (Equiv.refl Label) v = w := by
  rw [A.recover_primary K x y v hv, B.recover_primary L x y w hw,
    A.primaryOutput_eq_of_four_six B h₄ h₆ ha]
  simp [map_sum]

end ProbeSewing.Realization
end StatMech.ThreeState
