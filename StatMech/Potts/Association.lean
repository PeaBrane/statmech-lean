module

public import StatMech.Potts.Coupling
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Algebra.Group.Fin.Basic

/-! Positive association and stochastic comparison of finite random-cluster measures. -/
@[expose] public section
noncomputable section

open Classical Finset
namespace StatMech.Network

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq E]

/-- The number of components, including isolated vertices, is supermodular in the bonds. -/
theorem count_supermodular (A B : Finset E) :
    G.count A + G.count B ≤ G.count (A ∩ B) + G.count (A ∪ B) := by
  -- Count binary colorings. The difference of two colorings is constant on the intersection.
  let S := fun D ↦ {σ : V → Fin 2 // G.Compatible D σ}
  let diff : S A × S B → S (A ∩ B) := fun p ↦
    ⟨p.1.val - p.2.val, fun e he ↦ by
      obtain ⟨ha, hb⟩ := mem_inter.mp he
      exact congrArg₂ (· - ·) (p.1.property e ha) (p.2.property e hb)⟩
  -- Within each fiber the change of either coloring is the same, hence constant on the union.
  have same (p r : S A × S B) (h : diff p = diff r) :
      p.1.val - r.1.val = p.2.val - r.2.val :=
    sub_eq_sub_iff_sub_eq_sub.mp (congrArg Subtype.val h)
  let : Nonempty (S A × S B) :=
    ⟨⟨⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩, ⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩⟩⟩
  let rep := Function.invFun diff
  let encode : S A × S B → S (A ∩ B) × S (A ∪ B) := fun p ↦
    ⟨diff p, ⟨p.1.val - (rep (diff p)).1.val, fun e he ↦ by
      rcases mem_union.mp he with ha | hb
      · exact congrArg₂ (· - ·) (p.1.property e ha) ((rep (diff p)).1.property e ha)
      · rw [same p (rep (diff p)) (Function.invFun_eq ⟨p, rfl⟩).symm]
        exact congrArg₂ (· - ·) (p.2.property e hb) ((rep (diff p)).2.property e hb)⟩⟩
  have hinj : Function.Injective encode := by
    intro p r h
    have hd : diff p = diff r := congrArg Prod.fst h
    have ht : p.1.val - (rep (diff p)).1.val = r.1.val - (rep (diff r)).1.val :=
      congrArg (fun s ↦ s.2.val) h
    rw [hd] at ht
    have h₁ := sub_left_inj.mp ht
    have h₂ : p.1.val - p.2.val = r.1.val - r.2.val := congrArg Subtype.val hd
    rw [h₁] at h₂
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext (sub_right_inj.mp h₂))
  have h := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_prod, S, count_compatible, Fintype.card_fin, ← pow_add,
    Nat.pow_le_pow_iff_right (show 1 < 2 by decide)] using h

variable {v w : E → ℝ} {q r : ℝ}

private theorem bondMass_holley (hv : ∀ e, 0 ≤ v e) (hvw : v ≤ w) (A B : Finset E) :
    bondMass v A * bondMass w B ≤ bondMass v (A ∩ B) * bondMass w (A ∪ B) := by
  have h : bondMass v (A ∩ B) * bondMass v (A \ B) = bondMass v A := by
    unfold bondMass
    rw [mul_comm, ← sdiff_inter_self_left A B, prod_sdiff inter_subset_left]
  have h' : bondMass w (A \ B) * bondMass w B = bondMass w (A ∪ B) := by
    unfold bondMass
    rw [← prod_union sdiff_disjoint, sdiff_union_self_eq_union]
  rw [← h, ← h', ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun e _ ↦ (hv e).trans (hvw e))
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun e _ ↦ hv e) (fun e _ ↦ hvw e))
    (prod_nonneg fun e _ ↦ hv e)

/-- Holley's lattice condition holds when activities increase and cluster weight decreases
within the ferromagnetic regime. It includes zero edge activities. -/
theorem fkMass_holley (hv : ∀ e, 0 ≤ v e) (hvw : v ≤ w) (hr : 1 ≤ r) (hrq : r ≤ q)
    (A B : Finset E) :
    G.fkMass v q A * G.fkMass w r B ≤ G.fkMass v q (A ∩ B) * G.fkMass w r (A ∪ B) := by
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hq₀ := hr₀.trans hrq
  unfold fkMass
  rw [mul_mul_mul_comm, mul_mul_mul_comm (bondMass v (A ∩ B))]
  refine mul_le_mul (bondMass_holley hv hvw A B) ?_
    (mul_nonneg (pow_nonneg hq₀ _) (pow_nonneg hr₀ _))
    (mul_nonneg (prod_nonneg fun e _ ↦ hv e) (prod_nonneg fun e _ ↦ (hv e).trans (hvw e)))
  have ha := G.count_anti (A ∩ B) inter_subset_left
  have hab := G.count_supermodular A B
  let d := G.count (A ∩ B) - G.count A
  calc
    _ ≤ q ^ G.count A * r ^ (d + G.count (A ∪ B)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) (pow_nonneg hq₀ _)
    _ = q ^ G.count A * r ^ d * r ^ G.count (A ∪ B) := by rw [pow_add, mul_assoc]
    _ ≤ q ^ G.count A * q ^ d * r ^ G.count (A ∪ B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ hrq _)
        (pow_nonneg hq₀ _)) (pow_nonneg hr₀ _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le ha]

/-- The FK lattice condition for every real cluster weight at least one. -/
theorem fkMass_fkg (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (A B : Finset E) :
    G.fkMass v q A * G.fkMass v q B ≤ G.fkMass v q (A ∩ B) * G.fkMass v q (A ∪ B) :=
  G.fkMass_holley hv le_rfl hq le_rfl A B

end StatMech.Network

namespace StatMech.Weight

variable {Ω : Type*} [Fintype Ω] (μ ν : Weight Ω)

private def prob (x : Ω) : ℝ := μ.total⁻¹ * μ.mass x

private theorem prob_nonneg : 0 ≤ μ.prob :=
  fun x ↦ mul_nonneg (inv_nonneg.mpr μ.total_pos.le) (μ.nonneg x)

private theorem sum_prob : ∑ x, μ.prob x = 1 := by
  unfold prob
  rw [← mul_sum]
  exact inv_mul_cancel₀ μ.total_pos.ne'

private theorem expect_prob (f : Ω → ℝ) :
    μ.expect f = ∑ x, μ.prob x * f x := by
  simp only [expect, smul_eq_mul, prob, mul_sum, mul_assoc]

private theorem unshift (f g : Ω → ℝ) (c : ℝ)
    (h : μ.expect (fun x ↦ f x + c) * μ.expect g ≤ μ.expect (fun x ↦ (f x + c) * g x)) :
    μ.expect f * μ.expect g ≤ μ.expect (fun x ↦ f x * g x) := by
  have hs : μ.expect (fun x ↦ c * g x) = c * μ.expect g := μ.expect_smul c g
  simp only [expect_add, expect_const, add_mul, hs, add_le_add_iff_right] at h
  exact h

variable [DistribLattice Ω] [OrderBot Ω] {f g : Ω → ℝ}

omit [Fintype Ω] in
private theorem shift_nonneg (hf : Monotone f) : 0 ≤ fun x ↦ f x + -f ⊥ := by
  intro x
  exact sub_nonneg.mpr (hf bot_le)

omit [Fintype Ω] in
private theorem shift_mono (hf : Monotone f) : Monotone fun x ↦ f x + -f ⊥ :=
  fun _ _ h ↦ add_le_add_left (hf h) _

omit [OrderBot Ω] in
private theorem prob_holley
    (h : ∀ a b, μ.mass a * ν.mass b ≤ μ.mass (a ⊓ b) * ν.mass (a ⊔ b)) (a b : Ω) :
    μ.prob a * ν.prob b ≤ μ.prob (a ⊓ b) * ν.prob (a ⊔ b) := by
  unfold prob
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (μ.mass (a ⊓ b))]
  exact mul_le_mul_of_nonneg_left (h a b)
    (mul_nonneg (inv_nonneg.mpr μ.total_pos.le) (inv_nonneg.mpr ν.total_pos.le))

/-- Increasing real observables have nonnegative covariance under the FKG lattice condition. -/
theorem expect_fkg (h : ∀ a b, μ.mass a * μ.mass b ≤ μ.mass (a ⊓ b) * μ.mass (a ⊔ b))
    (hf : Monotone f) (hg : Monotone g) :
    μ.expect f * μ.expect g ≤ μ.expect (fun x ↦ f x * g x) := by
  apply μ.unshift f g (-f ⊥)
  simp_rw [mul_comm _ (g _)]
  rw [mul_comm]
  apply μ.unshift _ _ (-g ⊥)
  simp only [expect_prob]
  simpa only [μ.sum_prob, one_mul] using
    fkg _ _ _ μ.prob_nonneg (shift_nonneg hg) (shift_nonneg hf)
      (shift_mono hg) (shift_mono hf) (μ.prob_holley μ h)

/-- Holley's comparison for unnormalized weights and increasing real observables. -/
theorem expect_holley (h : ∀ a b, μ.mass a * ν.mass b ≤ μ.mass (a ⊓ b) * ν.mass (a ⊔ b))
    (hf : Monotone f) : μ.expect f ≤ ν.expect f := by
  have h' := holley _ _ _ (shift_nonneg hf) μ.prob_nonneg ν.prob_nonneg (shift_mono hf)
    (μ.sum_prob.trans ν.sum_prob.symm) (μ.prob_holley ν h)
  simp_rw [mul_comm _ (μ.prob _), mul_comm _ (ν.prob _), ← expect_prob,
    expect_add, expect_const, add_le_add_iff_right] at h'
  exact h'

end StatMech.Weight

namespace StatMech.Network

variable {V E : Type*} (G : Network V E) [Fintype V] [Fintype E]
  {v w : E → ℝ} {q r : ℝ} {f g : Finset E → ℝ}

/-- FK positive association on any finite network, for increasing real observables and
nonnegative edge activities. The cluster weight need not be integral. -/
theorem fk_positive_association (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q)
    (hf : Monotone f) (hg : Monotone g) :
    (G.fk v hv q (zero_lt_one.trans_le hq)).expect f *
      (G.fk v hv q (zero_lt_one.trans_le hq)).expect g ≤
      (G.fk v hv q (zero_lt_one.trans_le hq)).expect (fun A ↦ f A * g A) :=
  Weight.expect_fkg _ (G.fkMass_fkg hv hq) hf hg

/-- Raising edge activities and lowering the cluster weight within [1, ∞)
stochastically increases the FK bond configuration. -/
theorem fk_stochastic_mono (hv : ∀ e, 0 ≤ v e) (hvw : v ≤ w) (hr : 1 ≤ r) (hrq : r ≤ q)
    (hf : Monotone f) :
    (G.fk v hv q (zero_lt_one.trans_le (hr.trans hrq))).expect f ≤
      (G.fk w (fun e ↦ (hv e).trans (hvw e)) r (zero_lt_one.trans_le hr)).expect f :=
  Weight.expect_holley _ _ (G.fkMass_holley hv hvw hr hrq) hf

end StatMech.Network
