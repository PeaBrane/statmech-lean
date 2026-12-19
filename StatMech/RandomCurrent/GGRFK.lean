module

public import StatMech.RandomCurrent.GGRCurrent
public import StatMech.RandomCurrent.FKBridge
public import StatMech.Potts.TwoPoint

/-! Two-arm estimate for the free FK law on any finite graph containing the box.
The proof follows §4, using arbitrary finite color sets as in the Potts remark. -/
@[expose] public section
noncomputable section
open Classical Finset Real
open StatMech.RandomCurrent.Mixing
namespace StatMech.RandomCurrent.GGR

variable {V E C : Type*} (G : Network V E)

/-- Bonds in the window whose endpoints have the same color. -/
def matching (M : Finset E) (σ : V → C) : Finset E :=
  M.filter fun e ↦ σ (G.src e) = σ (G.dst e)

variable {J : E → ℝ}

def colorLaw (hJ : ∀ e, 0 ≤ J e) (σ : V → C) (e : E) : Weight Bool :=
  Weight.bernoulli (if σ (G.src e) = σ (G.dst e) then
    ⟨Mixing.openProb (J e), openProb_nonneg (hJ e), openProb_le_one _⟩
    else ⟨0, le_rfl, zero_le_one⟩)

private theorem color_factor (hJ : ∀ e, 0 ≤ J e) (σ : V → C) (e : E) (b : Bool) :
    ((if σ (G.src e) = σ (G.dst e) then activity J e else 0) + 1) *
      (colorLaw G hJ σ e).prob b =
    (if b then (if σ (G.src e) = σ (G.dst e) then activity J e else 0) else 1) := by
  have h (p : Set.Icc (0 : ℝ) 1) :
      (Weight.bernoulli p).prob b = if b then p.val else 1 - p.val := by
    simp [Weight.prob, Weight.total, Weight.bernoulli]
  by_cases he : σ (G.src e) = σ (G.dst e)
  · cases b <;> simp [colorLaw, he, h, activity, Mixing.openProb, Real.exp_neg, mul_sub]
  cases b <;> simp [colorLaw, he, h]

variable [Fintype E] [DecidableEq E]

def bondsEquiv (E : Type*) [Fintype E] [DecidableEq E] : (E → Bool) ≃ Finset E where
  toFun b := bonds univ b
  invFun A e := decide (e ∈ A)
  left_inv b := by funext e; simp [bonds]
  right_inv A := by ext e; simp [bonds]

/-- Given colors, all bonds are independent. This identity includes incompatible
configurations and zero activities. -/
theorem joint_eq_colorLaw (hJ : ∀ e, 0 ≤ J e) (σ : V → C) (b : E → Bool) :
    G.joint (activity J) σ (bonds univ b) =
      G.spinMass (activity J) σ * (Weight.product (colorLaw G hJ σ)).prob b := by
  rw [Network.spinMass, Weight.product_prob, ← prod_mul_distrib]
  simp_rw [color_factor]
  rw [← prod_filter, prod_ite_zero]
  unfold Network.joint Network.Compatible Network.bondMass bonds
  split <;> simp

private theorem matching_window (M : Finset E) (D : Finset V) (σ : V → C) (b : E → Bool) :
    twoArm G (matching G M σ) D (M ∩ bonds univ b) =
      twoArm (window G M) (matching G M σ) D (bonds univ b) := by
  have hb : M ∩ bonds univ b = bonds M b := by ext; simp [bonds]
  rw [hb]
  ext e
  by_cases he : e ∈ matching G M σ
  · have hM := (mem_filter.mp he).1
    have hs : (window G M).src e = G.src e := rfl
    have ht : (window G M).dst e = G.dst e := by simp [window, hM]
    simp only [mem_twoArm, hs, ht, window_linked]
    simp only [bonds, mem_filter, mem_univ, hM]
  simp [mem_twoArm, he]

variable {M : Finset E} {D S : Finset V} {β L : ℝ} {d : ℕ}
  (hJ : ∀ e, 0 ≤ J e) (hS : ∀ e ∈ M, G.src e ∈ S ∧ G.dst e ∈ S)
  (hβ : 0 < β) (hu : ∀ e ∈ M, J e = β) (hd : 0 < d) (hL : 1 ≤ L)
  (hm : (M.card : ℝ) ≤ d * L ^ d) (hv : (S.card : ℝ) ≤ L ^ d)
  (hn : (D.card : ℝ) ≤ 2 * d * L ^ (d - 1))

include hJ hS hβ hu hd hL hm hv hn in
theorem joint_matching_le_box (σ : V → C) :
    (∑ A, G.joint (activity J) σ A * ((twoArm G (matching G M σ) D (M ∩ A)).card : ℝ)) ≤
      G.spinMass (activity J) σ * (1 / Mixing.openProb β * edgeBound d L) := by
  rw [← (bondsEquiv E).sum_comp]
  simp only [bondsEquiv, Equiv.coe_fn_mk, joint_eq_colorLaw G hJ, matching_window,
    mul_assoc, ← mul_sum]
  have hmass : 0 ≤ G.spinMass (activity J) σ := by
    unfold Network.spinMass
    exact prod_nonneg fun e _ ↦ add_nonneg
      (by split; exact activity_nonneg hJ e; exact le_rfl) zero_le_one
  refine mul_le_mul_of_nonneg_left ?_ hmass
  let p : Set.Icc (0 : ℝ) 1 := ⟨Mixing.openProb β, openProb_nonneg hβ.le, openProb_le_one _⟩
  have hp : 0 < p.val := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos
    (mul_pos zero_lt_two hβ)))
  rw [← Weight.expect_prob]
  refine expect_twoArm_boundary_le _ _ _ p _ ?_ S ?_ hp hd hL ?_ hv hn
  · intro e he
    obtain ⟨heM, heq⟩ := mem_filter.mp he
    unfold colorLaw
    rw [ite_eq_left heq]
    exact congrArg Weight.bernoulli (Subtype.ext (congrArg Mixing.openProb (hu e heM)))
  · intro e he
    have heM := (mem_filter.mp he).1
    simpa only [window, ite_eq_left heM] using hS e heM
  · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans hm

variable [Fintype V] (C : Type*) [Fintype C] [Nonempty C]

omit [Fintype E] [DecidableEq E] in
/-- In a uniformly colored bond configuration, any two vertices agree with
probability at least the reciprocal of the number of colors. -/
theorem joint_agree_lower {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) (A : Finset E) (x y : V) :
    G.fkMass v (Fintype.card C) A ≤ (Fintype.card C : ℝ) *
      ∑ σ : V → C, G.joint v σ A * (if σ x = σ y then (1 : ℝ) else 0) := by
  simp only [Network.joint, ite_mul, zero_mul]
  rw [G.sum_compatible A (fun σ : V → C ↦ Network.bondMass v A *
    (if σ x = σ y then (1 : ℝ) else 0))]
  simp only [Function.comp_apply, ← mul_sum]
  rw [Network.fkMass, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun e _ ↦ hv e)
  by_cases h : G.block A x = G.block A y
  · simp only [h, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
      Nat.cast_pow, Network.count]
    have hq : 1 ≤ Fintype.card C := Fintype.card_pos
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)
  rw [uniform_pair_count C _ _ h, Fintype.card_fun, Nat.cast_pow]
  exact le_rfl

omit [Fintype E] in
private theorem joint_count_lower {v : E → ℝ} (hv : ∀ e, 0 ≤ v e)
    (M A : Finset E) (D : Finset V) :
    G.fkMass v (Fintype.card C) A * ((twoArm G M D (M ∩ A)).card : ℝ) ≤
      (Fintype.card C : ℝ) * ∑ σ : V → C, G.joint v σ A *
        ((twoArm G (matching G M σ) D (M ∩ A)).card : ℝ) := by
  let F := twoArm G M D (M ∩ A)
  have hf (σ : V → C) :
      twoArm G (matching G M σ) D (M ∩ A) =
        F.filter fun e ↦ σ (G.src e) = σ (G.dst e) := by
    ext e
    simp only [F, matching, mem_filter, mem_twoArm]
    exact and_assoc.trans (and_congr_right' and_comm) |>.trans and_assoc.symm
  simp only [hf, natCast_card_filter, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ F, G.fkMass v (Fintype.card C) A := by simp [F, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun e _ ↦ ?_
      rw [← mul_sum]
      exact joint_agree_lower G C hv A (G.src e) (G.dst e)

include hJ hS hβ hu hd hL hm hv hn in
/-- Free FK two-arm bound for an integer number of colors, with the factor
of the cluster weight coming solely from the probability of color agreement. -/
theorem fk_twoArm_le_box :
    (G.fk (activity J) (activity_nonneg hJ) (Fintype.card C) (by positivity)).expect
      (fun A ↦ ((twoArm G M D (M ∩ A)).card : ℝ)) ≤
      Fintype.card C * (1 / Mixing.openProb β * edgeBound d L) := by
  let q : ℝ := Fintype.card C
  let B := 1 / Mixing.openProb β * edgeBound d L
  let μ := G.fk (activity J) (activity_nonneg hJ) q (by unfold q; positivity)
  rw [Weight.expect, smul_eq_mul, inv_mul_le_iff₀ μ.total_pos]
  simp only [smul_eq_mul]
  calc
    _ ≤ ∑ A, q * ∑ σ : V → C, G.joint (activity J) σ A *
        ((twoArm G (matching G M σ) D (M ∩ A)).card : ℝ) :=
      sum_le_sum fun A _ ↦ joint_count_lower G C (activity_nonneg hJ) M A D
    _ ≤ q * ∑ σ : V → C, G.spinMass (activity J) σ * B := by
      rw [← mul_sum, sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦
        joint_matching_le_box G hJ hS hβ hu hd hL hm hv hn σ) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← sum_mul, G.partition (activity J) C]
      exact mul_left_comm q μ.total B

include hJ hS hβ hu hd hL hm hv hn in
/-- The finite-box estimate of §4 in the FK–Ising normalization. -/
theorem isingFK_twoArm_le_box :
    (isingFK G J hJ).expect (fun A ↦ ((twoArm G M D (M ∩ A)).card : ℝ)) ≤
      2 * (1 / Mixing.openProb β * edgeBound d L) := by
  simpa only [isingFK, Bit, ZMod.card, Nat.cast_ofNat] using
    fk_twoArm_le_box G hJ hS hβ hu hd hL hm hv hn Bit

end StatMech.RandomCurrent.GGR
