module

public import StatMech.RandomCurrent.Mixing
public import StatMech.RandomCurrent.Spin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The single-edge Edwards–Sokal identity used to pass from energy
estimates in the current representation to FK local mixing. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent.Mixing

variable {V E : Type*} {J : E → ℝ}

/-- FK activities in the normalization of Ising interactions Jₑ σₓ σᵧ. -/
def activity (J : E → ℝ) (e : E) : ℝ := Real.exp (2 * J e) - 1

def openProb (t : ℝ) : ℝ := 1 - Real.exp (-(2 * t))

theorem activity_nonneg (hJ : ∀ e, 0 ≤ J e) (e : E) : 0 ≤ activity J e :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg zero_le_two (hJ e)))

theorem openProb_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ openProb t :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg zero_le_two ht)))

theorem openProb_le_one (t : ℝ) : openProb t ≤ 1 :=
  sub_le_self _ (Real.exp_pos _).le

private theorem spin_opposite {a b : Bit} (h : a ≠ b) : spin a * spin b = -1 := by
  have hbit : ∀ c : Bit, c = 0 ∨ c = 1 := by decide
  rcases hbit a with rfl | rfl <;> rcases hbit b with rfl | rfl <;> simp_all

variable [Fintype E] (G : Network V E)

theorem spinMass_eq (J : E → ℝ) (σ : V → Bit) :
    G.spinMass (activity J) σ = Real.exp (∑ e, J e) * spinWeight G J σ := by
  unfold Network.spinMass spinWeight
  rw [← Real.exp_add, ← sum_add_distrib, Real.exp_sum]
  refine prod_congr rfl ?_
  intro e _
  by_cases he : σ (G.src e) = σ (G.dst e)
  · simp [he, activity, two_mul]
  simp [he, spin_opposite he]

variable [DecidableEq E]

omit [Fintype E] in
private theorem joint_delete (v : E → ℝ) (σ : V → Bit) (A : Finset E) (e : E) :
    G.joint (Function.update v e 0) σ A =
      if e ∈ A then 0 else G.joint v σ A := by
  unfold Network.joint Network.bondMass
  by_cases he : e ∈ A
  · have hz : ∏ i ∈ A, Function.update v e 0 i = 0 :=
      prod_eq_zero he (Function.update_self e 0 v)
    simp [he, hz]
  have hprod : ∏ i ∈ A, Function.update v e 0 i = ∏ i ∈ A, v i := by
    exact prod_congr rfl fun i hi ↦ Function.update_of_ne (ne_of_mem_of_not_mem hi he) _ _
  simp [he, hprod]

private theorem spinMass_delete (J : E → ℝ) (σ : V → Bit) (e : E) :
    G.spinMass (activity J) σ - G.spinMass (Function.update (activity J) e 0) σ =
      G.spinMass (activity J) σ *
        (openProb (J e) / 2 * (1 + spin (σ (G.src e)) * spin (σ (G.dst e)))) := by
  let factor := fun (v : E → ℝ) i ↦
    (if σ (G.src i) = σ (G.dst i) then v i else 0) + 1
  let v := activity J
  let v' := Function.update v e 0
  have hprod : ∏ i ∈ univ.erase e, factor v' i = ∏ i ∈ univ.erase e, factor v i := by
    apply prod_congr rfl
    intro i hi
    simp [factor, v', Function.update_of_ne (mem_erase.mp hi).1]
  have he (w : E → ℝ) :
      G.spinMass w σ = factor w e * ∏ i ∈ univ.erase e, factor w i :=
    by
      rw [mul_prod_erase _ (factor w) (mem_univ e)]
      apply prod_congr rfl
      intro i _
      by_cases hi : σ (G.src i) = σ (G.dst i) <;> simp [hi, factor]
  rw [he v', he v, hprod]
  by_cases hs : σ (G.src e) = σ (G.dst e)
  · have hh : factor v e = Real.exp (2 * J e) := by simp [factor, v, activity, hs]
    have hz : factor v' e = 1 := by simp [factor, v']
    rw [hh, hz, hs, spin_mul_self, openProb, Real.exp_neg]
    have hn := (Real.exp_pos (2 * J e)).ne'
    field_simp
    ring
  simp [factor, hs, spin_opposite hs]

private theorem joint_open (J : E → ℝ) (σ : V → Bit) (e : E) :
    (∑ A, G.joint (activity J) σ A * (if e ∈ A then (1 : ℝ) else 0)) =
      G.spinMass (activity J) σ *
        (openProb (J e) / 2 * (1 + spin (σ (G.src e)) * spin (σ (G.dst e)))) := by
  rw [← spinMass_delete, ← G.sum_bonds, ← G.sum_bonds, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [joint_delete]
  by_cases he : e ∈ A <;> simp [he]

variable [Fintype V]

/-- The law at q = 2 on the same network and edge labels as the currents. -/
def isingFK (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) : Weight (Finset E) :=
  G.fk (activity J) (activity_nonneg hJ) 2 zero_lt_two

theorem potts_pair (hJ : ∀ e, 0 ≤ J e) (x y : V) :
    (G.potts (activity J) (activity_nonneg hJ) Bit).expect
      (fun σ ↦ spin (σ x) * spin (σ y)) = corr G J (pair x y) := by
  rw [corr_pair_eq_spin]
  change (∑ σ : V → Bit, G.spinMass (activity J) σ)⁻¹ *
    (∑ σ : V → Bit, G.spinMass (activity J) σ * (spin (σ x) * spin (σ y))) = _
  simp_rw [spinMass_eq, mul_assoc, ← mul_sum]
  rw [← div_eq_inv_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  congr 1
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The edge marginal is the conditional opening parameter times the
equal-spin probability. The formula includes zero couplings and loops. -/
theorem fk_marginal (hJ : ∀ e, 0 ≤ J e) (e : E) :
    marginal (isingFK G J hJ) e =
      openProb (J e) / 2 * (1 + corr G J (pair (G.src e) (G.dst e))) := by
  let μ := isingFK G J hJ
  let ν := G.potts (activity J) (activity_nonneg hJ) Bit
  have hs (A : Finset E) : ∑ σ : V → Bit, G.joint (activity J) σ A = μ.mass A := by
    rw [G.sum_spins]
    change G.fkMass _ (Fintype.card (ZMod 2)) A = G.fkMass _ 2 A
    simp [ZMod.card]
  let f := fun A : Finset E ↦ if e ∈ A then (1 : ℝ) else 0
  let g := fun σ : V → Bit ↦ spin (σ (G.src e)) * spin (σ (G.dst e))
  let c := openProb (J e) / 2
  have h := Weight.marginal_transfer μ ν (fun A σ ↦ G.joint (activity J) σ A)
    hs (G.sum_bonds _) f (fun σ ↦ c • (1 + g σ)) (fun σ ↦ joint_open G J σ e)
  rw [Weight.expect_smul, Weight.expect_add, Weight.expect_const, smul_eq_mul] at h
  have hp : ν.expect g = corr G J (pair (G.src e) (G.dst e)) :=
    potts_pair G hJ _ _
  rw [hp] at h
  refine Eq.trans ?_ h
  unfold marginal event
  congr 1
  funext A
  by_cases he : e ∈ A <;> simp [f, he]

/-- The energy comparison in Proposition D. Arbitrary boundary treatments
can be represented using different networks with the same edge labels. -/
theorem fk_marginal_gap {V' : Type*} [Fintype V'] (H : Network V' E) {K : E → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (e : E) (he : J e = K e) :
    marginal (isingFK G J hJ) e - marginal (isingFK H K hK) e =
      openProb (J e) / 2 *
        (corr G J (pair (G.src e) (G.dst e)) - corr H K (pair (H.src e) (H.dst e))) := by
  rw [fk_marginal, fk_marginal, he]
  ring

variable {W : Finset E} {δ : ℝ} {K : E → ℝ}

omit [Fintype E] [DecidableEq E] in
private theorem color_pair (x y : V) (A : Finset E) :
    G.colorMean A (fun σ : V → Bit ↦ spin (σ x) * spin (σ y)) =
      if G.Linked A x y then (1 : ℝ) else 0 := by
  unfold Network.colorMean
  simp only [Function.comp_apply, smul_eq_mul]
  split
  next h =>
    have he : G.block A x = G.block A y := h
    simp [he, Bit, ZMod.card, Network.count]
  next h =>
    let f := fun c : G.Cluster A → Bit ↦ spin (c (G.block A x)) * spin (c (G.block A y))
    let maskx := fun b : G.Cluster A ↦ if b = G.block A x then (1 : Bit) else 0
    have hne : G.block A y ≠ G.block A x := Ne.symm h
    have hf (c : G.Cluster A → Bit) : f (c + maskx) = -f c := by
      simp [f, maskx, spin_add, hne]
    have hs := Equiv.sum_comp (Equiv.addRight maskx) f
    change ∑ c, f (c + maskx) = ∑ c, f c at hs
    simp_rw [hf, sum_neg_distrib] at hs
    rw [show ∑ c, f c = 0 by linarith only [hs], mul_zero]

/-- The q = 2 connectivity–correlation identity including connections to a ghost. -/
theorem fk_linked (hJ : ∀ e, 0 ≤ J e) (x y : V) :
    event (isingFK G J hJ) (fun A ↦ G.Linked A x y) = corr G J (pair x y) := by
  rw [← potts_pair G hJ, G.edwards_sokal]
  simp_rw [color_pair]
  have hb : (Fintype.card Bit : ℝ) = 2 := by simp [Bit, ZMod.card]
  simp only [event, isingFK, hb]

omit [DecidableEq E] in
theorem isingFK_dominated (hK : ∀ e, 0 ≤ K e) (hJ : ∀ e, 0 ≤ J e) (hle : K ≤ J) :
    Dominated (isingFK G K hK) (isingFK G J hJ) := by
  have hact : activity K ≤ activity J :=
    fun e ↦ sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle e) zero_le_two)) le_rfl
  exact fk_dominated G (activity_nonneg hK) hact (show (1 : ℝ) ≤ 2 by norm_num)

/-- The single-edge comparison of Proposition D on any unchanged edge. -/
theorem ising_edge_bound (hK : ∀ e, 0 ≤ K e) (hJ : ∀ e, 0 ≤ J e)
    (hle : K ≤ J) (e : E) (hsame : K e = J e) (hδ : 0 ≤ δ)
    (henergy : corr G J (pair (G.src e) (G.dst e)) -
        corr G K (pair (G.src e) (G.dst e)) ≤ δ) :
    0 ≤ marginal (isingFK G J hJ) e - marginal (isingFK G K hK) e ∧
      marginal (isingFK G J hJ) e - marginal (isingFK G K hK) e ≤ δ / 2 := by
  constructor
  · exact sub_nonneg.mpr (isingFK_dominated G hK hJ hle _
      (monotone_event (P := fun A ↦ e ∈ A) (fun _ _ h ha ↦ Finset.mem_of_subset h ha)))
  rw [fk_marginal_gap G G hJ hK e hsame.symm]
  have hp := openProb_nonneg (hJ e)
  refine (mul_le_mul_of_nonneg_left henergy (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (openProb_le_one (J e)) hδ]

/-- Local mixing under changes to couplings outside the window, from a bound on
the energy gap at each observed edge. Stochastic comparison is automatic. -/
theorem ising_local_mixing {P : Finset E → Prop}
    (hK : ∀ e, 0 ≤ K e) (hJ : ∀ e, 0 ≤ J e) (hle : K ≤ J)
    (hsame : ∀ e ∈ W, K e = J e) (hl : Local W P) (hδ : 0 ≤ δ)
    (henergy : ∀ e ∈ W, corr G J (pair (G.src e) (G.dst e)) -
        corr G K (pair (G.src e) (G.dst e)) ≤ δ) :
    |event (isingFK G J hJ) P - event (isingFK G K hK) P| ≤ W.card * (δ / 2) :=
  local_mixing_uniform (isingFK_dominated G hK hJ hle) hl fun e he ↦
    (ising_edge_bound G hK hJ hle e (hsame e he) hδ (henergy e he)).2

/-- Direct finite-volume magnetization bound. Take g to be the ghost vertex
and K to be J with its ghost edges set to zero. In this use, the first term is a
free one-arm event at the smaller scale and the error uses only local energies. -/
theorem magnetization_le_arm {x g : V} {S U : Set V}
    (hK : ∀ e, 0 ≤ K e) (hJ : ∀ e, 0 ≤ J e) (hle : K ≤ J)
    (hsame : ∀ e ∈ W, K e = J e) (hδ : 0 ≤ δ)
    (henergy : ∀ e ∈ W, corr G J (pair (G.src e) (G.dst e)) -
        corr G K (pair (G.src e) (G.dst e)) ≤ δ)
    (hW : Window G W U S) (hx : x ∈ U) (hg : g ∉ U) :
    corr G J (pair x g) ≤
      event (isingFK G K hK) (fun A ↦ hits G x S (W ∩ A)) + W.card * (δ / 2) := by
  have hout : Disjoint U ({g} : Set V) := by simpa
  have ht := one_arm_transfer (isingFK_dominated G hK hJ hle)
    (fun e he ↦ (ising_edge_bound G hK hJ hle e (hsame e he) hδ (henergy e he)).2)
    hW hx hout
  rw [← fk_linked G hJ]
  have hh : hits G x {g} = (fun A ↦ G.Linked A x g) := by
    funext A
    simp [hits]
  rwa [hh] at ht

end StatMech.RandomCurrent.Mixing
