module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import StatMech.FK.Continuity.Critical
public import StatMech.FK.Continuity.Independent
public import StatMech.Percolation.LongRange.Main

/-!
# The transition for nearest neighbors

The random-cluster model with `q ≥ 1` lies between two independent percolations: it is dominated by
the one with the same couplings, and it dominates the one with the couplings divided by `q`. So the
critical point for nearest neighbors is positive and finite in dimension at least two. The last
theorem states the result at the critical point in terms of the edge parameter `p`.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
namespace StatMech.Network

attribute [-instance] Fintype.decidablePiFintype

/-! ## Comparison with independent percolation -/

section Compare
variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E) {q : ℝ}

/-- Independent edges with the activities `v / q` are dominated by the random-cluster model with the
activities `v`. -/
theorem chance_one_le {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) {P : Finset E → Prop}
    (hP : Monotone P) :
    chance (G.fk (fun e ↦ v e / q) (fun e ↦ div_nonneg (hv e) (zero_le_one.trans hq)) 1
        zero_lt_one) P ≤ chance (G.fk v hv q (zero_lt_one.trans_le hq)) P := by
  have hq₀ := zero_lt_one.trans_le hq
  refine Weight.expect_holley _ _ (fun A B ↦ ?_) (monotone_indicator hP)
  change bondMass (fun e ↦ v e / q) A * 1 ^ G.count A * (bondMass v B * q ^ G.count B) ≤
    bondMass (fun e ↦ v e / q) (A ∩ B) * 1 ^ G.count (A ∩ B) *
      (bondMass v (A ∪ B) * q ^ G.count (A ∪ B))
  have hdiv : ∀ A, bondMass (fun e ↦ v e / q) A = bondMass v A / q ^ #A := fun A ↦ by
    simp only [bondMass, prod_div_distrib, prod_const]
  have hprod : bondMass v (A ∩ B) * bondMass v (A ∪ B) = bondMass v A * bondMass v B := by
    rw [mul_comm]
    exact prod_union_inter
  have hM : 0 ≤ bondMass v A * bondMass v B :=
    mul_nonneg (prod_nonneg fun e _ ↦ hv e) (prod_nonneg fun e _ ↦ hv e)
  have hcount : G.count B + #(A ∩ B) ≤ G.count (A ∪ B) + #A := by
    have h₁ := G.count_le_add_card B (A \ B)
    have h₂ := card_inter_add_card_sdiff A B
    rw [union_sdiff_self_eq_union, union_comm] at h₁
    omega
  have hpow : q ^ G.count B * q ^ #(A ∩ B) ≤ q ^ G.count (A ∪ B) * q ^ #A := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hq hcount
  rw [hdiv, hdiv, one_pow, one_pow, mul_one, mul_one]
  calc bondMass v A / q ^ #A * (bondMass v B * q ^ G.count B)
      = bondMass v A * bondMass v B * (q ^ G.count B / q ^ #A) := by ring
    _ ≤ bondMass v A * bondMass v B * (q ^ G.count (A ∪ B) / q ^ #(A ∩ B)) :=
        mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (pow_pos hq₀ _) (pow_pos hq₀ _)).mpr hpow) hM
    _ = _ := by rw [← hprod]; ring

end Compare

section Volumes
variable {V : Type*} {J : Sym2 V → ℝ≥0} {q : ℝ}

theorem monotone_toOutside (x : V) (Λ : Finset V) : Monotone fun A : Finset (Λ.sym2 ⊕ Λ) ↦
    ∃ y : Λ, y.val = x ∧ (wiredBoxNet Λ).Linked A (some y) none :=
  fun _ _ hAB ⟨y, hy, hl⟩ ↦ ⟨y, hy, linked_mono _ _ hAB hl⟩

/-- For `q ≥ 1` the wired measure is dominated by independent percolation with the same
couplings. -/
theorem wiredTheta_le_one (hq : 1 ≤ q) (x : V) :
    wiredTheta J q (zero_lt_one.trans_le hq) x ≤ wiredTheta J 1 zero_lt_one x :=
  ciInf_mono ⟨0, Set.forall_mem_range.mpr fun _ ↦ chance_nonneg _ _⟩ fun Λ ↦
    (wiredBoxNet Λ.val).fk_stochastic_mono _ le_rfl le_rfl hq
      (monotone_indicator (monotone_toOutside x Λ.val))

theorem exp_sub_one_le {q : ℝ} (hq : 1 ≤ q) (t : ℝ) :
    Real.exp t - 1 ≤ (Real.exp (q * t) - 1) / q := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ Real.exp t - 1 by linarith [Real.exp_pos t]) hq
  rw [add_sub_cancel, ← Real.exp_mul, mul_comm t q] at h
  rw [le_div_iff₀ (zero_lt_one.trans_le hq)]
  linarith

/-- For `q ≥ 1` the wired measure dominates independent percolation with the couplings divided by
`q`. -/
theorem wiredTheta_one_le {q : ℝ≥0} (hq : (1 : ℝ) ≤ q) (x : V) :
    wiredTheta J 1 zero_lt_one x ≤ wiredTheta (q • J) q (zero_lt_one.trans_le hq) x := by
  refine ciInf_mono ⟨0, Set.forall_mem_range.mpr fun _ ↦ chance_nonneg _ _⟩ fun Λ ↦ ?_
  have hP := monotone_toOutside x Λ.val
  refine le_trans ?_ (chance_one_le (wiredBoxNet Λ.val) _ hq hP)
  refine chance_fk_mono _ _ (fun e ↦ ?_) le_rfl hP
  rcases e with e | y
  · exact exp_sub_one_le hq (J e)
  · refine (exp_sub_one_le hq _).trans_eq ?_
    rw [← tsum_mul_left]
    rfl

end Volumes

/-! ## Nearest neighbors -/

variable {d : ℕ} {q : ℝ}

/-- The coupling `1` for each pair of nearest neighbors in `ℤ^d`. -/
def nearest (d : ℕ) : Sym2 (Fin d → ℤ) → ℝ≥0 :=
  Sym2.lift ⟨fun x y ↦ if ∑ i, |x i - y i| = 1 then 1 else 0, fun x y ↦ by
    simp only [abs_sub_comm]⟩

theorem nearest_mk (x y : Fin d → ℤ) :
    nearest d s(x, y) = if ∑ i, |x i - y i| = 1 then 1 else 0 := rfl

theorem nearest_add (a x y : Fin d → ℤ) : nearest d s(x + a, y + a) = nearest d s(x, y) := by
  simp only [nearest_mk, Pi.add_apply, add_sub_add_right_eq_sub]

theorem nearest_finite (x : Fin d → ℤ) : {y | nearest d s(x, y) ≠ 0}.Finite := by
  refine (Set.finite_Icc (x - 1) (x + 1)).subset fun y hy ↦ ?_
  have hsum : ∑ i, |x i - y i| = 1 := by
    by_contra h
    exact hy (ite_eq_right h)
  have h : ∀ i, |x i - y i| ≤ 1 := fun i ↦
    (single_le_sum (f := fun i ↦ |x i - y i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans_eq hsum
  exact ⟨fun i ↦ by have := abs_le.mp (h i); simp only [Pi.sub_apply, Pi.one_apply]; omega,
    fun i ↦ by have := abs_le.mp (h i); simp only [Pi.add_apply, Pi.one_apply]; omega⟩

theorem nearest_single {i : Fin d} {n : ℤ} (hn : |n| = 1) (x : Fin d → ℤ) :
    0 < nearest d s(x, x + Pi.single i n) := by
  have : ∑ j, |x j - (x + Pi.single i n : Fin d → ℤ) j| = 1 := by
    rw [sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      fun h ↦ absurd (mem_univ i) h]
    simpa using hn
  rw [nearest_mk, ite_eq_left this]
  exact zero_lt_one

/-- The lattice is connected by steps between nearest neighbors. -/
theorem nearest_connected (x y : Fin d → ℤ) :
    Relation.ReflTransGen (fun a b ↦ 0 < nearest d s(a, b)) x y := by
  let S : (Fin d → ℤ) → Prop := fun z ↦
    ∀ x, Relation.ReflTransGen (fun a b ↦ 0 < nearest d s(a, b)) x (x + z)
  have hadd : ∀ a b, S a → S b → S (a + b) := fun a b ha hb x ↦ by
    rw [← add_assoc]
    exact (ha x).trans (hb _)
  have hzero : S 0 := fun x ↦ by
    rw [add_zero]
  have hone : ∀ (i : Fin d) (n : ℤ), |n| = 1 → S (Pi.single i n) := fun i n hn x ↦
    .single (nearest_single hn x)
  have hsingle : ∀ (i : Fin d) (n : ℤ), S (Pi.single i n) := by
    intro i n
    induction n using Int.induction_on with
    | zero =>
      rw [Pi.single_zero]
      exact hzero
    | succ n ih =>
      rw [Pi.single_add]
      exact hadd _ _ ih (hone i 1 (by norm_num))
    | pred n ih =>
      rw [sub_eq_add_neg, Pi.single_add]
      exact hadd _ _ ih (hone i (-1) (by norm_num))
  have h : S (y - x) := by
    rw [← univ_sum_single (y - x)]
    exact sum_induction _ S hadd hzero fun i _ ↦ hsingle i _
  simpa only [add_sub_cancel] using h x

/-! ## Existence of the transition -/

open Peapods.LongRange

/-- Nearest-neighbor percolation as a kernel. -/
def nearestKernel (d : ℕ) : Kernel d where
  J x := nearest d s(x, 0)
  nonneg _ := NNReal.coe_nonneg _
  even x := by
    simp only [nearest_mk, Pi.neg_apply, Pi.zero_apply, sub_zero, abs_neg]
  summable := by
    refine summable_of_hasFiniteSupport ((nearest_finite (0 : Fin d → ℤ)).subset fun x hx ↦ ?_)
    rw [Set.mem_ofPred_eq, Sym2.eq_swap]
    exact fun h ↦ hx (NNReal.coe_eq_zero.mpr h)

theorem smul_nearest (β : ℝ≥0) : β • nearest d = kernelCoupling (nearestKernel d) β := by
  funext e
  induction e using Sym2.ind with
  | _ x y =>
    refine NNReal.eq ?_
    rw [coe_kernelCoupling _ β.coe_nonneg, Kernel.pairWeight_mk]
    change (β : ℝ) * nearest d s(x, y) = β * nearest d s(x - y, 0)
    rw [← nearest_add (-y) x y, add_neg_cancel, sub_eq_add_neg]

theorem wiredTheta_nearest_one (β : ℝ≥0) :
    wiredTheta (β • nearest d) 1 zero_lt_one 0 = (nearestKernel d).theta β := by
  rw [smul_nearest]
  exact wiredTheta_one _ β.coe_nonneg

theorem nearestKernel_unitAt {k : ℕ} (hk : k < d) : 0 < (nearestKernel d).J (unitAt k) := by
  have h := nearest_single (i := ⟨k, hk⟩) (n := 1) (by norm_num) (0 : Fin d → ℤ)
  have hu : (unitAt k : Vertex d) = 0 + Pi.single ⟨k, hk⟩ 1 := by
    funext i
    rw [zero_add, Pi.single_apply]
    simp only [unitAt, Fin.ext_iff]
  change (0 : ℝ) < nearest d s(unitAt k, 0)
  rw [hu, Sym2.eq_swap]
  exact NNReal.coe_pos.mpr h

/-- The transition exists for every `q ≥ 1` in dimension at least two. -/
theorem wiredCritical_nearest_pos (hd : 2 ≤ d) (hq : 1 ≤ q) :
    0 < wiredCritical (nearest d) q (zero_lt_one.trans_le hq) 0 ∧
      ∃ β : ℝ≥0, 0 < wiredTheta (β • nearest d) q (zero_lt_one.trans_le hq) 0 := by
  have h₀ := nearestKernel_unitAt (d := d) (k := 0) (by omega)
  obtain ⟨β, hβ, hθ⟩ := (nearestKernel d).exists_supercritical hd h₀
    (nearestKernel_unitAt (by omega))
  have hsum : 0 < ∑' z, (nearestKernel d).J z :=
    (nearestKernel d).summable.tsum_pos (nearestKernel d).nonneg _ h₀
  have hc := (nearestKernel d).critical_pos ⟨β, hβ, hθ⟩ hsum
  have hex : ∃ β : ℝ≥0, 0 < wiredTheta (β • nearest d) q (zero_lt_one.trans_le hq) 0 := by
    lift β to ℝ≥0 using hβ
    lift q to ℝ≥0 using zero_le_one.trans hq
    refine ⟨q * β, ?_⟩
    rw [mul_smul]
    rw [← wiredTheta_nearest_one] at hθ
    exact hθ.trans_le (wiredTheta_one_le hq 0)
  refine ⟨(Real.toNNReal_pos.mpr hc).trans_le (le_csInf hex fun β hβ ↦ ?_), hex⟩
  refine Real.toNNReal_le_iff_le_coe.mpr ((nearestKernel d).critical_le β.coe_nonneg ?_)
  rw [← wiredTheta_nearest_one]
  exact hβ.trans_le (wiredTheta_le_one hq 0)

/-! ## The edge parameter -/

/-- The wired probability of an infinite cluster at the origin of `ℤ^d`, if every pair of nearest
neighbors has the edge parameter `p ∈ [0, 1)`. The coupling is `-log (1 - p)`, so the activity is
`p / (1 - p)`. -/
def edgeTheta (d : ℕ) (q : ℝ) (hq : 0 < q) (p : ℝ) : ℝ :=
  wiredTheta ((-Real.log (1 - p)).toNNReal • nearest d) q hq 0

/-- The critical edge parameter. -/
def edgeCritical (d : ℕ) (q : ℝ) (hq : 0 < q) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Ico 0 1 ∧ 0 < edgeTheta d q hq p}

theorem toNNReal_neg_log (β : ℝ≥0) :
    (-Real.log (1 - (1 - Real.exp (-β)))).toNNReal = β := by
  rw [sub_sub_cancel, Real.log_exp, neg_neg, Real.toNNReal_coe]

/-- The critical edge parameter is `1 - exp (-β)` at the critical `β`. -/
theorem edgeCritical_eq (hq : 0 < q) (h : ∃ β : ℝ≥0, 0 < wiredTheta (β • nearest d) q hq 0) :
    edgeCritical d q hq = 1 - Real.exp (-(wiredCritical (nearest d) q hq 0 : ℝ)) := by
  let g : ℝ≥0 → ℝ := fun β ↦ 1 - Real.exp (-(β : ℝ))
  have hg : Continuous g := by fun_prop
  have hmono : Monotone g := fun a b hab ↦
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hab))) 1
  have himage : {p : ℝ | p ∈ Set.Ico 0 1 ∧ 0 < edgeTheta d q hq p} =
      g '' {β : ℝ≥0 | 0 < wiredTheta (β • nearest d) q hq 0} := by
    ext p
    constructor
    · rintro ⟨⟨h₀, h₁⟩, hp⟩
      refine ⟨_, hp, ?_⟩
      have hlog : 0 ≤ -Real.log (1 - p) :=
        neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
      change 1 - Real.exp (-((-Real.log (1 - p)).toNNReal : ℝ)) = p
      rw [Real.coe_toNNReal _ hlog, neg_neg, Real.exp_log (by linarith), sub_sub_cancel]
    · rintro ⟨β, hβ, rfl⟩
      have h₁ : Real.exp (-(β : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr β.coe_nonneg)
      refine ⟨⟨sub_nonneg.mpr h₁, sub_lt_self _ (Real.exp_pos _)⟩, ?_⟩
      change 0 < wiredTheta ((-Real.log (1 - (1 - Real.exp (-β)))).toNNReal • nearest d) q hq 0
      rwa [toNNReal_neg_log]
  rw [edgeCritical, himage]
  have hne : {β : ℝ≥0 | 0 < wiredTheta (β • nearest d) q hq 0}.Nonempty := h
  exact (hmono.map_csInf_of_continuousAt hg.continuousAt hne).symm

/-- **Theorem 1.1 of Wu and Yang**, with `q = 1` included. For the nearest-neighbor random-cluster
model on `ℤ^d` with `d ≥ 3` and `1 ≤ q < 2` the critical parameter lies strictly between `0` and
`1`, the wired measure has no infinite cluster there, and the probability of an infinite cluster is
continuous there. -/
theorem edgeTheta_critical (hd : 3 ≤ d) (hq : 1 ≤ q) (hq₂ : q < 2) :
    edgeCritical d q (zero_lt_one.trans_le hq) ∈ Set.Ioo 0 1 ∧
      edgeTheta d q (zero_lt_one.trans_le hq) (edgeCritical d q (zero_lt_one.trans_le hq)) = 0 ∧
      ContinuousAt (edgeTheta d q (zero_lt_one.trans_le hq))
        (edgeCritical d q (zero_lt_one.trans_le hq)) := by
  have hq₀ := zero_lt_one.trans_le hq
  obtain ⟨hpos, hex⟩ := wiredCritical_nearest_pos (d := d) (by omega) hq
  rw [edgeCritical_eq hq₀ hex]
  set b := wiredCritical (nearest d) q hq₀ 0
  have hb : Real.exp (-(b : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (NNReal.coe_pos.mpr hpos))
  refine ⟨⟨sub_pos.mpr hb, sub_lt_self _ (Real.exp_pos _)⟩, ?_, ?_⟩
  · rw [edgeTheta, toNNReal_neg_log]
    exact wiredTheta_critical_eq_zero hd nearest_add nearest_finite nearest_connected hq hq₂ 0
  · have hθ := continuousAt_wiredTheta_critical hd nearest_add nearest_finite nearest_connected hq
      hq₂ (0 : Fin d → ℤ)
    have hf : ContinuousAt (fun p : ℝ ↦ (-Real.log (1 - p)).toNNReal)
        (1 - Real.exp (-(b : ℝ))) := by
      refine continuous_real_toNNReal.continuousAt.comp (ContinuousAt.neg ?_)
      refine ContinuousAt.log (by fun_prop) ?_
      rw [sub_sub_cancel]
      exact (Real.exp_pos _).ne'
    refine ContinuousAt.comp (f := fun p : ℝ ↦ (-Real.log (1 - p)).toNNReal)
      (g := fun β : ℝ≥0 ↦ wiredTheta (β • nearest d) q hq₀ 0) ?_ hf
    rw [toNNReal_neg_log]
    exact hθ

end StatMech.Network
