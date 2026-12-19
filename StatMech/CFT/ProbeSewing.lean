module

public import StatMech.CFT.Correlations
public import StatMech.Analysis.Coefficients
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Finset.Max

/-!
# Sphere coefficients from ordered two-spin probes

In a common chart the scalar moments at separated configurations determine the block
coefficients. A triangular family of leading-term tests suffices, even when lower families
have descendants at the target power. The normalization uses a reflected four-spin chart.
The incoming metric used at a cut can have a phase.

The analytic input is the ordinary spin block expansions in the specified charts. We
construct the normalized coefficients from these expansions and derive sewing for cuts
through one-dimensional multiplicity spaces. No lattice limit of coincident spins is used.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace StatMech.ThreeState.ProbeSewing

variable {F G : Correlations} {n : ℕ} {I : Type*}

section Blocks
variable {ι : Type*} [Fintype ι]

/-- The comb induction step. Paths sharing their first edge can have the same
leading order. After stripping the least surviving order, their leading functions
are independent on the smaller tree. Powers are integral on the ramified cover. -/
theorem independent_of_pair_limits {X Y : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (block : Sigma κ → X → ℂ) (tail : ∀ i, κ i → Y → ℂ)
    (order : ι → ℤ) (hinj : Function.Injective order)
    (pair : Y → ℂ → X) (hi : ∀ i, LinearIndependent ℂ (tail i))
    (leading : ∀ i (k : κ i) y, Tendsto
      (fun z : ℂ ↦ block ⟨i, k⟩ (pair y z) / z ^ order i) (𝓝[≠] 0) (𝓝 (tail i k y))) :
    LinearIndependent ℂ block := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha p
  by_contra hp
  let S := univ.filter fun i ↦ ∃ k, a ⟨i, k⟩ ≠ 0
  have hs : S.Nonempty := ⟨p.1, mem_filter.mpr ⟨mem_univ _, p.2, hp⟩⟩
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image order hs
  obtain ⟨k, hk⟩ := (mem_filter.mp hj).2
  apply hk
  refine Fintype.linearIndependent_iff.mp (hi j) (fun l ↦ a ⟨j, l⟩) ?_ k
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have ht (i : ι) (l : κ i) : Tendsto
      (fun z : ℂ ↦ a ⟨i, l⟩ * block ⟨i, l⟩ (pair y z) / z ^ order j)
      (𝓝[≠] 0) (𝓝 (if i = j then a ⟨i, l⟩ * tail i l y else 0)) := by
    by_cases he : i = j
    · subst i
      simpa only [ite_true, mul_div_assoc] using (leading j l y).const_mul (a ⟨j, l⟩)
    rw [ite_eq_right he]
    by_cases hz : a ⟨i, l⟩ = 0
    · simp [hz]
    have hd : 0 < order i - order j := sub_pos.mpr (lt_of_le_of_ne
      (hmin i (mem_filter.mpr ⟨mem_univ _, l, hz⟩)) (hinj.ne (Ne.symm he)))
    have hid : Tendsto id (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hpow := hid.zpow₀ (order i - order j) (.inr hd.le)
    rw [zero_zpow _ hd.ne'] at hpow
    have h := ((leading i l y).mul hpow).const_mul (a ⟨i, l⟩)
    rw [mul_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz'
    have hn : z ≠ 0 := hz'
    rw [id_eq, zpow_sub₀ hn, div_mul_div_cancel₀ (zpow_ne_zero _ hn), mul_div_assoc]
  have hsum := tendsto_finsetSum univ fun i _ ↦ tendsto_finsetSum univ fun l _ ↦ ht i l
  simp only [← ite_sum_zero, sum_ite_eq', mem_univ, ite_true] at hsum
  refine tendsto_nhds_unique (hsum.congr' ?_) (tendsto_const_nhds (x := (0 : ℂ)))
  filter_upwards with z
  have hz := congrFun ha (pair y z)
  simp only [Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz
  simp only [← sum_div, hz, zero_div]

/-- On a connected analytic chart, independence detected near a fusion boundary
gives independent germs in the interior. -/
theorem independent_at {U : Set (Fin n → ℂ)} {z : Fin n → ℂ} (hU : IsPreconnected U)
    (hz : z ∈ U) (L : ι → (Fin n → ℂ) → ℂ) (hl : ∀ i, AnalyticOnNhd ℂ (L i) U)
    (hi : LinearIndependent ℂ (fun i (x : U) ↦ L i x)) : IndependentAt L z := by
  intro a ha
  have hf : AnalyticOnNhd ℂ (fun x ↦ ∑ i, a i * L i x) U := fun x hx ↦
    univ.analyticAt_fun_sum fun i _ ↦ analyticAt_const.mul (hl i x hx)
  apply Fintype.linearIndependent_iff.mp hi a
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz ha x.property

/-- Polarize the physical slice, then use the independent germs in each chirality.
This avoids mistaking equal total energies for equal joint channels. -/
theorem joint_independent {κ : Type*} [Fintype κ] {D : Set (Fin n → ℂ)}
    {z : Fin n → ℂ} (hd : D ∈ 𝓝 z) (L : ι → (Fin n → ℂ) → ℂ)
    (R : κ → (Fin n → ℂ) → ℂ) (hl : ∀ i, AnalyticAt ℂ (L i) z)
    (hr : ∀ j, AnalyticAt ℂ (R j) (star z)) (hi : IndependentAt L z)
    (hj : IndependentAt R (star z)) :
    LinearIndependent ℂ (fun p : ι × κ ↦ fun x : D ↦ L p.1 x * R p.2 (star x.val)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha p
  let f (x : Fin n → ℂ) (j : κ) := ∑ i, a (i, j) * L i x
  have hf (j) : AnalyticAt ℂ (fun x ↦ f x j) z :=
    univ.analyticAt_fun_sum fun i _ ↦ analyticAt_const.mul (hl i)
  have he : ∀ᶠ x in 𝓝 z, ∑ j, f x j * R j (star x) = 0 := by
    filter_upwards [hd] with x hx
    have h := congrFun ha ⟨x, hx⟩
    simpa only [f, sum_mul, Fintype.sum_prod_type_right, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, mul_assoc] using h
  exact hi (fun i ↦ a (i, p.2)) ((extract_real hf hr hj he).mono fun _ h ↦ h p.2) p.1

end Blocks

/-- One coordinate in a joint path basis. A forbidden channel has no slot
and contributes zero, even if the entire block space is empty. -/
structure Chart (n : ℕ) where
  spin : Fin n → Bool
  domain : Set (Fin n → ℂ)
  separated : ∀ x ∈ domain, Function.Injective x
  dim : ℕ
  block : Fin dim → domain → ℂ
  independent : LinearIndependent ℂ block
  slot : Option (Fin dim)

/-- The spin moment expands in this chart and the requested coordinate equals `c`. -/
def Chart.Reads (C : Chart n) (F : Correlations) (c : ℂ) : Prop :=
  ∃ a : Fin C.dim → ℂ, (fun x : C.domain ↦ F n C.spin x) = ∑ i, a i • C.block i ∧
    C.slot.elim 0 a = c

variable {C : Chart n} {c e : ℂ}

theorem Chart.Reads.transfer (hc : C.Reads F c) (h : Agree F G n) : C.Reads G c := by
  obtain ⟨a, ha, he⟩ := hc
  refine ⟨a, ?_, he⟩
  rw [← ha]
  exact funext fun x ↦ (h C.spin x (C.separated x x.property)).symm

theorem Chart.Reads.eq (hc : C.Reads F c) (he : C.Reads G e) (h : Agree F G n) : c = e := by
  obtain ⟨a, ha, rfl⟩ := hc.transfer h
  obtain ⟨b, hb, rfl⟩ := he
  have he : a = b := funext (Fintype.linearIndependent_iffₛ.mp C.independent a b (ha.symm.trans hb))
  rw [he]

theorem Chart.Reads.zero_of_absent (hc : C.Reads F c) (h : C.slot = none) : c = 0 := by
  obtain ⟨a, _, rfl⟩ := hc
  rw [h]
  rfl

/-- Fix the pair frames and one coordinate in each external tree. Varying the charts
allows arbitrary trees, positions and channels. -/
structure Probes (I : Type*) where
  metric : I → Chart 4
  tree : ∀ n, (Fin n → I) → Chart (2 * n)

/-- The reflected and external coefficients in the ordinary spin expansions. -/
structure Realization (P : Probes I) (F : Correlations) where
  norm : I → ℝ
  nonneg : ∀ i, 0 ≤ norm i
  primary : ∀ n, (Fin n → I) → ℂ
  reflected : ∀ i, (P.metric i).Reads F ↑(norm i ^ 2)
  projected : ∀ n x, (P.tree n x).Reads F ((∏ j, (norm (x j) : ℂ)) * primary n x)

variable {P : Probes I}

/-- Existence only needs positive reflected entries and ordinary spin expansions.
The tree coefficients may vanish. -/
theorem Probes.exists_realization (P : Probes I) (F : Correlations)
    (reflected : ∀ i, ∃ r : ℝ, 0 < r ∧ (P.metric i).Reads F r)
    (projected : ∀ n x, ∃ c, (P.tree n x).Reads F c) :
    ∃ A : Realization P F, ∀ i, A.norm i ≠ 0 := by
  choose r hr hm using reflected
  choose a ha using projected
  let u (i : I) := Real.sqrt (r i)
  have hu (i) : 0 < u i := Real.sqrt_pos.mpr (hr i)
  refine ⟨⟨u, fun i ↦ (hu i).le, fun n x ↦ a n x / ∏ j, (u (x j) : ℂ), ?_, ?_⟩,
    fun i ↦ (hu i).ne'⟩
  · intro i
    simpa only [u, Real.sq_sqrt (hr i).le] using hm i
  · intro n x
    have hn : (∏ j, (u (x j) : ℂ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr (hu _).ne'
    rw [mul_div_cancel₀ _ hn]
    exact ha n x

namespace Realization

variable (A : Realization P F) (B : Realization P G)

/-- Construct the normalized tensors on the second hierarchy without assuming
bulk products or even block expansions for it. -/
def transfer (h : ∀ n, Agree F G n) : Realization P G where
  norm := A.norm
  nonneg := A.nonneg
  primary := A.primary
  reflected i := (A.reflected i).transfer (h 4)
  projected n x := (A.projected n x).transfer (h _)

theorem norm_eq (h : Agree F G 4) : A.norm = B.norm := by
  funext i
  exact (sq_eq_sq₀ (A.nonneg i) (B.nonneg i)).mp
    (Complex.ofReal_injective ((A.reflected i).eq (B.reflected i) h))

theorem primary_eq_at (h₄ : Agree F G 4) (h : Agree F G (2 * n))
    (ha : ∀ i, A.norm i ≠ 0) (x : Fin n → I) : A.primary n x = B.primary n x := by
  have he := (A.projected n x).eq (B.projected n x) h
  rw [← A.norm_eq B h₄] at he
  exact mul_left_cancel₀ (prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr (ha _)) he

/-- One matched choice of reflected frames identifies every normalized primary tensor. -/
theorem primary_eq (h : ∀ n, Agree F G n) (ha : ∀ i, A.norm i ≠ 0) :
    A.primary = B.primary := by
  funext n x
  exact A.primary_eq_at B (h 4) (h _) ha x

/-- A normalized three-leg entry requires just the six-spin projection and the three
reflected probe norms. -/
theorem triple (ha : ∀ i, A.norm i ≠ 0) (x : Fin 3 → I)
    (hc : (P.tree 3 x).Reads F c) :
    A.primary 3 x = c / (↑(A.norm (x 0)) * ↑(A.norm (x 1)) * ↑(A.norm (x 2))) := by
  have he := (A.projected 3 x).eq hc (fun _ _ _ ↦ rfl)
  have hn (j) : (A.norm (x j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha _)
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (hn 0) (hn 1)) (hn 2)), mul_comm]
  simpa [Fin.prod_univ_succ, mul_assoc] using he

variable {m : ℕ}

/-- External pair normalizations in a fixed radial frame. -/
def scale (x : Fin n → I) : ℂ := ∏ j, (A.norm (x j) : ℂ)

theorem scale_ne (ha : ∀ i, A.norm i ≠ 0) (x : Fin n → I) : A.scale x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ Complex.ofReal_ne_zero.mpr (ha _)

/-- The two extra legs are incoming. Keep the inverse metric even when both
reflected norms are positive. -/
def channel (x : Fin n → I) (y : Fin m → I) (i j : I) : ℂ :=
  A.primary (n + 1) (Fin.snoc x i) * A.primary (m + 1) (Fin.cons j y) /
    A.primary 2 ![j, i]

end Realization

variable {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- On a multiplicity line, the ratio measured using a single dual probe gives
the relative normalization against *every* exterior test. -/
theorem probe_ratio (hd : Module.finrank ℂ M = 1) (p v : M) (q t : M →ₗ[ℂ] ℂ)
    (hq : q p ≠ 0) : t v = q v * t p / q p := by
  have hp : p ≠ 0 := fun he ↦ hq (by rw [he, map_zero])
  obtain ⟨z, rfl⟩ := exists_smul_eq_of_finrank_eq_one hd hp v
  rw [eq_div_iff hq, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- An ordinary spin cut with the same side vectors in four different lists of
leaves. The two short sides are the ket and bra probes. No factorization of the
normalized bulk entries is included. -/
structure Cut (P : Probes I) (F : Correlations) (x : Fin n → I) (y : Fin m → I)
    (i j : I) (M : Type*) [AddCommGroup M] [Module ℂ M] where
  line : Module.finrank ℂ M = 1
  left : M
  right : M →ₗ[ℂ] ℂ
  ket : M
  bra : M →ₗ[ℂ] ℂ
  overlap : bra ket ≠ 0
  whole : Chart (2 * (n + m))
  full : whole.Reads F (right left)
  first : (P.tree (n + 1) (Fin.snoc x i)).Reads F (bra left)
  second : (P.tree (m + 1) (Fin.cons j y)).Reads F (right ket)
  paired : (P.tree 2 ![j, i]).Reads F (bra ket)

namespace Cut

variable {x : Fin n → I} {y : Fin m → I} {i j : I}
  (K : Cut P F x y i j M) (A : Realization P F)

include K in
theorem metric_ne : A.primary 2 ![j, i] ≠ 0 := by
  have he := K.paired.eq (A.projected 2 ![j, i]) (fun _ _ _ ↦ rfl)
  exact right_ne_zero_of_mul (he ▸ K.overlap : (∏ k, (A.norm (![j, i] k) : ℂ)) *
    A.primary 2 ![j, i] ≠ 0)

/-- Sewing at a fixed joint label and charge, including the case of vanishing
side entries. Nonzero probe overlap suffices. -/
theorem sew : K.whole.Reads F (A.scale x * A.scale y * A.channel x y i j) := by
  have hl := K.first.eq (A.projected _ _) (fun _ _ _ ↦ rfl)
  have hr := K.second.eq (A.projected _ _) (fun _ _ _ ↦ rfl)
  have hm := K.paired.eq (A.projected _ _) (fun _ _ _ ↦ rfl)
  rw [Fin.prod_univ_castSucc] at hl
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hl
  rw [Fin.prod_univ_succ] at hr
  simp only [Fin.cons_zero, Fin.cons_succ] at hr
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  have hu : (A.norm j : ℂ) * ↑(A.norm i) ≠ 0 :=
    left_ne_zero_of_mul (hm ▸ K.overlap : (A.norm j : ℂ) * ↑(A.norm i) *
      A.primary 2 ![j, i] ≠ 0)
  have he : K.right K.left = A.scale x * A.scale y * A.channel x y i j := by
    rw [probe_ratio K.line K.ket K.left K.bra K.right K.overlap, hl, hr, hm]
    unfold Realization.scale Realization.channel
    rw [← mul_div_assoc, ← mul_div_mul_left _ (A.primary 2 ![j, i]) hu]
    congr 1
    ring
  exact he ▸ K.full

include K in
/-- The criterion needed to transport nonvanishing under a change of cut. -/
theorem channel_ne_iff : A.channel x y i j ≠ 0 ↔
    A.primary (n + 1) (Fin.snoc x i) ≠ 0 ∧ A.primary (m + 1) (Fin.cons j y) ≠ 0 := by
  simp [Realization.channel, K.metric_ne A]

/-- A cut calculation on just one side of the comparison gives the full channel
coefficient on the other, including its normalization. -/
theorem identify (h : ∀ k, Agree F G k) (ha : ∀ i, A.norm i ≠ 0)
    (hc : K.whole.Reads G (A.scale x * A.scale y * c)) : c = A.channel x y i j :=
  mul_left_cancel₀ (mul_ne_zero (A.scale_ne ha x) (A.scale_ne ha y))
    ((K.sew A).eq hc (h _)).symm

end Cut

namespace Realization

variable [Fintype I] (A : Realization P F) (B : Realization P G)
  (x : Fin n → I) (y : Fin m → I) (dual : I → I)

/-- Contract a finite set of admissible internal labels against joint blocks.
For a forbidden channel the corresponding term can be zero. -/
def sewn (block : I → ℂ) : ℂ := ∑ i, A.channel x y i (dual i) * block i

/-- Convergence of the chiral matrix elements passes to the sewn amplitude. -/
theorem sewn_hasSum {D : Type*} {term : I → D → ℂ} {block : I → ℂ}
    (conv : ∀ i, HasSum (term i) (block i)) :
    HasSum (fun k ↦ A.sewn x y dual (fun i ↦ term i k)) (A.sewn x y dual block) := by
  unfold sewn
  exact hasSum_sum fun i _ ↦ (conv i).mul_left _

/-- In particular the sewn matrix element on the second hierarchy is computed by
the converging descendant expansion with the first hierarchy's normalized products. -/
theorem sewn_transfer (h : ∀ k, Agree F G k) (ha : ∀ i, A.norm i ≠ 0)
    {D : Type*} {term : I → D → ℂ} {block : I → ℂ}
    (conv : ∀ i, HasSum (term i) (block i)) :
    HasSum (fun k ↦ A.sewn x y dual (fun i ↦ term i k)) (B.sewn x y dual block) := by
  have he : B.sewn x y dual block = A.sewn x y dual block := by
    unfold sewn channel
    rw [A.primary_eq B h ha]
  rw [he]
  exact A.sewn_hasSum x y dual conv

end Realization

end StatMech.ThreeState.ProbeSewing
