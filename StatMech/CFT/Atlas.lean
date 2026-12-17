module

public import StatMech.CFT.Correlations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.LocallyConstant.Basic

/-!
Local chiral factorizations on separated configurations suffice for the generic-line
criterion. Unitary changes of coordinates preserve the chiral length. Scaling gives
its exact leading limit at infinity, and pair estimates need only hold near simple
diagonals in configuration space.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset

namespace StatMech.ThreeState
variable {n : ℕ} {D : (Fin n → ℂ) → ℂ} {x b : Fin n → ℂ}

/-- The holomorphic column may be multivalued. Only pointwise unitary compatibility
on overlaps is used. No regularity of the complementary factors is needed. -/
structure ChiralAtlas (D : (Fin n → ℂ) → ℂ) where
  Index : Type
  domain : Index → Set (Fin n → ℂ)
  isOpen : ∀ i, IsOpen (domain i)
  separated : ∀ i y, y ∈ domain i → Function.Injective y
  cover : ∀ y, Function.Injective y → ∃ i, y ∈ domain i
  dim : Index → ℕ
  left : ∀ i, (Fin n → ℂ) → EuclideanSpace ℂ (Fin (dim i))
  right : ∀ i, (Fin n → ℂ) → Fin (dim i) → ℂ
  holomorphic : ∀ i y, y ∈ domain i → DifferentiableAt ℂ (left i) y
  factor : ∀ i y, y ∈ domain i → D y = ∑ k, left i y k * right i y k
  overlap : ∀ i j y, y ∈ domain i → y ∈ domain j →
    ∃ T : EuclideanSpace ℂ (Fin (dim i)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (dim j)),
      T (left i y) = left j y

namespace ChiralAtlas
variable (A : ChiralAtlas D)

/-- The value on a diagonal is a placeholder, never used as a boundary limit. -/
def length (y : Fin n → ℂ) : ℝ := by
  classical
  exact if h : Function.Injective y then ‖A.left (A.cover y h).choose y‖ else 0

theorem length_nonneg (y : Fin n → ℂ) : 0 ≤ A.length y := by
  unfold length
  split
  · exact norm_nonneg _
  · exact le_rfl

theorem length_eq {i : A.Index} {y : Fin n → ℂ} (hy : y ∈ A.domain i) :
    A.length y = ‖A.left i y‖ := by
  have h := A.separated i y hy
  obtain ⟨T, hT⟩ := A.overlap _ i y (A.cover y h).choose_spec hy
  rw [length, dite_eq_left h, ← hT, T.norm_map]

theorem continuousAt_length (hx : Function.Injective x) : ContinuousAt A.length x := by
  obtain ⟨i, hi⟩ := A.cover x hx
  apply (A.holomorphic i x hi).continuousAt.norm.congr_of_eventuallyEq
  filter_upwards [(A.isOpen i).mem_nhds hi] with y hy
  exact A.length_eq hy

end ChiralAtlas

theorem differentiable_line (x b : Fin n → ℂ) : Differentiable ℂ (line x b) := by
  exact differentiable_pi.mpr fun i ↦
    (differentiable_const (x i)).add (differentiable_id.mul_const (b i))

/-- The transverse coordinate at a pair diagonal is affine in the line parameter. -/
theorem line_sub (x : Fin n → ℂ) (hb : Function.Injective b)
    {p : Fin n × Fin n} (hp : p ∈ pairs n) (w : ℂ) :
    line x b w p.1 - line x b w p.2 =
      (b p.1 - b p.2) * (w - collisionTime x b p) := by
  have hne := sub_ne_zero.mpr (hb.ne (mem_filter.mp hp).2.ne)
  rw [collisionTime, mul_sub, mul_div_cancel₀ _ hne]
  unfold line
  ring

theorem line_eq_iff (x : Fin n → ℂ) (hb : Function.Injective b)
    {p : Fin n × Fin n} (hp : p ∈ pairs n) (w : ℂ) :
    line x b w p.1 = line x b w p.2 ↔ w = collisionTime x b p := by
  have hne := sub_ne_zero.mpr (hb.ne (mem_filter.mp hp).2.ne)
  rw [← sub_eq_zero, line_sub x hb hp, mul_eq_zero, or_iff_right hne, sub_eq_zero]

theorem injective_line (hb : Function.Injective b) {w : ℂ}
    (hw : w ∉ (pairs n).image (collisionTime x b)) : Function.Injective (line x b w) := by
  have h : ∀ i j, i < j → line x b w i ≠ line x b w j := by
    intro i j hij he
    have hp : (i, j) ∈ pairs n := mem_filter.mpr ⟨mem_univ _, hij⟩
    exact hw (mem_image.mpr ⟨_, hp, ((line_eq_iff x hb hp w).mp he).symm⟩)
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (h i j hij he).elim
  · exact hij
  · exact (h j i hij he.symm).elim

theorem ChiralAtlas.branches (A : ChiralAtlas D) (x : Fin n → ℂ) (hb : Function.Injective b) :
    Branches D x b (A.length ∘ line x b) := by
  intro z hz
  obtain ⟨i, hi⟩ := A.cover _ (injective_line hb hz)
  have hd := differentiable_line x b
  have h : ∀ᶠ w in 𝓝 z, line x b w ∈ A.domain i :=
    (hd.continuous.continuousAt (x := z)).eventually ((A.isOpen i).mem_nhds hi)
  refine ⟨A.dim i, A.left i ∘ line x b, A.right i ∘ line x b, ?_, ?_⟩
  · exact h.mono fun w hw ↦ (A.holomorphic i _ hw).comp w (hd w)
  · exact h.mono fun w hw ↦ ⟨A.length_eq hw, A.factor i _ hw⟩

/-- A scaling law only on the locus of separated points. -/
def NormHomogeneous (u : (Fin n → ℂ) → ℝ) (d : ℝ) : Prop :=
  ∀ y, Function.Injective y → ∀ t : ℂ, t ≠ 0 → u (t • y) = u y * ‖t‖ ^ d

/-- The infinitesimal dilation equation on each holomorphic column. -/
def ChiralAtlas.Dilation (A : ChiralAtlas D) (d : ℝ) : Prop :=
  ∀ i y, y ∈ A.domain i → fderiv ℂ (A.left i) y y = (d : ℂ) • A.left i y

private theorem ChiralAtlas.Dilation.locally_constant {A : ChiralAtlas D} {d : ℝ}
    (he : A.Dilation d) (hx : Function.Injective x) :
    IsLocallyConstant (fun w : ℂ ↦
      ‖Complex.exp (w * -(d : ℂ))‖ * A.length (Complex.exp w • x)) := by
  -- Parametrize the scaling orbit by the log coordinate, avoiding any branch cut.
  let z := fun w : ℂ ↦ Complex.exp w • x
  have hz (w : ℂ) : HasDerivAt z (z w) w := (Complex.hasDerivAt_exp w).smul_const x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have ha : Function.Injective (z a) :=
    fun _ _ h ↦ hx (mul_left_cancel₀ (Complex.exp_ne_zero a) h)
  obtain ⟨i, hi⟩ := A.cover _ ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hz a).continuousAt.preimage_mem_nhds ((A.isOpen i).mem_nhds hi))
  let f := (fun w : ℂ ↦ Complex.exp (w * -(d : ℂ))) • (A.left i ∘ z)
  have hder (w : ℂ) (hw : w ∈ Metric.ball a r) : HasDerivAt f 0 w := by
    have hmem : z w ∈ A.domain i := hball hw
    have hl := (A.holomorphic i _ hmem).hasFDerivAt.comp_hasDerivAt w (hz w)
    rw [he _ _ hmem] at hl
    have h := (((hasDerivAt_id' w).mul_const (-(d : ℂ))).cexp).smul hl
    simp only [one_mul, Function.comp_apply, smul_smul, mul_neg, neg_smul, add_neg_cancel] at h
    simpa only [f, mul_neg] using h
  filter_upwards [Metric.ball_mem_nhds a hr] with w hw
  have hfw : f w = f a := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball a r).isPreconnected
    (fun v hv ↦ (hder v hv).differentiableAt.differentiableWithinAt)
    (fun v hv ↦ (hder v hv).deriv) hw (Metric.mem_ball_self hr)
  have hmem : z w ∈ A.domain i := hball hw
  rw [A.length_eq hmem, A.length_eq hi]
  change Complex.exp (w * -(d : ℂ)) • A.left i (z w) =
    Complex.exp (a * -(d : ℂ)) • A.left i (z a) at hfw
  simpa only [norm_smul] using congrArg norm hfw

/-- Infinitesimal dilation on each chart integrates to a global norm identity.
The chiral column itself need not return to its initial value around a loop. -/
theorem ChiralAtlas.Dilation.homogeneous {A : ChiralAtlas D} {d : ℝ}
    (he : A.Dilation d) : NormHomogeneous A.length d := by
  intro y hy t ht
  have h := (he.locally_constant hy).apply_eq_of_preconnectedSpace (Complex.log t) 0
  simp only [Complex.exp_log ht, zero_mul, Complex.exp_zero, norm_one, one_mul, one_smul,
    Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, mul_zero, sub_zero, Complex.log_re, mul_neg, Real.exp_neg] at h
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr ht) d]
  rw [mul_comm, ← div_eq_mul_inv] at h
  exact (div_eq_iff (Real.exp_pos _).ne').mp h

/-- The normalized profile at infinity tends to the length at the direction vector.
In particular no separate growth hypothesis about the line is necessary. -/
theorem ChiralAtlas.limit_at_infinity (A : ChiralAtlas D) {d : ℝ}
    (hs : NormHomogeneous A.length d) (x : Fin n → ℂ) (hb : Function.Injective b) :
    Tendsto (fun t ↦ A.length (line x b t) / ‖t‖ ^ d) (cocompact ℂ) (𝓝 (A.length b)) := by
  have hi : Tendsto (fun t : ℂ ↦ t⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have ht : Tendsto (fun t : ℂ ↦ b + t⁻¹ • x) (cocompact ℂ) (𝓝 b) := by
    simpa using (hi.zero_smul_const x).const_add b
  obtain ⟨i, hi'⟩ := A.cover b hb
  have hreg : ∀ᶠ t : ℂ in cocompact ℂ, b + t⁻¹ • x ∈ A.domain i :=
    ht.eventually ((A.isOpen i).mem_nhds hi')
  apply ((A.continuousAt_length hb).tendsto.comp ht).congr'
  filter_upwards [hreg, tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)]
    with t hreg' hpos
  have ht' := norm_pos_iff.mp hpos
  have hline : line x b t = t • (b + t⁻¹ • x) := by
    rw [smul_add, smul_inv_smul₀ ht', add_comm]
    rfl
  rw [hline, hs _ (A.separated i _ hreg') t ht',
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hpos d).ne']
  rfl

/-- The pair bound is local at configurations with just one colliding pair.
No uniformity as a second pair approaches a collision is required. -/
def PairBounds (s : Fin n → Bool) (u : (Fin n → ℂ) → ℝ) : Prop :=
  ∀ p ∈ pairs n, ∀ y : Fin n → ℂ, y p.1 = y p.2 →
    (∀ q ∈ pairs n, y q.1 = y q.2 → q = p) →
    ∃ M : ℝ, ∀ᶠ z in 𝓝 y, Function.Injective z →
      u z ≤ M * ‖z p.1 - z p.2‖ ^ (-(order s p : ℝ) / 15)

private theorem eventually_injective_line (x : Fin n → ℂ) (hb : Function.Injective b) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, Function.Injective (line x b w) := by
  let S := (pairs n).image (collisionTime x b)
  have he : z ∉ S.erase z := notMem_erase _ _
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds he] with w hw
  exact fun hwz ↦ injective_line hb fun h ↦ hw (mem_erase.mpr ⟨hwz, h⟩)

theorem PairBounds.on_line {s : Fin n → Bool} {u : (Fin n → ℂ) → ℝ}
    (h : PairBounds s u) (hb : Function.Injective b)
    (ha : Set.InjOn (collisionTime x b) ↑(pairs n)) {p : Fin n × Fin n} (hp : p ∈ pairs n) :
    ∃ M : ℝ, ∀ᶠ w in 𝓝[≠] (collisionTime x b p),
      u (line x b w) ≤ M * ‖w - collisionTime x b p‖ ^ (-(order s p : ℝ) / 15) := by
  let z := collisionTime x b p
  have huniq (q) (hq : q ∈ pairs n) (he : line x b z q.1 = line x b z q.2) : q = p :=
    ha hq hp ((line_eq_iff x hb hq z).mp he).symm
  obtain ⟨M, hM⟩ := h p hp (line x b z) ((line_eq_iff x hb hp z).mpr rfl) huniq
  refine ⟨M * ‖b p.1 - b p.2‖ ^ (-(order s p : ℝ) / 15), ?_⟩
  have hc := (differentiable_line x b z).continuousAt.continuousWithinAt (s := {z}ᶜ)
  filter_upwards [hc.tendsto.eventually hM, eventually_injective_line x hb z] with w hw hw'
  have hbound := hw hw'
  rwa [line_sub x hb hp, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    ← mul_assoc] at hbound

theorem ChiralAtlas.bounds (A : ChiralAtlas D) {s : Fin n → Bool}
    (hs : NormHomogeneous A.length (-(n : ℝ) / 15)) (hp : PairBounds s A.length)
    (hb : Function.Injective b) (ha : Set.InjOn (collisionTime x b) ↑(pairs n)) :
    Bounds s x b (A.length ∘ line x b) := by
  refine ⟨fun w ↦ A.length_nonneg _, fun _ h ↦ hp.on_line hb ha h, A.length b + 1, ?_⟩
  have ht := A.limit_at_infinity hs x hb
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _)),
    tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with w hw hw'
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hw' _)).mp hw.le

/-- A conditional criterion on configuration space. The input at each induction step
is a local factorization of the difference, common scaling and single-pair estimates. -/
theorem correlations_unique_of_atlas (F G : Correlations) (base : ∀ k ≤ 2, Agree F G k)
    (channels : ∀ k > 2, (∀ j < k, Agree F G j) → ∀ s : Fin k → Bool,
      ∃ A : ChiralAtlas (fun y ↦ F k s y - G k s y),
        NormHomogeneous A.length (-(k : ℝ) / 15) ∧ PairBounds s A.length) :
    ∀ k, Agree F G k := by
  apply correlations_unique F G base
  intro k hk ih s x b _ hb ha
  obtain ⟨A, hs, hp⟩ := channels k hk ih s
  exact ⟨_, A.branches x hb, A.bounds hs hp hb ha⟩

/-- Chartwise version with an infinitesimal dilation equation in place of a
global scaling hypothesis. The chiral factorization and pair bounds remain inputs. -/
theorem correlations_unique_of_dilation (F G : Correlations) (base : ∀ k ≤ 2, Agree F G k)
    (channels : ∀ k > 2, (∀ j < k, Agree F G j) → ∀ s : Fin k → Bool,
      ∃ A : ChiralAtlas (fun y ↦ F k s y - G k s y),
        A.Dilation (-(k : ℝ) / 15) ∧ PairBounds s A.length) :
    ∀ k, Agree F G k := by
  apply correlations_unique_of_atlas F G base
  intro k hk ih s
  obtain ⟨A, he, hp⟩ := channels k hk ih s
  exact ⟨A, he.homogeneous, hp⟩

end StatMech.ThreeState
