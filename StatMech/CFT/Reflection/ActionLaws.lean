module

public import StatMech.CFT.Reflection.Substitution
public import StatMech.CFT.Thermal
import StatMech.CFT.Reflection.PairIsometry
import StatMech.CFT.Reflection.Strong
import Mathlib.Tactic.Ring

/-!
# From pair substitutions to the disk action

On dimensionless pairs, equal disk maps act identically. Totality and the contraction
bounds then give the operator laws and strong continuity on the completed pair space.
Undoing the normalization recovers the two spin factors in the affine law.
-/
public section
open Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace StatMech.ThreeState.OS
open ThermalPair RadialGap

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {F : Correlations} {W : ℂ → ℂ → H}
  (Q : PairSpace F W K)

include Q

private theorem acts_eq {A B : H →L[ℂ] H} {f g : ℂ → ℂ} (ha : Acts W A f)
    (hb : Acts W B g) (he : ∀ z : ℂ, ‖z‖ < 1 → f z = g z) (x : H) : A x = B x := by
  suffices A = B by rw [this]
  apply ContinuousLinearMap.ext_on (unitPair_dense Q)
  rintro _ ⟨u, v, h, rfl⟩
  rw [(ha.congr he).map h, hb.map h]

private theorem acts_id {A : H →L[ℂ] H} {f : ℂ → ℂ} (ha : Acts W A f)
    (he : ∀ z : ℂ, ‖z‖ < 1 → f z = z) (x : H) : A x = x :=
  acts_eq Q ha (show Acts W (ContinuousLinearMap.id ℂ H) id from
    ⟨ContinuousLinearMap.norm_id_le, fun h ↦ h, fun _ ↦ rfl⟩) he x

private theorem acts_tendsto {ι : Type*} {l : Filter ι} {A : ι → H →L[ℂ] H} {B : H →L[ℂ] H}
    {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (ha : ∀ᶠ i in l, Acts W (A i) (f i))
    (hb : Acts W B g) (hl : ∀ z : ℂ, ‖z‖ < 1 → Tendsto (fun i ↦ f i z) l (𝓝 (g z)))
    (x : H) : Tendsto (fun i ↦ A i x) l (𝓝 (B x)) := by
  refine PairSpace.tendsto_of_total (unitPair_dense Q) A (ha.mono fun _ h ↦ h.bound)
    B hb.bound ?_ x
  rintro _ ⟨u, v, h, rfl⟩
  rw [hb.map h]
  exact (unitPair_tendsto Q (hl u h.1) (hl v h.2.1) (hb.good h)
    (ha.mono fun _ a ↦ a.good h)).congr' (ha.mono fun _ a ↦ (a.map h).symm)

variable [CompleteSpace H]

/-- The operator axioms used by thermal fusion follow from contractive substitutions,
reflection of affine maps and self-adjointness of dilations. -/
theorem disk_of_substitution (S : Spectrum H) (T G : ℂ → ℂ → H →L[ℂ] H)
    (R : ℝ → H →L[ℂ] H)
    (hd : ∀ r : ℝ, 0 < r → r < 1 → Acts W (S.D r) (fun z ↦ r * z))
    (hs : ∀ r, 0 < r → r < 1 → IsSelfAdjoint (S.D r))
    (ht : ∀ p b : ℂ, b ≠ 0 → ‖p‖ + ‖b‖ < 1 → Acts W (T p b) (fun z ↦ p + b * z))
    (hg : ∀ b c : ℂ, b ≠ 0 → ‖c‖ + ‖b‖ < 1 → Acts W (G b c) (fun z ↦ b * z / (1 - c * z)))
    (hr : ∀ t, Acts W (R t) (fun z ↦ Complex.exp ((t : ℂ) * Complex.I) * z))
    (ha : ∀ p b : ℂ, b ≠ 0 → ‖p‖ + ‖b‖ < 1 → (T p b).adjoint = G (conj b) (conj p)) :
    ∃ A : S.DiskAction, A.Coherent ∧ A.Circle ∧ A.PairLaw W ∧
      (∀ p b : ℂ, b ≠ 0 → ‖p‖ + ‖b‖ < 1 → ‖A.T p b‖ ≤ 1) ∧
      (∀ b c : ℂ, b ≠ 0 → ‖c‖ + ‖b‖ < 1 →
        Acts W (A.G b c) (fun z ↦ b * z / (1 - c * z))) := by
  let A : S.DiskAction := {
    T := T
    G := G
    R := R
    dilate_symm := by
      intro r h h' x y
      rw [← ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (hs r h h')]
    adj := by
      intro p b hb hpb x y
      rw [← ha p b hb hpb, ContinuousLinearMap.adjoint_inner_left]
    affine_dilate := by
      intro p b hb hpb r h h'
      have hp : ‖p‖ + ‖b * (r : ℂ)‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg h.le]
        exact (add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) h'.le) _).trans_lt hpb
      exact acts_eq Q ((ht p b hb hpb).comp (hd r h h'))
        (ht p _ (mul_ne_zero hb (Complex.ofReal_ne_zero.mpr h.ne')) hp)
        (fun z _ ↦ by rw [mul_assoc])
    fix_dilate := by
      intro b c hb hcb r h h'
      have hp : ‖(r : ℂ) * c‖ + ‖b‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg h.le]
        exact (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) h'.le) _).trans_lt hcb
      exact acts_eq Q ((hg b c hb hcb).comp (hd r h h'))
        ((hd r h h').comp (hg b _ hb hp)) (fun z _ ↦ by rw [← mul_div_assoc]; ring)
    linear := by
      intro b hb hb'
      refine acts_eq Q (hg b 0 hb (by simpa))
        ((hr b.arg).comp (hd _ (norm_pos_iff.mpr hb) hb')) ?_
      intro z _
      rw [zero_mul, sub_zero, div_one, ← mul_assoc, mul_comm (Complex.exp _),
        Complex.norm_mul_exp_arg_mul_I]
    strong := by
      intro b hb hb' x
      have htend : ∀ᶠ c : ℂ in 𝓝 0, ‖c‖ + ‖b‖ < 1 :=
        (continuous_norm.continuousAt.add_const ‖b‖).eventually (gt_mem_nhds (by simpa))
      refine acts_tendsto Q (A := G b) (f := fun c z ↦ b * z / (1 - c * z))
        (htend.mono fun c h ↦ hg b c hb h) (hg b 0 hb (by simpa)) ?_ x
      intro z _
      exact tendsto_const_nhds.div
        (tendsto_const_nhds.sub (tendsto_id.mul_const z)) (by simp)
  }
  refine ⟨A, ?_, ?_, ?_, fun p b hb hpb ↦ (ht p b hb hpb).bound, hg⟩
  · intro b c p t m u d e hb hcb ht' hpt hu hmu hd' hed he
    exact acts_eq Q ((hg b c hb hcb).comp (ht p t ht' hpt))
      ((ht m u hu hmu).comp (hg d e hd' hed)) he
  · constructor
    · exact acts_id Q (hr 0) fun z _ ↦ by simp
    · exact acts_id Q (hr (2 * Real.pi)) fun z _ ↦ by simp [Complex.exp_two_pi_mul_I]
    · intro t s
      exact acts_eq Q (hr (t+s)) ((hr t).comp (hr s)) fun z _ ↦ by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
    · intro x
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      refine acts_tendsto Q (A := R) (f := fun s z ↦ Complex.exp ((s : ℂ) * Complex.I) * z)
        (Eventually.of_forall hr) (hr t) ?_ x
      intro z _
      exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul_const Complex.I)).mul_const
        z).continuousAt
    · intro t r h h'
      exact acts_eq Q ((hd r h h').comp (hr t)) ((hr t).comp (hd r h h'))
        fun z _ ↦ mul_left_comm _ _ _
  · intro p b hb hpb x y hx hy hxy
    have h := (ht p b hb hpb).map (show Good x y from ⟨hx, hy, hxy⟩)
    rw [unitPair, map_smul, unitPair, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Real.mul_rpow (norm_nonneg b) (norm_nonneg _), Complex.ofReal_mul, mul_comm,
      ← smul_smul] at h
    exact smul_right_injective H (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _).ne') h

end StatMech.ThreeState.OS
