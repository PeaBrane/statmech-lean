module

public import StatMech.CFT.StressRigidity
public import StatMech.CFT.GradeTransfer
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From two contour cores to a unitary spin frame

In §6 the mixed contour identity is tested on ordinary words. To pass to bounded
energies it suffices to approximate two contour values at a time on a common word.
The vacuum Ward bound and thermal positivity already fix the charge, before the
angular pair is identified with the stress tensor. Given the orthonormal primary
lines and generation, adjointness supplies the dual tests and reduction used in §12.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace StatMech

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C C' : ℂ}

namespace Virasoro.ContourCore

variable (D : ContourCore K H C) (E : ContourCore K H C')

/-- The two radial orders agree on words in the absence of a mixed collision pole.
The joint approximation may depend on both indices. -/
structure Mixed : Prop where
  same : D.embed = E.embed
  graph : ∀ (m n : ℤ) (x : K), ∃ p : ℕ → ↥(D.words ∩ E.words),
    Tendsto (fun i ↦ D.contour m ⟨(p i).1, (p i).2.1⟩) atTop (𝓝 (D.embed (D.mode m x))) ∧
    Tendsto (fun i ↦ E.contour n ⟨(p i).1, (p i).2.2⟩) atTop (𝓝 (E.embed (E.mode n x)))
  no_pole : ∀ (m n : ℤ) (x y : ↥(D.words ∩ E.words)),
    ⟪D.contour (-m) ⟨x.1, x.2.1⟩, E.contour n ⟨y.1, y.2.2⟩⟫_ℂ =
      ⟪E.contour (-n) ⟨x.1, x.2.2⟩, D.contour m ⟨y.1, y.2.1⟩⟫_ℂ

/-- Pass the mixed form to the common invariant domain before composing the modes. -/
theorem Mixed.commute {D : ContourCore K H C} {E : ContourCore K H C'} (h : D.Mixed E)
    (m n : ℤ) (x : K) : D.mode m (E.mode n x) = E.mode n (D.mode m x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨p, hp, hp'⟩ := h.graph (-m) (-n) y
  obtain ⟨q, hq, hq'⟩ := h.graph m n x
  have he := tendsto_nhds_unique_of_forall (hp.inner (𝕜 := ℂ) hq') (hp'.inner hq)
    (fun i ↦ h.no_pole m n (p i) (q i))
  rwa [h.same, E.embed.inner_map_map, E.embed.inner_map_map, D.mode_adjoint, E.mode_adjoint,
    neg_neg, neg_neg] at he

private theorem charge_lower {c : ℂ} {R : Virasoro K c} {ε : K} {r : ℝ}
    (hu : R.IsUnitary) (hε : R.HighestWeight (2 / 5) ε) (hne : ε ≠ 0) (hc : c = ↑r) :
    4 / 5 ≤ r := by
  subst c
  exact thermal_charge_bound hu hε hne

/-- The detector bound and a nonzero thermal primary force saturation. This statement
does not require an angular pair limit or uniqueness of the vacuum line. -/
theorem detector_saturation (A : WardDetector H) {Ω ε : K}
    (hΩ : D.toVirasoro.HighestWeight 0 Ω) (hunit : ⟪Ω, Ω⟫_ℂ = 1)
    (hε : D.toVirasoro.HighestWeight (2 / 5) ε) (hne : ε ≠ 0)
    (ht : A.Represents (D.embed (D.mode (-2) Ω))) :
    2 * C = 4 / 5 ∧ ‖D.mode (-2) Ω‖ ^ 2 = 2 / 5 ∧ D.toVirasoro.thermalVector ε = 0 := by
  have hupper := A.norm_bound ht
  rw [D.embed.norm_map] at hupper
  have hgram : ⟪D.mode (-2) Ω, D.mode (-2) Ω⟫_ℂ = 2 * C / 2 := by
    change ⟪D.toVirasoro.mode (-2) Ω, D.toVirasoro.mode (-2) Ω⟫_ℂ = _
    rw [(level_two_gram D.unitary hΩ).1, hunit, mul_zero, zero_add, mul_one]
  have hC : 2 * C = (↑(2 * ‖D.mode (-2) Ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
      ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K, hgram]
    ring
  have hnorm : ‖D.mode (-2) Ω‖ ^ 2 = 2 / 5 := by
    linarith [charge_lower D.unitary hε hne hC]
  rw [hnorm] at hC
  have hc : 2 * C = 4 / 5 := hC.trans (by norm_num)
  refine ⟨hc, hnorm, (inner_self_eq_zero (𝕜 := ℂ)).mp ?_⟩
  rw [thermal_inner D.unitary hε, hc, sub_self, zero_div, zero_mul]

/-- Change only the index of the representation after measuring its central charge. -/
def normalized (hc : 2 * C = 4 / 5) : Virasoro K (4 / 5) where
  mode := D.mode
  comm m n x := by
    rw [← hc]
    exact D.toVirasoro.comm m n x

theorem normalized_unitary (hc : 2 * C = 4 / 5) : (D.normalized hc).IsUnitary :=
  D.mode_adjoint

end Virasoro.ContourCore

namespace ThreeState.GradeTransfer
open ProductSupport Virasoro

/-- On the spin side the incoming tests are inner products with the chosen highest
vectors. Generation makes every invariant subspace invisible to these tests zero. -/
def Frame.ofUnitary (R : Bool → Virasoro K (4 / 5)) (hu : ∀ s, (R s).IsUnitary)
    (hcomm : ∀ s t, s ≠ t → ∀ m n x,
      (R s).mode m ((R t).mode n x) = (R t).mode n ((R s).mode m x))
    (v : Label → K) (hw : ∀ i s, (R s).HighestWeight (weight i s) (v i))
    (hv : ∀ i j, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0)
    (hg : ∀ W : Submodule ℂ K, (∀ i, v i ∈ W) →
      (∀ s n, n < 0 → ∀ x ∈ W, (R s).mode n x ∈ W) → W = ⊤) : Frame K where
  action := R
  commute := hcomm
  top := v
  highest := hw
  test i := (innerSL ℂ (v i)).toLinearMap
  dual := hv
  lower i s n hn x := by
    change ⟪v i, (R s).mode n x⟫_ℂ = 0
    have he := hu s (-n) (v i) x
    rwa [(hw i s).positive _ (neg_pos.mpr hn), inner_zero_left, neg_neg, eq_comm] at he
  generated := hg
  reduced W hW ht := by
    apply W.orthogonal_eq_top_iff.mp
    apply hg
    · exact fun i ↦ (W.mem_orthogonal' _).mpr (ht i)
    intro s n _ x hx
    apply (W.mem_orthogonal' _).mpr
    intro y hy
    rw [hu s]
    exact (W.mem_orthogonal' _).mp hx _ (hW s (-n) _ hy)

/-- The spin comparison frame from two contour cores with the same fourth pole.
The unbarred vacuum residue on the detector words fixes the charge of both actions.
The list of highest lines and its generation of the domain remain inputs. -/
def Frame.ofContours (D : Bool → ContourCore K H C) (hm : (D true).Mixed (D false))
    (v : Label → K) (hw : ∀ i s, (D s).toVirasoro.HighestWeight (weight i s) (v i))
    (hv : ∀ i j, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0)
    (hg : ∀ W : Submodule ℂ K, (∀ i, v i ∈ W) →
      (∀ s n, n < 0 → ∀ x ∈ W, (D s).mode n x ∈ W) → W = ⊤)
    (A : WardDetector H) (ι : A.words → (D true).words) (hi : ∀ x, (ι x : H) = (x : H))
    (h : ∀ x, ⟪(D true).embed (v (invertible 0)), (D true).contour 2 (ι x)⟫_ℂ = A.ward x) :
    Frame K := by
  have hΩ := hw (invertible 0) true
  have hε := hw (energy 0) true
  rw [show weight (invertible 0) true = 0 by
    change (↑(0 : ℤ) : ℂ) / 15 = 0
    norm_num] at hΩ
  rw [show weight (energy 0) true = 2 / 5 by
    change (↑(6 : ℤ) : ℂ) / 15 = 2 / 5
    norm_num] at hε
  have hunit (i) : ⟪v i, v i⟫_ℂ = 1 := by rw [hv, ite_eq_left rfl]
  have hne : v (energy 0) ≠ 0 := by
    intro he
    have he' := hunit (energy 0)
    simp [he] at he'
  have ht := (D true).represents A (v (invertible 0)) ι hi h
  have hc := ((D true).detector_saturation A hΩ (hunit _) hε hne ht).1
  refine Frame.ofUnitary (fun s ↦ (D s).normalized hc)
    (fun s ↦ (D s).normalized_unitary hc) ?_ v ?_ hv hg
  · intro s t hst m n x
    cases s <;> cases t
    · exact (hst rfl).elim
    · exact (hm.commute n m x).symm
    · exact hm.commute m n x
    · exact (hst rfl).elim
  · exact fun i s ↦ ⟨(hw i s).energy, (hw i s).positive⟩

end ThreeState.GradeTransfer
end StatMech
