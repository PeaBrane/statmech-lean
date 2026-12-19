module

public import StatMech.CFT.ProbeSewing
public import StatMech.CFT.ProductSupport
public import StatMech.Potts.SpinScaling
import Mathlib.Tactic.FinCases

/-!
# Product support of the normalized sphere tensors

The change of channel acts on the projected eight-spin coefficients. Recover its
nonvanishing test by sewing, and obtain the starting spin products by reducing
two external spin probes to the original spins in a six-spin coefficient.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.ProbeSewing
open ProductSupport

variable {P : Probes Label} {F G : Correlations}

/-- In a chosen basis each charge line is a copy of the scalars. -/
abbrev FourCut (P : Probes Label) (F : Correlations) (x y z w i : Label) :=
  Cut P F ![x, y] ![z, w] i (dual i) ℂ

/-- A linear change of channel on the ordinary eight-spin entries.
There is no recutting or nonvanishing assumption on three-leg entries. -/
structure FourCuts (P : Probes Label) (F : Correlations) where
  cut : ∀ x y z w i, FourCut P F x y z w i
  crossing : ∀ x y z w, ∃ f : (Label → ℂ) →ₗ[ℂ] (Label → ℂ),
    f (fun i ↦ (cut x y z w i).right (cut x y z w i).left) =
      fun i ↦ (cut x z y w i).right (cut x z y w i).left

/-- The two ordinary spins for each primary have the order used in §12. -/
def probeWord (t : Fin 3 → Label) : Fin 6 → Bool :=
  Fin.append (fun k ↦ (ordered (t k)).1) (fun k ↦ (ordered (t k)).2)

theorem probeWord_charge (x y z : Label) :
    ∑ k, clock (probeWord ![x, y, z] k) = ↑(charge x + charge y + charge z) := by
  have hp : ∀ i, clock (ordered i).1 + clock (ordered i).2 = ↑(charge i) := by
    decide
  rw [Fin.sum_univ_add (a := 3) (b := 3)]
  simp only [probeWord, Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib, hp]
  simp [Fin.sum_univ_three]

namespace Realization

variable (A : Realization P F)

/-- Three incoming primary lines, in the common probe basis. -/
def support (x y z : Label) : Prop := A.primary 3 ![x, y, z] ≠ 0

theorem norm_ne_of_cuts (C : FourCuts P F) (i : Label) : A.norm i ≠ 0 := by
  let K := C.cut 0 0 0 0 i
  have h := K.overlap
  rw [K.paired.eq (A.projected _ _) (fun _ _ _ ↦ rfl)] at h
  intro hn
  simp [Fin.prod_univ_two, hn] at h

/-- Supply the color law directly from separated spin selection. The order of the
six leaves is immaterial for this implication. -/
theorem color_of_spinLaws (C : FourCuts P F) (laws : SpinLaws F)
    (words : ∀ t, ∃ e : Equiv.Perm (Fin 6), (P.tree 3 t).spin = probeWord t ∘ e)
    (x y z : Label) :
    spinRotation (10 * charge x) * spinRotation (10 * charge y) *
      spinRotation (10 * charge z) * A.primary 3 ![x, y, z] = A.primary 3 ![x, y, z] := by
  by_cases hc : (charge x + charge y + charge z) % 3 = 0
  · have he : spinRotation (10 * charge x + 10 * charge y + 10 * charge z) = spinRotation 0 :=
      (spinRotation_eq_iff _ _).mpr (by omega)
    rw [← spinRotation_add, ← spinRotation_add, he, show spinRotation 0 = 1 by
      simp [spinRotation], one_mul]
  obtain ⟨e, he⟩ := words ![x, y, z]
  have hz : ∑ i, clock ((P.tree 3 ![x, y, z]).spin i) ≠ 0 := by
    rw [he]
    change ∑ i, clock (probeWord ![x, y, z] (e i)) ≠ 0
    rw [Equiv.sum_comp e (fun i ↦ clock (probeWord ![x, y, z] i)), probeWord_charge]
    intro h
    exact hc (Int.dvd_iff_emod_eq_zero.mp ((CharP.intCast_eq_zero_iff (ZMod 3) 3 _).mp h))
  have hzero : (P.tree 3 ![x, y, z]).Reads F 0 := by
    refine ⟨0, ?_, by cases (P.tree 3 ![x, y, z]).slot <;> rfl⟩
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    funext p
    exact laws.selection _ ((P.tree 3 ![x, y, z]).separated p p.property) hz
  rw [A.triple (A.norm_ne_of_cuts C) _ hzero, zero_div, mul_zero]

private theorem cut_test (C : FourCuts P F)
    (rotate : ∀ {x y z}, A.support x y z → A.support y z x) (x y z w i : Label) :
    (C.cut x y z w i).right (C.cut x y z w i).left ≠ 0 ↔
      A.support x y i ∧ A.support z w (dual i) := by
  let K := C.cut x y z w i
  have he := K.full.eq (K.sew A) (fun _ _ _ ↦ rfl)
  have hn := A.norm_ne_of_cuts C
  have hl : Fin.snoc ![x, y] i = ![x, y, i] := by funext k; fin_cases k <;> rfl
  have hr : Fin.cons (dual i) ![z, w] = ![dual i, z, w] := by funext k; fin_cases k <;> rfl
  change K.right K.left ≠ 0 ↔ _
  rw [he, mul_ne_zero_iff, and_iff_right (mul_ne_zero (A.scale_ne hn _) (A.scale_ne hn _)),
    K.channel_ne_iff A, hl, hr]
  exact and_congr_right fun _ ↦ ⟨rotate, fun h ↦ rotate (rotate h)⟩

/-- A nonzero sewn entry in one channel forces a nonzero entry in the other.
Only linearity of the change of channel is used. -/
theorem recut (C : FourCuts P F) (rotate : ∀ {x y z}, A.support x y z → A.support y z x)
    {x y z w i : Label} (h₁ : A.support x y i) (h₂ : A.support z w (dual i)) :
    ∃ j, A.support x z j ∧ A.support y w (dual j) := by
  obtain ⟨f, hf⟩ := C.crossing x z y w
  refine recut_of_linear (T := A.support) f _ (A.cut_test C rotate x z y w) ?_ h₁ h₂
  rw [hf]
  exact A.cut_test C rotate x y z w

variable {O : Orbit} {V : Label → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℂ (V i)]
  (D : ∀ z, Generation.PairDictionary O (left z) (right z) (V z))

/-- The remaining inputs in the three-leg frame. Reducing the two external spin
probes gives the reflected pair norm squared, up to a phase from the incoming frame.
The phase need not agree between different triples. -/
structure ProductLaws : Prop where
  ward : ∀ {x y z}, A.support x y z → Ward (left x) (left y) (left z) ∧
    Ward (right x) (right y) (right z)
  color : ∀ x y z, spinRotation (10 * charge x) * spinRotation (10 * charge y) *
    spinRotation (10 * charge z) * A.primary 3 ![x, y, z] = A.primary 3 ![x, y, z]
  swap : ∀ x y z, ‖A.primary 3 ![x, y, z]‖ = ‖A.primary 3 ![y, x, z]‖
  rotate : ∀ x y z, ‖A.primary 3 ![x, y, z]‖ = ‖A.primary 3 ![y, z, x]‖
  unit : ∀ x, A.primary 3 ![x, dual x, 0] = A.primary 2 ![x, dual x]
  reduce : ∀ z, ∃ u : ℂ, ‖u‖ = 1 ∧
    (P.tree 3 ![spin (probe z).1, spin (probe z).2, z]).Reads F
      (↑(A.norm (spin (probe z).1)) * ↑(A.norm (spin (probe z).2)) * u *
        ↑(‖(D z).vector (probe z)‖ ^ 2))

variable {D}

theorem charge_rule (laws : A.ProductLaws D) {x y z : Label} (h : A.support x y z) :
    (charge x + charge y + charge z) % 3 = 0 := by
  have he := laws.color x y z
  rw [← spinRotation_add, ← spinRotation_add] at he
  have ht : spinRotation (10 * charge x + 10 * charge y + 10 * charge z) = spinRotation 0 := by
    apply mul_right_cancel₀ h
    rw [he, show spinRotation 0 = 1 by simp [spinRotation], one_mul]
  rw [spinRotation_eq_iff] at ht
  omega

/-- In particular no hypothesis demands that a thermal triple be present. -/
theorem sphere (C : FourCuts P F) (laws : A.ProductLaws D) : Sphere A.support := by
  have rot : ∀ {x y z}, A.support x y z → A.support y z x := by
    intro x y z h
    exact norm_ne_zero_iff.mp ((laws.rotate x y z) ▸ norm_ne_zero_iff.mpr h)
  refine Sphere.ofWard laws.ward (A.charge_rule laws) ?_ rot ?_ ?_ (A.recut C rot)
  · intro x y z h
    exact norm_ne_zero_iff.mp ((laws.swap x y z) ▸ norm_ne_zero_iff.mpr h)
  · intro x
    unfold support
    rw [laws.unit]
    simpa only [dual_dual] using (C.cut 0 0 0 0 (dual x)).metric_ne A
  · intro z
    obtain ⟨u, hu, he⟩ := laws.reduce z
    have hn := A.norm_ne_of_cuts C
    have ha (i) : (A.norm i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hn i)
    have hv := norm_ne_zero_iff.mpr (probe_nonzero z (D z)).2
    have hphase : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
    refine ⟨(probe z).1, (probe z).2, ?_⟩
    unfold support
    rw [A.triple hn _ he]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (ha _) (ha _)) hphase)
        (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hv)))
      (mul_ne_zero (mul_ne_zero (ha _) (ha _)) (ha _))

theorem exactSupport (C : FourCuts P F) (laws : A.ProductLaws D) (x y z : Label) :
    A.primary 3 ![x, y, z] ≠ 0 ↔ incoming x y z :=
  (A.sphere C laws).exactSupport x y z

/-- Four- and six-spin agreement already transfer the entire product support.
The second hierarchy needs no independent crossing hypotheses. -/
theorem support_transfer (B : Realization P G) (C : FourCuts P F) (laws : A.ProductLaws D)
    (h₄ : Agree F G 4) (h₆ : Agree F G 6) (x y z : Label) :
    B.primary 3 ![x, y, z] ≠ 0 ↔ incoming x y z := by
  rw [← A.primary_eq_at B h₄ h₆ (A.norm_ne_of_cuts C) ![x, y, z]]
  exact A.exactSupport C laws x y z

end Realization

end StatMech.ThreeState.ProbeSewing
