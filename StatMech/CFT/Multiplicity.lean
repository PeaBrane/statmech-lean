module

public import StatMech.CFT.Generation
public import StatMech.CFT.Orbit
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Primary multiplicities from the four-spin orbit

The reflected pair coefficients are nonzero normalizations of squared norms.
The orbit determines their support, and exchange and color rotation determine
the dimensions of the projected spans. Passing to the whole primary space
uses two-spin generation and the primary projection of the generated space.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace StatMech.ThreeState

/-- The two neutral squares, at weights {0, 3} and {2/5, 7/5}. -/
def NeutralLabel (i j : Fin 6) : Prop :=
  (i < 2 ∧ j < 2) ∨ (2 ≤ i ∧ i < 4 ∧ 2 ≤ j ∧ j < 4)

instance (i j : Fin 6) : Decidable (NeutralLabel i j) := by unfold NeutralLabel; infer_instance

/-- The two charged diagonals, at weights 1/15 and 2/3. -/
def ChargedLabel (i j : Fin 6) : Prop := i = j ∧ 4 ≤ i

instance (i j : Fin 6) : Decidable (ChargedLabel i j) := by unfold ChargedLabel; infer_instance

def d4Multiplicity (i j : Fin 6) : ℕ :=
  if NeutralLabel i j then 1 else if ChargedLabel i j then 2 else 0

namespace Orbit
variable (O : Orbit)

/-- The equal-charge pairing has exactly two nonzero entries. -/
theorem charged_support (i j : Fin 6) : O.S i j ≠ 0 ↔ ChargedLabel i j := by
  rw [O.projectors.1, chargedProjector, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h, ChargedLabel]

/-- Either reflected neutral ordering gives exactly the eight neutral entries. -/
theorem neutral_support (i j : Fin 6) :
    (O.U i j ≠ 0 ↔ NeutralLabel i j) ∧ (O.V i j ≠ 0 ↔ NeutralLabel i j) := by
  by_cases h : NeutralLabel i j
  · have ht : ∀ a b, NeutralLabel a b → a < 4 ∧ (b = a ∨ b = mate a) := by decide
    obtain ⟨hi, hj⟩ := ht i j h
    obtain ⟨hu, hv, hm, hp⟩ := O.doublet i hi
    simp only [h, iff_true]
    rcases hj with rfl | rfl
    · rw [hu, hv]
      norm_num
    · have hn : O.U i (mate i) ≠ 0 := by
        intro he
        rw [he, zero_mul] at hp
        norm_num at hp
      exact ⟨hn, fun he ↦ hn (by rw [hm, he, neg_zero])⟩
  · have hd : O.D i j = 0 := by
      by_contra hn
      have ht : ∀ a b, Opposite a b → NeutralLabel a b := by decide
      exact h (ht i j ((exchange_conj_neg_iff O.D).mp O.odd i j hn))
    have hq : (O.U + O.V) i j = 0 := by
      rw [O.projectors.2, neutralProjector, Matrix.diagonal_apply]
      split
      · subst j
        have hi : ¬ i < 4 := fun hi ↦ h ((show ∀ a, a < 4 → NeutralLabel a a by decide) i hi)
        exact ite_eq_right hi
      · rfl
    simp only [D, Matrix.sub_apply, Matrix.add_apply] at hd hq
    simp only [h, iff_false, ne_eq, not_not]
    constructor
    · linear_combination hq / 2 + hd / 2
    · linear_combination hq / 2 - hd / 2

end Orbit

namespace Generation

/-- Equal charges add modulo three. The two total charges are −1 and +1. -/
def colorPhase (a : Bool) := spinRotation (if a then -10 else 10)

theorem colorPhase_injective : Function.Injective colorPhase := by
  intro a b he
  unfold colorPhase at he
  rw [spinRotation_eq_iff] at he
  cases a <;> cases b <;> first | rfl | norm_num at he

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- The overall complex normalization includes the coordinate factors of the cut. -/
def Reflected (entry : ℂ) (v : M) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ entry = c * ⟪v, v⟫_ℂ

theorem Reflected.nonzero {entry : ℂ} {v : M} (h : Reflected entry v) :
    v ≠ 0 ↔ entry ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  simp [hc]

/-- Data at one ordered joint label. Reflection with conjugate exterior charges
is required for each equal pair and one neutral ordering. The two charged vectors
belong to the same color-rotation representation. Their independence is derived. -/
structure PairDictionary (O : Orbit) (i j : Fin 6)
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℂ M] where
  vector : Bool × Bool → M
  equal : ∀ a, Reflected (O.S i j) (vector (a, a))
  mixed : Reflected (O.U i j) (vector (false, true)) ∨
    Reflected (O.V i j) (vector (false, true))
  reverse : phase i • vector (true, false) = phase j • vector (false, true)
  rotation : Module.End ℂ M
  color : ∀ a, rotation (vector (a, a)) = colorPhase a • vector (a, a)

namespace PairDictionary
variable {O : Orbit} {i j : Fin 6} (D : PairDictionary O i j M)

theorem charged (a : Bool) : D.vector (a, a) ≠ 0 ↔ ChargedLabel i j :=
  (D.equal a).nonzero.trans (O.charged_support i j)

theorem neutral : D.vector (false, true) ≠ 0 ↔ NeutralLabel i j := by
  rcases D.mixed with h | h
  · exact h.nonzero.trans (O.neutral_support i j).1
  · exact h.nonzero.trans (O.neutral_support i j).2

theorem independence (h : ChargedLabel i j) :
    LinearIndependent ℂ (fun a ↦ D.vector (a, a)) :=
  D.rotation.eigenvectors_linearIndependent' colorPhase colorPhase_injective _
    fun a ↦ ⟨Module.End.mem_eigenspace_iff.mpr (D.color a), (D.charged a).mpr h⟩

def pairSpan := Submodule.span ℂ (Set.range D.vector)

/-- Exchange eliminates the second neutral ordering before counting dimensions. -/
theorem span_le (S : Submodule ℂ M) :
    D.pairSpan ≤ S ↔ (∀ a, D.vector (a, a) ∈ S) ∧ D.vector (false, true) ∈ S := by
  rw [pairSpan, Submodule.span_le]
  constructor
  · exact fun h ↦ ⟨fun a ↦ h ⟨(a, a), rfl⟩, h ⟨(false, true), rfl⟩⟩
  rintro ⟨ha, hb⟩ _ ⟨⟨a, b⟩, rfl⟩
  cases a <;> cases b
  · exact ha false
  · exact hb
  · apply (S.smul_mem_iff (phase_ne_zero i)).mp
    rw [D.reverse]
    exact S.smul_mem _ hb
  · exact ha true

theorem charged_zero (h : ¬ ChargedLabel i j) (a : Bool) : D.vector (a, a) = 0 :=
  not_ne_iff.mp (mt (D.charged a).mp h)

theorem neutral_zero (h : ¬ NeutralLabel i j) : D.vector (false, true) = 0 :=
  not_ne_iff.mp (mt D.neutral.mp h)

theorem span_neutral (h : NeutralLabel i j) :
    D.pairSpan = Submodule.span ℂ {D.vector (false, true)} := by
  have hc : ¬ ChargedLabel i j :=
    (show ∀ a b, NeutralLabel a b → ¬ ChargedLabel a b by decide) i j h
  refine le_antisymm ((D.span_le _).mpr ⟨?_, Submodule.mem_span_singleton_self _⟩) ?_
  · intro a
    rw [D.charged_zero hc]
    exact Submodule.zero_mem _
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ((D.span_le _).mp le_rfl).2

theorem span_charged (h : ChargedLabel i j) :
    D.pairSpan = Submodule.span ℂ (Set.range fun a ↦ D.vector (a, a)) := by
  have hn : ¬ NeutralLabel i j :=
    (show ∀ a b, ChargedLabel a b → ¬ NeutralLabel a b by decide) i j h
  refine le_antisymm ((D.span_le _).mpr ⟨fun a ↦ Submodule.subset_span ⟨a, rfl⟩, ?_⟩) ?_
  · rw [D.neutral_zero hn]
    exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact ((D.span_le _).mp le_rfl).1 a

theorem span_zero (hn : ¬ NeutralLabel i j) (hc : ¬ ChargedLabel i j) : D.pairSpan = ⊥ := by
  apply bot_unique
  rw [D.span_le]
  simp [D.charged_zero hc, D.neutral_zero hn]

/-- Counts the pair projections alone, even in an infinite-dimensional ambient space. -/
theorem span_dimension : Module.finrank ℂ D.pairSpan = d4Multiplicity i j := by
  unfold d4Multiplicity
  split
  next hn => rw [D.span_neutral hn, finrank_span_singleton (D.neutral.mpr hn)]
  next hn =>
    split
    next hc => rw [D.span_charged hc, finrank_span_eq_card (D.independence hc)]; rfl
    next hc => rw [D.span_zero hn hc, finrank_bot]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A primary projection at this label. Its restriction to the two-spin space
lands in the ordered pair span by the coordinate factors and Ward transfer.
For the vacuum and spin labels this also needs the lower-word projections. -/
def Projects (T : SpinTower H) : Prop :=
  ∃ π : H →ₗ[ℂ] M, Function.Surjective π ∧ ∀ x ∈ T.V 2, π x ∈ D.pairSpan

/-- A sufficient projection test on generators, e.g. finite descendants of words
of length at most two. Zero projections are included by taking scalar zero. -/
structure Cut (T : SpinTower H) where
  project : H →L[ℂ] M
  onto : Function.Surjective project
  generators : Set H
  dense : (T.V 2).toSubmodule ≤ (Submodule.span ℂ generators).topologicalClosure
  coefficient : ∀ x ∈ generators, ∃ q c, project x = (c : ℂ) • D.vector q

/-- Closure does not create extra primary copies. This uses finite dimensionality
only of the span of the four coefficients, without any finiteness assumption on M. -/
theorem Cut.projects {T : SpinTower H} (C : D.Cut T) : D.Projects T := by
  have h : Submodule.span ℂ C.generators ≤ D.pairSpan.comap C.project.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    change C.project x ∈ D.pairSpan
    obtain ⟨q, c, he⟩ := C.coefficient x hx
    rw [he]
    exact D.pairSpan.smul_mem c (Submodule.subset_span ⟨q, rfl⟩)
  let : Module.Finite ℂ D.pairSpan := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hc : IsClosed ((D.pairSpan.comap C.project.toLinearMap : Submodule ℂ H) : Set H) :=
    D.pairSpan.isClosed_of_finiteDimensional.preimage C.project.continuous
  exact ⟨C.project.toLinearMap, C.onto, C.dense.trans
    (Submodule.topologicalClosure_minimal _ h hc)⟩

theorem spans {T : SpinTower H} (hT : T.V 2 = ⊤) (hp : D.Projects T) :
    D.pairSpan = ⊤ := by
  obtain ⟨π, hs, he⟩ := hp
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := hs y
  exact he x (by rw [hT]; exact ClosedSubmodule.mem_top)

theorem dimension {T : SpinTower H} (hT : T.V 2 = ⊤) (hp : D.Projects T) :
    Module.Finite ℂ M ∧ Module.finrank ℂ M = d4Multiplicity i j := by
  have hs := D.spans hT hp
  refine ⟨Module.Finite.of_fg_top ?_, ?_⟩
  · rw [← hs]
    exact Submodule.fg_span (Set.finite_range _)
  · rw [← D.span_dimension, hs, finrank_top]

/-- Each nontrivial color character occurs on exactly one line of either
charged diagonal. The eigenline is the projection of the corresponding pair. -/
theorem charge_line {T : SpinTower H} (hT : T.V 2 = ⊤) (hp : D.Projects T)
    (hc : ChargedLabel i j) (a : Bool) :
    D.rotation.eigenspace (colorPhase a) = Submodule.span ℂ {D.vector (a, a)} ∧
    Module.finrank ℂ (D.rotation.eigenspace (colorPhase a)) = 1 := by
  let L (b : Bool) := Submodule.span ℂ {D.vector (b, b)}
  have hl (b) : L b ≤ D.rotation.eigenspace (colorPhase b) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Module.End.mem_eigenspace_iff.mpr (D.color b))
  have hall : ⊤ ≤ L a ⊔ L (!a) := by
    rw [← D.spans hT hp, D.span_charged hc]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    rcases (show b = a ∨ b = !a by cases a <;> cases b <;> decide) with rfl | rfl
    · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have he : D.rotation.eigenspace (colorPhase a) = L a := by
    refine le_antisymm ?_ (hl a)
    intro x hx
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (hall (Submodule.mem_top (x := x)))
    have hw' := (D.rotation.eigenspace (colorPhase a)).sub_mem hx (hl a hu)
    rw [add_sub_cancel_left, Module.End.mem_eigenspace_iff] at hw'
    have hz : w = 0 := by
      by_contra hn
      have e := hw'.symm.trans (Module.End.mem_eigenspace_iff.mp (hl (!a) hw))
      have hne : a ≠ !a := by cases a <;> decide
      exact hne (colorPhase_injective (smul_left_injective ℂ hn e))
    rwa [hz, add_zero]
  exact ⟨he, by rw [he]; exact finrank_span_singleton ((D.charged a).mpr hc)⟩

end PairDictionary

theorem d4_count : ∑ i, ∑ j, d4Multiplicity i j = 12 := by decide

/-- The polynomial in the unshifted chiral characters in (10.2).
The two families of variables can be specialized independently. -/
theorem d4_polynomial (x y : Fin 6 → ℂ) :
    ∑ i, ∑ j, (d4Multiplicity i j : ℂ) * x i * y j =
      (x 0 + x 1) * (y 0 + y 1) + (x 2 + x 3) * (y 2 + y 3) +
        2 * x 4 * y 4 + 2 * x 5 * y 5 := by
  norm_num [Fin.sum_univ_succ, d4Multiplicity, NeutralLabel, ChargedLabel]
  ring

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {T : SpinTower H} {O : Orbit}
  {P : Fin 6 → Fin 6 → Type*} [∀ i j, NormedAddCommGroup (P i j)]
  [∀ i j, InnerProductSpace ℂ (P i j)]

/-- All 36 label multiplicities and the total primary dimension. The spaces can be
infinite-dimensional a priori. The exact rank is a consequence of generation,
the projection dictionary and the braid orbit. -/
theorem exact_spectrum (hT : T.V 2 = ⊤) (D : ∀ i j, PairDictionary O i j (P i j))
    (hp : ∀ i j, (D i j).Projects T) :
    (∀ i j, Module.Finite ℂ (P i j) ∧ Module.finrank ℂ (P i j) = d4Multiplicity i j) ∧
    Module.finrank ℂ (∀ i j, P i j) = 12 := by
  have hs := fun i j ↦ (D i j).dimension hT (hp i j)
  refine ⟨hs, ?_⟩
  let : ∀ i j, Module.Finite ℂ (P i j) := fun i j ↦ (hs i j).1
  rw [Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi_fintype, fun i j ↦ (hs i j).2]
  exact d4_count

/-- Combine the analytic generation criterion with the reflected orbit and the
projection test on a dense set of generators. The multiplicities refer to the
six-by-six candidate spectrum. Identifying the radial model and proving its
Virasoro labels lie in this list are external inputs. -/
theorem spectrum_of_charts {I : Type*}
    (triple : (Fin 3 → Bool) → Config → H)
    (test : I → (H ⧸ (T.V 2).toSubmodule) →ₗ[ℂ] ℂ) (label : I → Fin 6)
    (separate : (∀ i s x, Function.Injective x →
      test i ((T.V 2).toSubmodule.mkQ (triple s x)) = 0) → T.V 3 ≤ T.V 2)
    (charts : ∀ i s, ∃ A : ChiralAtlas
        (fun x ↦ test i ((T.V 2).toSubmodule.mkQ (triple s x))),
      A.Dilation (((scaledWeight (label i) : ℝ) - 3) / 15) ∧
      ∀ p ∈ pairs 3, ∀ y : Config, y p.1 = y p.2 →
        (∀ q ∈ pairs 3, y q.1 = y q.2 → q = p) →
        Nonempty (PairGerm (label i) (s p.1 == s p.2) A.length p y))
    (D : ∀ i j, PairDictionary O i j (P i j)) (C : ∀ i j, (D i j).Cut T) :
    T.V 2 = ⊤ ∧
    (∀ i j, Module.Finite ℂ (P i j) ∧ Module.finrank ℂ (P i j) = d4Multiplicity i j) ∧
    (∀ i j, ChargedLabel i j → ∀ a,
      Module.finrank ℂ ((D i j).rotation.eigenspace (colorPhase a)) = 1) ∧
    Module.finrank ℂ (∀ i j, P i j) = 12 := by
  have hT := two_spin_generation T triple test label separate charts
  have hp := fun i j ↦ (C i j).projects (D i j)
  obtain ⟨hd, ht⟩ := exact_spectrum hT D hp
  exact ⟨hT, hd, fun i j hc a ↦ ((D i j).charge_line hT (hp i j) hc a).2, ht⟩

/-- Character identity after specializing the second family to conjugate values.
Analytic existence of the irreducible characters and traces is separate. -/
theorem character (hT : T.V 2 = ⊤) (D : ∀ i j, PairDictionary O i j (P i j))
    (hp : ∀ i j, (D i j).Projects T) (χ : Fin 6 → ℂ) :
    ∑ i, ∑ j, (Module.finrank ℂ (P i j) : ℂ) * χ i * star (χ j) =
      (χ 0 + χ 1) * star (χ 0 + χ 1) + (χ 2 + χ 3) * star (χ 2 + χ 3) +
        2 * χ 4 * star (χ 4) + 2 * χ 5 * star (χ 5) := by
  simp_rw [fun i j ↦ ((exact_spectrum hT D hp).1 i j).2, star_add]
  exact d4_polynomial χ (fun i ↦ star (χ i))

end Generation
end StatMech.ThreeState
