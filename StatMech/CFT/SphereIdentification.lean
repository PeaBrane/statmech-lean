module

public import StatMech.CFT.FourComparison
public import StatMech.CFT.IncomingDual
public import StatMech.CFT.VacuumPair
public import StatMech.Potts.ArmNormalization

/-!
# Three-state Potts, from the point-spin inputs to sphere coefficients

This follows §§2, 8, 11 and 12 of Pei, *The spin-generated conformal field theory
of the critical three-state Potts model* (revised edition). The moment comparison
uses the weighted cancellation of §12 directly. All reference expansions are in
the original spin bases. Only after proving the product identity do we rescale.

The point limits, quantitative neutral estimate, scalar path expansions and
reference model remain inputs. No algebra of microscopic lattice composites is used.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState

/-- Normalized spin tops in the reference algebra, before matching the triples. -/
structure ReferenceSpins (G : Correlations) (b : Bool → ℂ) : Prop where
  base : SpinBase G
  selection : ∀ {n} (s : Fin n → Bool) {x}, Function.Injective x →
    ∑ i, clock (s i) ≠ 0 → G n s x = 0
  permute : ∀ (s : Fin 4 → Bool) {x}, Function.Injective x →
    ∀ e : Equiv.Perm (Fin 4), G 4 (s ∘ e) (x ∘ e) = G 4 s x
  three : ∀ a x, Function.Injective x → G 3 (fun _ ↦ a) x = b a * threeFactor x
  vacuum : ReferenceGauge.UnitVacuum G

/-- In the common path coordinates each side has its own scalar realization.
No moment equality or equality of reference couplings is prescribed. -/
structure SphereComparison (F G : Correlations) (g : ℝ) (b : Bool → ℂ) : Prop where
  reference : ReferenceSpins G b
  four : FourComparison F G g b
  higher : Fusion.CommonFrames F G g b

variable {F G : Correlations} {g : ℝ} {b : Bool → ℂ}

theorem SphereComparison.gauge (h : SphereComparison F G g b) : ReferenceGauge F G g b :=
  ⟨h.reference.base, h.reference.selection, h.reference.permute, h.reference.three,
    h.reference.vacuum, h.four.charts⟩

/-- The reference in the basis fixed by the positive spin triple. -/
abbrev matchedSpins (G : Correlations) (g : ℝ) (b : Bool → ℂ) :=
  rephase G (ReferenceGauge.scale g b)

/-- The normalization lemma of §12. Even the nonvanishing of the two reference
triples follows from comparison with the positive spin coefficient. -/
theorem SphereComparison.identify (h : SphereComparison F G g b) (hf : SpinLaws F)
    (hb : SpinBase F) (ht : ThreeForm F g) (hv : ReferenceGauge.UnitVacuum F) (hg : 0 < g) :
    b true * b false = (g : ℂ) ^ 2 ∧ ∀ k, Agree F (matchedSpins G g b) k := by
  have hp := h.gauge.product_eq hf ht hv
  obtain ⟨hu, h₁, h₂⟩ := ReferenceGauge.scale_spec hp hg
  refine ⟨hp, h.gauge.reconstruct hf hb ht hv hg (h.higher.compare hu ?_)⟩
  rintro (_ | _)
  · exact h₂
  · exact h₁

namespace SquareBox.ArmInput

variable (A : ArmInput)

/-- A unit vacuum coefficient for the point-spin limits suffices to identify all separated spin
moments with those of the matched reference. -/
theorem spin_identification_of_vacuum (hv : ReferenceGauge.UnitVacuum A.F)
    (h : SphereComparison A.F G A.K b) :
    b true * b false = (A.K : ℂ) ^ 2 ∧ ∀ k, Agree A.F (matchedSpins G A.K b) k :=
  h.identify A.laws A.base A.triple hv A.K_pos

/-- The upper bound in Proposition 2.1 suffices, since the sign of the
centered difference follows from finite-network positivity. -/
theorem spin_identification (upper : NeutralPairUpper A.F)
    (h : SphereComparison A.F G A.K b) :
    b true * b false = (A.K : ℂ) ^ 2 ∧ ∀ k, Agree A.F (matchedSpins G A.K b) k := by
  obtain ⟨M, hs⟩ := A.finite
  exact A.spin_identification_of_vacuum (upper.unitVacuum hs (hs.pairScaling A.base)) h

/-- With a unit vacuum coefficient, one lower bound on the box radius makes the square boxes
converge to the rephased reference for every cube root. -/
theorem square_to_reference_of_vacuum (hv : ReferenceGauge.UnitVacuum A.F)
    (h : SphereComparison A.F G A.K b) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ r : ℕ → ℕ, (∀ᶠ k in atTop, R k ≤ r k) →
      ∀ u : ℂ, u ^ 3 * b true = (A.K : ℂ) →
        SpinLimit (fun k ↦ mesh A.paperScale A.paperScale_pos k (r k)) (rephase G u) := by
  obtain ⟨hp, ha⟩ := A.spin_identification_of_vacuum hv h
  obtain ⟨_, hu, _⟩ := ReferenceGauge.scale_spec hp A.K_pos
  obtain ⟨R, hR, hr⟩ := (exhaustion A.paperScale A.paperScale_pos).threshold A.paper_limit
  refine ⟨R, hR, ?_⟩
  intro r hrr u h₁ n s x hx
  rw [← (ha n s x hx).trans (h.gauge.scale_independent A.K_pos hu h₁ n s x hx)]
  exact hr r hrr s x hx

/-- For the actual square boxes with the §2 field factor, a single radius
threshold works simultaneously for all words. All three choices of the reference
cube root give the same separated correlations. -/
theorem square_to_reference (upper : NeutralPairUpper A.F)
    (h : SphereComparison A.F G A.K b) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ r : ℕ → ℕ, (∀ᶠ k in atTop, R k ≤ r k) →
      ∀ u : ℂ, u ^ 3 * b true = (A.K : ℂ) →
        SpinLimit (fun k ↦ mesh A.paperScale A.paperScale_pos k (r k)) (rephase G u) := by
  obtain ⟨M, hs⟩ := A.finite
  exact A.square_to_reference_of_vacuum (upper.unitVacuum hs (hs.pairScaling A.base)) h

open ProbeSewing ProductSupport

variable {P : Probes Label}

/-- With a unit vacuum coefficient and nondegenerate four-point cuts, the matched reference has
the same norms, primary tensors and signed product coefficients as the point-spin limits. -/
theorem sphere_identification_of_vacuum (hv : ReferenceGauge.UnitVacuum A.F)
    (h : SphereComparison A.F G A.K b)
    (L : Realization P A.F) (cuts : FourCuts P A.F) :
    Nonempty (Realization P (matchedSpins G A.K b)) ∧
      ∀ B : Realization P (matchedSpins G A.K b),
        L.norm = B.norm ∧ L.primary = B.primary ∧ L.primaryOutput = B.primaryOutput := by
  have ha := (A.spin_identification_of_vacuum hv h).2
  have hn := L.norm_ne_of_cuts cuts
  exact ⟨⟨L.transfer ha⟩, fun B ↦
    ⟨L.norm_eq B (ha 4), L.primary_eq B ha hn, L.primaryOutput_eq B ha hn⟩⟩

/-- With nondegenerate four-point cuts, the reference has the same normalized
sphere tensors in every arity. The product output includes the incoming dual sign. -/
theorem sphere_identification (upper : NeutralPairUpper A.F)
    (h : SphereComparison A.F G A.K b)
    (L : Realization P A.F) (cuts : FourCuts P A.F) :
    Nonempty (Realization P (matchedSpins G A.K b)) ∧
      ∀ B : Realization P (matchedSpins G A.K b),
        L.norm = B.norm ∧ L.primary = B.primary ∧ L.primaryOutput = B.primaryOutput := by
  obtain ⟨M, hs⟩ := A.finite
  exact A.sphere_identification_of_vacuum (upper.unitVacuum hs (hs.pairScaling A.base)) h L cuts

/-- With a unit vacuum coefficient and the spin-side product laws, the reference coefficient is
nonzero exactly on the allowed triples of labels. -/
theorem product_support_of_vacuum {O : Orbit} {V : Label → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    {D : ∀ z, Generation.PairDictionary O (left z) (right z) (V z)}
    (hv : ReferenceGauge.UnitVacuum A.F) (h : SphereComparison A.F G A.K b)
    (L : Realization P A.F) (cuts : FourCuts P A.F) (laws : L.ProductLaws D)
    (B : Realization P (matchedSpins G A.K b)) (x y z : Label) :
    B.primaryOutput x y z ≠ 0 ↔ allowed x y z := by
  rw [← ((A.sphere_identification_of_vacuum hv h L cuts).2 B).2.2, L.primaryOutput_support]
  exact (L.sphere cuts laws).output x y z

/-- The support theorem uses Ward tests and recutting on the spin side only. -/
theorem product_support {O : Orbit} {V : Label → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)]
    {D : ∀ z, Generation.PairDictionary O (left z) (right z) (V z)}
    (upper : NeutralPairUpper A.F) (h : SphereComparison A.F G A.K b)
    (L : Realization P A.F) (cuts : FourCuts P A.F) (laws : L.ProductLaws D)
    (B : Realization P (matchedSpins G A.K b)) (x y z : Label) :
    B.primaryOutput x y z ≠ 0 ↔ allowed x y z := by
  obtain ⟨M, hs⟩ := A.finite
  exact A.product_support_of_vacuum (upper.unitVacuum hs (hs.pairScaling A.base)) h L cuts
    laws B x y z

end SquareBox.ArmInput
end StatMech.ThreeState
