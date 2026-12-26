module

public import StatMech.FK.Tiles.ArrowLimit
public import StatMech.FK.Tiles.LatticeRoot
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Fixed support for the labeled mixed stencil

Reindex the eight choices before mapping them to diagrams, so coincident terms keep
their multiplicities. The accounting tags can change with the torus because the
arrow reading uses bases only on the walls.
-/

@[expose] public section
noncomputable section
open Filter Finset MeasureTheory
namespace StatMech.Tiles
open Diagram LocalLaw

namespace PlaneTrace

variable {L : ℕ → ℕ} {D : ∀ k, Diagram (L k)} {F : Finset Port} {N : ∀ k, Comb (L k)}

/-- Arbitrary off-wall bases preserve both the support and the data read on it. -/
theorem FixedData.retag (h : FixedData D F) (t : ∀ k, Flag (L k) → ℝ) :
    FixedData (fun k ↦ (D k).retag (t k)) F := by
  refine ⟨h.support, ?_⟩
  filter_upwards [h.agree] with k hk
  filter_upwards [hk] with j hj p hp
  have e := hj p hp
  refine ⟨e.wall, ?_, e.high, e.string, e.source⟩
  intro hw
  change (D k).wall (proj (L k) p) = true at hw
  simpa only [Diagram.retag, ← e.wall, hw, ite_true] using e.base hw

/-- Use any exhaustive enumeration of a finite assignment type. Only assignments have
to be distinct. Different assignments may give the same coefficient and diagram. -/
def FixedSum.ofFinite {ι : Type*} [Finite ι] (coeff : ι → ℂ)
    (term : ι → ∀ k, Diagram (L k)) (ports : ι → Finset Port)
    (fixed : ∀ i, FixedData (term i) (ports i))
    (xs : List ι) (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (perm : ∀ᶠ k in atTop, (N k).Perm (xs.map fun i ↦ (coeff i, term i k))) :
    FixedSum N := by
  let e := (Finite.equivFin ι).symm
  refine ⟨Nat.card ι, coeff ∘ e, term ∘ e, ports ∘ e, fun i ↦ fixed (e i), ?_⟩
  have reindex : xs.Perm (List.ofFn e) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_ofFn.mpr e.injective)).mpr
    intro i
    exact ⟨fun _ ↦ List.mem_ofFn.mpr (e.surjective i), fun _ ↦ all i⟩
  filter_upwards [perm] with k hk
  refine hk.trans ?_
  simpa only [List.map_ofFn, Function.comp_def] using
    reindex.map (fun i ↦ (coeff i, term i k))

/-- Specialization to the enumeration used for products of box assignments. -/
def FixedSum.ofFintype {ι : Type*} [Fintype ι] (coeff : ι → ℂ)
    (term : ι → ∀ k, Diagram (L k)) (ports : ι → Finset Port)
    (fixed : ∀ i, FixedData (term i) (ports i))
    (perm : ∀ᶠ k in atTop, (N k).Perm (univ.toList.map fun i ↦ (coeff i, term i k))) :
    FixedSum N :=
  ofFinite coeff term ports fixed univ.toList (nodup_toList _)
    (fun i ↦ mem_toList.mpr (mem_univ i)) perm

end PlaneTrace

/-- The original mixed numerator is recovered on each torus before taking limits. -/
theorem TorusStencil.initial_value (t : TorusStencil) (lam : ℝ) (G : ℝ → ℝ)
    (T R : Flag t.M → ℝ) :
    Comb.value lam (t.initial lam G T R).terms = t.root lam := by
  rw [← root_labeled t G T R, root, stencil_eq]
  rfl

/-- The empty arrow factor and the common scalar in the denominator are unchanged. -/
theorem TorusStencil.denominator_labeled (t : TorusStencil) (lam : ℝ) (G : ℝ → ℝ)
    (T R : Flag t.M → ℝ) : (t.labeled G T R).denominator lam = t.denominator lam := rfl

namespace PlaneTrace.Routes.Projects

variable {seq : ℕ → TorusStencil} {routes : Routes} {F : Finset Port}
  (h : routes.Projects seq) (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
  (hd : FixedData (fun k ↦ (seq k).D) F) (lam : ℝ) (B : FeatureCosts) (n : ℕ)
  (T R : ∀ k, Flag (seq k).M → ℝ)

/-- The actual root of the lattice family has a fixed sum representation at fixed mesh.
Neither tip nor fragment tags require any support or agreement hypothesis. -/
def fixedRoot :
    FixedSum (fun k ↦ ((seq k).initial lam (B.G lam n) (T k) (R k)).terms) :=
  FixedSum.ofFinite (fun x : Fin 2 × Fin 2 × Fin 2 ↦ Complex.I ^ (x.1 : ℕ))
    (fun x k ↦ ((seq k).labeled (B.G lam n) (T k) (R k)).inserted lam x.1 x.2.1 x.2.2)
    (fun _ ↦ F ∪ routes.ports)
    (fun x ↦ (h.inserted hM hd lam x.1 x.2.1 x.2.2).retag
      (fun k ↦ FeatureLog.tags ((seq k).D.featureLogs (B.G lam n) (T k) (R k))))
    (List.finRange 2 ×ˢ (List.finRange 2 ×ˢ List.finRange 2))
    (by decide) (by decide) (Eventually.of_forall fun _ ↦ List.Perm.refl _)

theorem fixedRoot_size : (h.fixedRoot hM hd lam B n T R).size = 8 := by
  change Nat.card (Fin 2 × Fin 2 × Fin 2) = 8
  simp [Nat.card_eq_fintype_card]

theorem fixedRoot_ports (i) :
    (h.fixedRoot hM hd lam B n T R).ports i = F ∪ routes.ports := rfl

/-- The plane total for the labeled root is the original eight-term reading, in
units of the empty arrow sum. No angular or leaf estimates enter this identity. -/
theorem fixedRoot_total {μ : Measure Plane} [IsProbabilityMeasure μ]
    (H : ReferenceLaw lam (fun k ↦ ((seq k).M : ℕ)) μ) :
    H.total (h.fixedRoot H.grows hd lam B n T R) =
      TorusStencil.eight (fun e i j ↦ ∫ ω, H.read (h.inserted H.grows hd lam e i j) ω ∂μ) := by
  refine tendsto_nhds_unique ((H.tendsto_total (h.fixedRoot H.grows hd lam B n T R)).congr' ?_)
    (h.root_limit H hd)
  exact Eventually.of_forall fun k ↦ congrArg (· / (empty (seq k).M).value lam)
    ((seq k).initial_value lam (B.G lam n) (T k) (R k))

end PlaneTrace.Routes.Projects
end StatMech.Tiles
