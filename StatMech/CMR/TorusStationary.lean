module

public import StatMech.CMR.Torus
public import StatMech.CMR.CompactLimit

/-! Translation invariance of the periodic CMR law. We first reindex the
disorder, both replicas and blue bonds by a finite graph symmetry, retaining
the two partition-function factors attached to each realization. -/
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
namespace StatMech.CMR

variable {V : Type*} [AddGroup V] {F : LocalVolume V} {H : SimpleGraph V} {t : V}

/-- A translation of the ambient graph which lifts to a symmetry of a volume. -/
structure LocalVolume.Translation (F : LocalVolume V) (H : SimpleGraph V) (t : V) where
  vertex : Equiv.Perm F.T
  edge : Equiv.Perm F.E
  src : ∀ e, F.G.src (edge e) = vertex (F.G.src e)
  dst : ∀ e, F.G.dst (edge e) = vertex (F.G.dst e)
  proj : ∀ x, F.π (x + t) = vertex (F.π x)
  adj : ∀ x y, H.Adj (x + t) (y + t) ↔ H.Adj x y

namespace LocalVolume.Translation

variable (a : F.Translation H t)

private def pull {α : Type*} (e : Equiv.Perm α) : Equiv.Perm (α → Bool) :=
  Equiv.arrowCongr e.symm (Equiv.refl _)

private theorem mem_pull (A : Finset F.E) (e : F.E) :
    e ∈ a.edge.symm.finsetCongr A ↔ a.edge e ∈ A := by
  simp [Equiv.finsetCongr_apply]

private theorem hits (x y : V) (e : F.E) :
    F.Hits (x + t) (y + t) (a.edge e) ↔ F.Hits x y e := by
  simp only [Hits, a.src, a.dst, a.proj, a.vertex.injective.eq_iff]

theorem graph_adj (A : Finset F.E) (x y : V) :
    (F.graph H A).Adj (x + t) (y + t) ↔
      (F.graph H (a.edge.symm.finsetCongr A)).Adj x y := by
  simp only [graph, a.adj]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨e, rfl⟩ := a.edge.surjective e
    exact ⟨e, (a.mem_pull A e).mpr he, (a.hits x y e).mp h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨a.edge e, (a.mem_pull A e).mp he, (a.hits x y e).mpr h⟩

private theorem boltzmann_pull (β : ℝ) (η : F.E → Bool) (σ : F.T → Bool) :
    boltzmann F.G (fun _ => β) (pull a.edge η) (pull a.vertex σ) =
      boltzmann F.G (fun _ => β) η σ := by
  apply Fintype.prod_equiv a.edge
  intro e
  simp [a.src, a.dst, pull]

private theorem partition_pull (β : ℝ) (η : F.E → Bool) :
    partitionSum F.G β (pull a.edge η) = partitionSum F.G β η := by
  symm
  exact Fintype.sum_equiv (pull a.vertex) _ _ fun σ => (a.boltzmann_pull β η σ).symm

private theorem mass_pull (β : ℝ) (η : F.E → Bool) (σ τ : F.T → Bool) (A : Finset F.E) :
    annealedMass F.G β (pull a.edge η) (pull a.vertex σ) (pull a.vertex τ)
      (a.edge.symm.finsetCongr A) = annealedMass F.G β η σ τ A := by
  rw [annealedMass, annealedMass, pairMass, pairMass, a.boltzmann_pull,
    a.boltzmann_pull, a.partition_pull]
  congr 1
  apply Fintype.prod_equiv a.edge
  intro e
  simp only [a.mem_pull, openProb, a.src, a.dst]
  rfl

end LocalVolume.Translation

namespace Canonical

def shift (t : V) (ω : Config V) : Config V :=
  (fun x => ω.1 (x + t), fun x y => ω.2 (x + t) (y + t))

theorem continuous_shift (t : V) : Continuous (shift t) :=
  (continuous_pi fun x => (continuous_apply (x + t)).comp continuous_fst).prodMk
    (continuous_pi fun x => continuous_pi fun y =>
      (continuous_apply (y + t)).comp ((continuous_apply (x + t)).comp continuous_snd))

theorem q_shift (t : V) (ω : Config V) (x : V) : q (shift t ω) x = q ω (x + t) := rfl

theorem b_shift (t : V) (ω : Config V) (x y : V) :
    (b (shift t ω)).Adj x y ↔ (b ω).Adj (x + t) (y + t) := by
  simp only [b, shift, ne_eq, add_left_inj]

variable [Countable V]

/-- A continuous spatial shift preserving each probability measure also
preserves any weak limit, without an ergodicity hypothesis. -/
theorem stationary_limit {μ : ProbabilityMeasure (Config V)}
    {ν : ℕ → ProbabilityMeasure (Config V)} (h : Tendsto ν atTop (nhds μ))
    (t : V) (hν : ∀ n, (ν n).map (shift t) = ν n) :
    MeasurePreserving (shift t) (μ : Measure _) (μ : Measure _) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ h (continuous_shift t)
  have he : μ.map (shift t) = μ :=
    tendsto_nhds_unique ht (show Tendsto (fun n => (ν n).map (shift t)) atTop (nhds μ) by
      simpa only [hν] using h)
  exact ⟨(continuous_shift t).measurable, congrArg ProbabilityMeasure.toMeasure he⟩

end Canonical

namespace LocalVolume.Translation

open Canonical
variable (a : F.Translation H t)

private theorem shift_encode (σ τ : F.T → Bool) (A : Finset F.E) :
    shift t (encode (fun x => σ (F.π x) ^^ τ (F.π x)) (F.graph H A)) =
      encode (fun x => pull a.vertex σ (F.π x) ^^ pull a.vertex τ (F.π x))
        (F.graph H (a.edge.symm.finsetCongr A)) := by
  apply Prod.ext
  · funext x
    simp [shift, encode, pull, a.proj]
  · funext x y
    apply Bool.eq_iff_iff.mpr
    simpa only [shift, encode, decide_eq_true_eq] using a.graph_adj A x y

include a in
/-- Each lifted symmetry preserves the law on the entire configuration space. -/
theorem map_law [Countable V] (β : ℝ) (hβ : 0 ≤ β) :
    (law F H β hβ).map (shift t) = law F H β hβ := by
  classical
  apply Subtype.ext
  apply Measure.ext
  intro S hS
  have hm := (continuous_shift t).measurable
  change (law F H β hβ : Measure _).map (shift t) S = (law F H β hβ : Measure _) S
  rw [Measure.map_apply hm hS]
  suffices he : (law F H β hβ : Measure (Config V)).real (shift t ⁻¹' S) =
      (law F H β hβ : Measure (Config V)).real S by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal he
  rw [law_apply F H β hβ _ (hm hS), law_apply F H β hβ _ hS]
  congr 1
  refine Fintype.sum_equiv (pull a.vertex) _ _ fun σ =>
    Fintype.sum_equiv (pull a.vertex) _ _ fun τ =>
    Fintype.sum_equiv (pull a.edge) _ _ fun η =>
    Fintype.sum_equiv a.edge.symm.finsetCongr _ _ fun A => ?_
  simp only [Set.mem_preimage, a.shift_encode, a.mass_pull]

end LocalVolume.Translation

namespace Torus

variable {d : ℕ}

/-- Translate the tail of each torus bond, keeping its positive direction. -/
def translation (L : ℕ) [NeZero L] (t : Fin d → ℤ) :
    (volume d L).Translation (grid d) t where
  vertex := show Equiv.Perm (Fin d → ZMod L) from Equiv.addRight (proj L t)
  edge := Equiv.prodCongr (Equiv.addRight (proj L t)) (Equiv.refl (Fin d))
  src _ := rfl
  dst e := by
    change (Fin d → ZMod L) × Fin d at e
    exact add_right_comm e.1 (proj L t) (proj L (unit e.2))
  proj x := map_add (proj L) x t
  adj x y := by
    change (∃ i, y + t = x + t + unit i ∨ x + t = y + t + unit i) ↔
      ∃ i, y = x + unit i ∨ x = y + unit i
    simp only [add_right_comm _ t (unit _), add_left_inj]

/-- Translation invariance passes from each periodic sample to any weak
subsequential limit. No growth condition on the periods is needed here. -/
theorem stationary_of_tendsto {β : ℝ} {hβ : 0 ≤ β}
    {μ : ProbabilityMeasure (Canonical.Config (Fin d → ℤ))} (N : ℕ → ℕ)
    (h : Tendsto (fun n => Canonical.law (volume d (N n + 1)) (grid d) β hβ) atTop (nhds μ))
    (t : Fin d → ℤ) :
    MeasurePreserving (Canonical.shift t) (μ : Measure _) (μ : Measure _) :=
  Canonical.stationary_limit h t fun n => (translation (N n + 1) t).map_law β hβ

end Torus

end StatMech.CMR
