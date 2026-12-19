module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-!
# Compactness for discretizations with moving jumps

Only the limiting oscillation near a point is controlled. The cutoff in the sequence
may depend on both points, so no member of the family has to be continuous.
-/
@[expose] public section
open Filter Topology TopologicalSpace

namespace StatMech

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {f : ℕ → X → Y}

/-- Every nearby *fixed* pair eventually has small oscillation. -/
def SmallOscillation (f : ℕ → X → Y) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ᶠ k in atTop, dist (f k y) (f k x) < ε

theorem SmallOscillation.comp {φ : ℕ → ℕ} (h : SmallOscillation f)
    (hφ : Tendsto φ atTop atTop) : SmallOscillation (f ∘ φ) :=
  fun x ε he ↦ (h x ε he).mono fun _ hy ↦ hφ.eventually hy

theorem SmallOscillation.continuous (h : SmallOscillation f) {g : X → Y}
    (hg : ∀ x, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  filter_upwards [h x (ε / 2) (half_pos he)] with y hy
  exact lt_of_le_of_lt (le_of_tendsto ((hg y).dist (hg x)) (hy.mono fun _ a ↦ a.le))
    (half_lt_self he)

theorem SmallOscillation.cauchy {S : Set X} (h : SmallOscillation f) (hd : Dense S)
    (hc : ∀ y ∈ S, CauchySeq (fun k ↦ f k y)) (x : X) :
    CauchySeq (fun k ↦ f k x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have he' : 0 < ε / 3 := by linarith
  obtain ⟨y, hy, hys⟩ := mem_closure_iff_nhds.mp (hd x) _ (h x _ he')
  obtain ⟨m, hm⟩ := eventually_atTop.mp hy
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp (hc y hys) _ he'
  refine ⟨max m n, fun i hi j hj ↦ ?_⟩
  have a := hm i (le_trans (le_max_left _ _) hi)
  have b := hm j (le_trans (le_max_left _ _) hj)
  have c := hn i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj)
  rw [dist_comm] at a
  exact lt_of_le_of_lt (dist_triangle4 (f i x) (f i y) (f j y) (f j x)) (by linarith)

/-- A single subsequence works on the whole space, even when it is uncountable. -/
theorem SmallOscillation.extract [SeparableSpace X] [CompleteSpace Y] (h : SmallOscillation f)
    (hb : ∀ x, ∃ K : Set Y, IsCompact K ∧ ∀ k, f k x ∈ K) :
    ∃ (φ : ℕ → ℕ) (g : X → Y), StrictMono φ ∧ Continuous g ∧
      ∀ x, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨S, hs, hd⟩ := exists_countable_dense X
  let := hs.to_subtype
  choose K hK hmem using hb
  let u : ℕ → S → Y := fun k y ↦ f k y
  have hu : ∀ k, u k ∈ Set.univ.pi (fun y : S ↦ K y) := fun k y _ ↦ hmem y k
  obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_univ_pi fun y : S ↦ hK y).tendsto_subseq hu
  have h' := h.comp hφ.tendsto_atTop
  have hy (y : X) (hys : y ∈ S) : CauchySeq (fun k ↦ (f ∘ φ) k y) :=
    (tendsto_pi_nhds.mp hv ⟨y, hys⟩).cauchySeq
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (h'.cauchy hd hy x)
  exact ⟨φ, g, hφ, h'.continuous hg, hg⟩

end StatMech
