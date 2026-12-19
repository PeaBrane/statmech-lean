module

public import StatMech.CMR.Coalescence.Measurable
public import Mathlib.MeasureTheory.Measure.Basic

/-! Label-class Burton–Keane uniqueness. The count of infinite components
need not be constant. It suffices that the event of at most one component
has an exterior version modulo a null set, for each box. -/
@[expose] public section
noncomputable section
open MeasureTheory SimpleGraph
namespace StatMech.CMR.BK

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A positive conditional chance of filling, stated using exterior events. -/
def PositiveOn (μ : Measure Ω) (m : MeasurableSpace Ω) (F : Ω → Prop) : Prop :=
  ∀ S : Set Ω, MeasurableSet[m] S → 0 < μ S → 0 < μ (S ∩ {ω | F ω})

/-- An exterior event almost sure on successful fillings is almost sure. -/
theorem PositiveOn.transfer {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} {F P : Ω → Prop}
    (hf : PositiveOn μ m F) (hm : MeasurableSet[m] {ω | P ω})
    (h : ∀ᵐ ω ∂μ, F ω → P ω) : ∀ᵐ ω ∂μ, P ω := by
  rw [ae_iff]
  by_contra hn
  have hpos := hf {ω | P ω}ᶜ hm.compl (pos_iff_ne_zero.mpr hn)
  rw [ae_iff] at h
  apply hpos.ne'
  refine measure_mono_null ?_ h
  exact fun _ ha himp => ha.1 (himp ha.2)

variable [Countable V] {H : SimpleGraph V} [H.LocallyFinite] {G : Ω → SimpleGraph V}

/-- For the first exterior event, filling would create three infinite
branches, contradicting the two-ends bound on the filled event. For the
second, filling would leave a unique infinite component whenever all the
exterior pieces touch the box. -/
theorem ae_atMostOne (boxes : ℕ → Finset V)
    (hbox : ∀ x y z, ∃ n, x ∈ boxes n ∧ y ∈ boxes n ∧ z ∈ boxes n)
    (hG : ∀ᵐ ω ∂μ, G ω ≤ H)
    (m : ℕ → MeasurableSpace Ω)
    (hadj : ∀ n x y, x ∉ boxes n → y ∉ boxes n →
      MeasurableSet[m n] {ω | (G ω).Adj x y})
    (htail : ∀ n, ∃ U : Set Ω, MeasurableSet[m n] U ∧
      ∀ᵐ ω ∂μ, ω ∈ U ↔ AtMostOne (G ω))
    (F : ℕ → Ω → Prop)
    (hfill : ∀ n, PositiveOn μ (m n) (F n))
    (hcoal : ∀ n, ∀ᵐ ω ∂μ, F n ω → Coalesces H (G ω) (boxes n))
    (hends : ∀ n, ∀ᵐ ω ∂μ, F n ω → TwoEnds (G ω) (boxes n)) :
    ∀ᵐ ω ∂μ, AtMostOne (G ω) := by
  have hthree (n : ℕ) : ∀ᵐ ω ∂μ, NoThree H (G ω) (boxes n) := by
    apply (hfill n).transfer
    · let : MeasurableSpace Ω := m n
      exact (measurable_noThree H (hadj n)).setOf
    filter_upwards [hcoal n, hends n] with ω hc he using fun hf => (hc hf).noThree (he hf)
  have hall (n : ℕ) : ∀ᵐ ω ∂μ, AllTouch H (G ω) (boxes n) → AtMostOne (G ω) := by
    obtain ⟨U, hm, hu⟩ := htail n
    have h : ∀ᵐ ω ∂μ, AllTouch H (G ω) (boxes n) → ω ∈ U := by
      apply (hfill n).transfer
      · let : MeasurableSpace Ω := m n
        exact ((measurable_allTouch H (hadj n)).imp hm.mem).setOf
      filter_upwards [hcoal n, hu, hG] with ω hc hU hg using
        fun hf ht => hU.mpr ((hc hf).atMostOne hg ht)
    filter_upwards [h, hu] with ω ha hU using fun ht => hU.mp (ha ht)
  filter_upwards [hG, ae_all_iff.mpr hthree, ae_all_iff.mpr hall] with ω hg h3 ha using
    atMostOne_of_boxes hg boxes hbox h3 ha

end StatMech.CMR.BK
