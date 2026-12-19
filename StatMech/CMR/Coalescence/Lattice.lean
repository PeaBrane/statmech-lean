module

public import StatMech.CMR.BoxFilling.Exterior
public import StatMech.CMR.Coalescence.Boxes
public import StatMech.CMR.Coalescence.Count
public import StatMech.CMR.Coalescence.Shift
public import StatMech.CMR.LocalSupport
public import StatMech.CMR.Torus
public import StatMech.Percolation.EncounterDensity
public import StatMech.Percolation.InvariantTail.Uniqueness

/-! Uniqueness of each infinite blue overlap class in a stationary
local limit of the fair ±1 model. The finite-volume filling bound passes
to the full exterior σ-field. Shift invariance replaces ergodicity. -/
@[expose] public section
noncomputable section
open MeasureTheory SimpleGraph
namespace StatMech.CMR.LocalLimit
open BK InvariantTail

variable {d D : ℕ} {β : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {q : Ω → (Fin d → ℤ) → Bool} {b : Ω → SimpleGraph (Fin d → ℤ)}
  {τ : (Fin d → ℤ) → Ω → Ω}
  (L : LocalLimit (Torus.grid d) β D μ q b) (hβ : 0 < β)
  (hq : ∀ x, Measurable fun ω => q ω x)
  (hb : ∀ x y, MeasurableSet {ω | (b ω).Adj x y})
  (hμ : ∀ t, MeasurePreserving (τ t) μ μ)
  (htq : ∀ t ω x, q (τ t ω) x = q ω (x + t))
  (htb : ∀ t ω x y, (b (τ t ω)).Adj x y ↔ (b ω).Adj (x + t) (y + t))

include L hβ hq hb hμ htq htb

/-- At most one infinite blue cluster per overlap sign, in every dimension
and at every positive inverse temperature. -/
theorem ae_unique_blue :
    ∀ᵐ ω ∂μ, ∀ s, AtMostOne (colourGraph (b ω) (q ω) s) := by
  classical
  rcases finite_or_infinite (Fin d → ℤ) with h | h
  · exact Filter.Eventually.of_forall fun ω s x y hx _ => False.elim (hx (Set.toFinite _))
  obtain ⟨boxes, hc, hbox⟩ := exists_connected_boxes (Torus.preconnected d)
  obtain ⟨K, hK, hcover⟩ := exists_windows (Fin d → ℤ)
  let m := fun n => ⨆ i, window q b (K i \ boxes n)
  apply ae_all_iff.mpr
  intro s
  let G := fun ω => colourGraph (b ω) (q ω) s
  have hle : ∀ᵐ ω ∂μ, G ω ≤ Torus.grid d :=
    L.ae_le.mono fun _ hg => le_trans (colourGraph_le _ _ _) hg
  have hm (x y) : MeasurableSet {ω | (G ω).Adj x y} :=
    measurableSet_colourGraph_adj hb (fun x => ((hq x).eq_const s).setOf) x y
  refine ae_atMostOne (G := G) boxes hbox hle m
    (fun _ => colour_exterior q b hcover s) ?_
    (fun n ω => FilledAt (Torus.grid d) (boxes n) s (q ω) (b ω)) ?_ ?_ ?_
  · intro n
    exact exists_measurableSet_atMostOne_ae (G := G) (fun i => window q b (K i))
      ((window_mono q b).comp hK) (fun i => window_le hq hb (K i)) (colour_local q b hcover s)
      (m n) τ hμ (colour_shift htq htb s)
      (fun i => shift_outside htq htb hcover (boxes n) (K i))
  · intro n
    refine L.positiveOn hβ hq hb (boxes n) s (fun i => K i \ boxes n) ?_ ?_
    · exact fun _ _ hij => Finset.sdiff_subset_sdiff (hK hij) (Finset.Subset.refl _)
    · exact fun _ => Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  · exact fun n => Filter.Eventually.of_forall fun _ hf => hf.coalesces (hc n)
  · intro n
    have ht := ae_twoEnds_of_connectedInside (fun _ _ h => Torus.adj_bound h) hle hm
      hμ (colour_shift htq htb s) (boxes n)
    exact ht.mono fun _ he hf => he (hf.connectedInside (hc n))

/-- The two-colour upper bound is an injection of the actual infinite
components into the overlap signs, even before proving existence. -/
theorem ae_atMostTwo_blue :
    ∀ᵐ ω ∂μ, Nonempty (InfiniteComponents (b ω) ↪ Bool) := by
  filter_upwards [L.ae_compatible, L.ae_unique_blue hβ hq hb hμ htq htb] with ω hc hu
  have h : Compatible (b ω) (q ω) := fun x y => hc x y
  exact ⟨h.embedding hu⟩

/-- Once each sign percolates almost surely, the sign is a complete
identifier of the two infinite blue components. -/
theorem ae_exactly_two_blue
    (he : ∀ᵐ ω ∂μ, ∀ s, ∃ x, q ω x = s ∧ InfiniteAt (b ω) x) :
    ∀ᵐ ω ∂μ, ExactlyOneEach (b ω) (q ω) ∧ Nat.card (InfiniteComponents (b ω)) = 2 := by
  filter_upwards [L.ae_compatible, L.ae_unique_blue hβ hq hb hμ htq htb, he] with ω hc hu hex
  have h : Compatible (b ω) (q ω) := fun x y => hc x y
  exact ⟨h.exactlyOneEach hu hex, by simpa using h.card_eq hu hex⟩

end StatMech.CMR.LocalLimit
