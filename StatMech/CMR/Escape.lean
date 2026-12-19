module

public import StatMech.CMR.LocalLimit
public import StatMech.CMR.Coalescence
public import StatMech.Percolation.Oriented
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity

/-! Passing finite-volume cluster estimates to infinite locally finite graphs.
A cluster larger than a fixed test set must lift out of the set. The first
exit is witnessed on the set together with its external vertex boundary. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical
namespace StatMech.CMR

variable {V : Type*}

/-- The component of `o` reaches outside the finite test set. -/
def Escapes (o : V) (K : Finset V) (b : SimpleGraph V) : Prop :=
  ∃ y, y ∉ K ∧ b.Reachable o y

theorem infiniteAt_iff_escapes (o : V) (b : SimpleGraph V) :
    BK.InfiniteAt b o ↔ ∀ K, Escapes o K b := by
  constructor
  · intro h K
    obtain ⟨y, hr, hy⟩ := Set.Infinite.exists_notMem_finset h K
    exact ⟨y, hy, hr⟩
  · intro h hf
    obtain ⟨y, hy, hr⟩ := h hf.toFinset
    exact hy (hf.mem_toFinset.mpr hr)

/-- A projected cluster trapped in `K` projects onto the whole finite component.
Only lifting of incident edges is used, so additional identifications outside
`K` are harmless. -/
theorem LocalVolume.Faithful.escapes {F : LocalVolume V} {H : SimpleGraph V} {K : Finset V}
    (hF : F.Faithful H K) (o : V) (A : Finset F.E)
    (h : K.card < F.G.clusterSize A (F.π o)) : Escapes o K (F.graph H A) := by
  by_contra htrap
  let R (t : F.T) := ∃ x, (F.graph H A).Reachable o x ∧ F.π x = t
  have hK : ∀ x, (F.graph H A).Reachable o x → x ∈ K :=
    fun x hr ↦ by_contra fun hx ↦ htrap ⟨x, hx, hr⟩
  have hx {x : V} (hr : (F.graph H A).Reachable o x) {e} (he : e ∈ A)
      (hh : F.G.src e = F.π x ∨ F.G.dst e = F.π x) : R (F.G.src e) ∧ R (F.G.dst e) := by
    obtain ⟨y, hy, hxy⟩ := hF.lift x (hK x hr) e hh
    have ha : (F.graph H A).Adj x y := ⟨hy, e, he, hxy⟩
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨x, hr, h1.symm⟩, y, hr.trans ha.reachable, h2.symm⟩
    · exact ⟨⟨y, hr.trans ha.reachable, h2.symm⟩, x, hr, h1.symm⟩
  have hc : F.G.Compatible A R := by
    intro e he
    apply propext
    constructor
    · rintro ⟨x, hr, hπ⟩
      exact (hx hr he (.inl hπ.symm)).2
    · rintro ⟨x, hr, hπ⟩
      exact (hx hr he (.inr hπ.symm)).1
  apply h.not_ge
  refine le_trans (card_le_card ?_) (card_image_le (s := K) (f := F.π))
  intro t ht
  have hR : R (F.π o) := ⟨o, .rfl, rfl⟩
  have hr : R t := (F.G.eq_of_compatible A hc (mem_filter.mp ht).2) ▸ hR
  obtain ⟨x, hr, hπ⟩ := hr
  exact mem_image.mpr ⟨x, hK x hr, hπ⟩

/-- For a first exit we only need edges whose starting point lies in `K`. -/
theorem Escapes.of_edges {o : V} {K : Finset V} {b b' : SimpleGraph V}
    (h : Escapes o K b) (hedge : ∀ x ∈ K, ∀ y, b.Adj x y → b'.Adj x y) :
    Escapes o K b' := by
  by_contra htrap
  have hK : ∀ x, b'.Reachable o x → x ∈ K :=
    fun x hr ↦ by_contra fun hx ↦ htrap ⟨x, hx, hr⟩
  obtain ⟨y, hy, hr⟩ := h
  apply hy
  clear hy
  apply hK
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact .rfl
  | @tail u v _ huv ih => exact ih.trans (hedge u (hK u ih) v huv).reachable

variable {H : SimpleGraph V} [H.LocallyFinite]

def escapeWindow (H : SimpleGraph V) [H.LocallyFinite] (K : Finset V) : Finset V :=
  K ∪ (BK.boundary_finite H K).toFinset

theorem escapes_localOn (H : SimpleGraph V) [H.LocallyFinite] (o : V) (K : Finset V) :
    LocalOn (escapeWindow H K) (fun _ b ↦ Escapes o K (b ⊓ H)) := by
  intro q b q' b' _ hedges
  have hK {x : V} (hx : x ∈ K) : x ∈ escapeWindow H K := mem_union_left _ hx
  have he (x : V) (hx : x ∈ K) (y : V) (ha : H.Adj x y) : b.Adj x y ↔ b'.Adj x y := by
    apply hedges x (hK hx) y
    by_cases hy : y ∈ K
    · exact hK hy
    · exact mem_union_right _ ((BK.boundary_finite H K).mem_toFinset.mpr ⟨hy, x, hx, ha⟩)
  constructor
  · exact fun h ↦ h.of_edges fun x hx y ha ↦ ⟨(he x hx y ha.2).mp ha.1, ha.2⟩
  · exact fun h ↦ h.of_edges fun x hx y ha ↦ ⟨(he x hx y ha.2).mpr ha.1, ha.2⟩

private theorem localOn_inter_escape {S : Finset V}
    {P : (V → Bool) → SimpleGraph V → Prop} (hP : LocalOn S P)
    (H : SimpleGraph V) [H.LocallyFinite] (o : V) (s : Bool) (K : Finset V) :
    LocalOn (insert o (S ∪ escapeWindow H K))
      (fun r g ↦ P r g ∧ r o = s ∧ Escapes o K (g ⊓ H)) := by
  intro q b q' b' hq he
  have hS {x : V} (hx : x ∈ S) : x ∈ insert o (S ∪ escapeWindow H K) :=
    mem_insert_of_mem (mem_union_left _ hx)
  have hK {x : V} (hx : x ∈ escapeWindow H K) : x ∈ insert o (S ∪ escapeWindow H K) :=
    mem_insert_of_mem (mem_union_right _ hx)
  refine and_congr (hP q b q' b' (fun x hx ↦ hq x (hS hx))
    fun x hx y hy ↦ he x (hS hx) y (hS hy)) ?_
  rw [hq o (mem_insert_self ..)]
  exact and_congr_right fun _ ↦ escapes_localOn H o K q b q' b'
    (fun x hx ↦ hq x (hK hx)) fun x hx y hy ↦ he x (hK hx) y (hK hy)

private theorem LocalVolume.prob_clip (F : LocalVolume V) (H : SimpleGraph V) (β : ℝ)
    (P : (V → Bool) → SimpleGraph V → Prop) (o : V) (s : Bool) (K : Finset V) :
    F.prob H β (fun r g ↦ P r g ∧ r o = s ∧ Escapes o K (g ⊓ H)) =
      F.prob H β (fun r g ↦ P r g ∧ r o = s ∧ Escapes o K g) := by
  have h (A : Finset F.E) : F.graph H A ⊓ H = F.graph H A :=
    inf_eq_left.mpr fun _ _ ha ↦ ha.1
  simp only [LocalVolume.prob, h]
  congr 1
  iterate 4 refine sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {β : ℝ} {D : ℕ}
  {q : Ω → V → Bool} {b : Ω → SimpleGraph V}

/-- A uniform lower bound on joint finite-volume exit probabilities passes
first to each local observation and then to their decreasing intersection.
The ambient graph bound need only hold almost surely. -/
theorem LocalLimit.infinite_lower [Countable V] [IsFiniteMeasure μ]
    (L : LocalLimit H β D μ q b) (hb : ∀ᵐ ω ∂μ, b ω ≤ H)
    (hlocal : ∀ K R, LocalOn K R → MeasurableSet {ω | R (q ω) (b ω)})
    {S : Finset V} {P : (V → Bool) → SimpleGraph V → Prop} (hP : LocalOn S P)
    (o : V) (s : Bool) (a : ℝ)
    (hfin : ∀ K : Finset V, ∀ᶠ n in atTop, a * (L.vol n).prob H β P ≤
      (L.vol n).prob H β (fun r g ↦ P r g ∧ r o = s ∧ Escapes o K g)) :
    a * μ.real {ω | P (q ω) (b ω)} ≤
      μ.real {ω | P (q ω) (b ω) ∧ q ω o = s ∧ BK.InfiniteAt (b ω) o} := by
  let U (K : Finset V) := {ω | P (q ω) (b ω) ∧ q ω o = s ∧ Escapes o K (b ω ⊓ H)}
  have hU (K : Finset V) : MeasurableSet (U K) :=
    hlocal _ _ (localOn_inter_escape hP H o s K)
  have hanti : Antitone U := by
    rintro K T hKT ω ⟨hω, hs, y, hy, hr⟩
    exact ⟨hω, hs, y, fun h ↦ hy (hKT h), hr⟩
  have hbound (K : Finset V) : a * μ.real {ω | P (q ω) (b ω)} ≤ μ.real (U K) := by
    refine le_of_tendsto_of_tendsto ((L.conv S P hP).const_mul a)
      (L.conv _ _ (localOn_inter_escape hP H o s K)) ?_
    filter_upwards [hfin K] with n hn
    rwa [LocalVolume.prob_clip]
  have heq : μ.real (⋂ K, U K) =
      μ.real {ω | P (q ω) (b ω) ∧ q ω o = s ∧ BK.InfiniteAt (b ω) o} := by
    apply measureReal_congr
    filter_upwards [hb] with ω hω
    simp only [Set.mem_iInter, U, Set.mem_ofPred_eq, inf_eq_left.mpr hω, infiniteAt_iff_escapes]
    constructor
    · intro h
      exact ⟨(h ∅).1, (h ∅).2.1, fun K ↦ (h K).2.2⟩
    · rintro ⟨h, hs, he⟩ K
      exact ⟨h, hs, he K⟩
  rw [← heq]
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp
  rw [hanti.measure_iInter (fun K ↦ (hU K).nullMeasurableSet) ⟨∅, measure_ne_top μ _⟩]
  exact le_iInf fun K ↦ (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr (hbound K)

end StatMech.CMR
