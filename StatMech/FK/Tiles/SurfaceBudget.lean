module

public import StatMech.FK.Tiles.LeafData
public import StatMech.FK.Tiles.PointTags

/-!
# Original prices at a leaf

An occurrence records its original feature, its present location and its actual tag.
Matching the point occurrences to the charged sites cancels their original prices in the
leaf comparison. The remaining products count every tip and fragment occurrence, including
those with coincident tags. Bounds on the two products are separate FK inputs.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles.Diagram
open FeatureLog

variable {M : ℕ} [NeZero M] {E D : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ}
  {xs : List (FeatureLog M)}

/-- One occurrence of a point (indexed by a corner) or a wall cost (indexed by an end). -/
structure FeatureCopy (M : ℕ) (ι : Type) where
  origin : ι
  here : ι
  tag : FeatureLog M

/-- Match a tag on either bank of the incident edge to either orientation of the charge. -/
def FeatureCopy.Matches (x : FeatureCopy M (Tile M)) (E D : Diagram M) (G : ℝ → ℝ) : Prop :=
  E.Point x.origin ∧ x.tag.cost = G |E.charge x.origin| ∧
    (D.PointWitness x.here x.tag (E.charge x.origin) ∨
      D.PointWitness x.here x.tag (-E.charge x.origin))

omit [NeZero M] in
/-- A transported point tag gives this match in every summand, also on the reflected side. -/
theorem PointTag.matches {N : Comb M} {v w : Tile M} {x : FeatureLog M} {q : ℝ}
    (h : PointTag G N xs w x q) (hv : E.Point v)
    (hs : q = E.charge v ∨ q = -E.charge v) {p : ℂ × Diagram M} (hp : p ∈ N) :
    (FeatureCopy.mk v w x).Matches E p.2 G := by
  have hw := h.witness p hp
  rcases hs with rfl | rfl
  · exact ⟨hv, h.cost, .inl hw⟩
  · exact ⟨hv, h.cost.trans (by rw [abs_neg]), .inr hw⟩

omit [NeZero M] in
/-- Both signs give the original price, even when the signed cost function is not even. -/
theorem FeatureCopy.Matches.price {x : FeatureCopy M (Tile M)} (h : x.Matches E D G) :
    G |D.charge x.here| = x.tag.cost := by
  rw [h.2.1]
  rcases h.2.2 with hw | hw
  · rw [hw.charge]
  · rw [hw.charge, abs_neg]

/-- The complete inherited list, partitioned into occurrences. Only the current points
are indexed bijectively. Original indices may repeat. A fragment may now be marked at
either end of its run, regardless of which bank indexed it in the original diagram. -/
structure CopyRecord (E D : Diagram M) (G : ℝ → ℝ) (T F : Flag M → ℝ)
    (xs : List (FeatureLog M)) where
  points : List (FeatureCopy M (Tile M))
  tips : List (FeatureCopy M (Flag M))
  fragments : List (FeatureCopy M (Flag M))
  carries : D.Carries xs
  labels : xs.Perm (points.map FeatureCopy.tag ++ tips.map FeatureCopy.tag ++
    fragments.map FeatureCopy.tag)
  sites : (points.map FeatureCopy.here).Perm (univ.filter D.Point).toList
  point : ∀ x ∈ points, x.Matches E D G
  tip : ∀ x ∈ tips, x.origin ∈ E.tipEnds ∧ D.TipWitness x.here x.tag ∧ x.tag.cost = T x.origin
  fragment : ∀ x ∈ fragments, x.origin ∈ E.fragmentEnds ∧ D.TipWitness x.here x.tag ∧
    x.tag.cost = F x.origin

namespace CopyRecord

/-- The canonical lists before any reflections. Marking may change the strings away
from the points, but must preserve the walls and the charged sites with their charges. -/
def initial (h : D.Carries (E.featureLogs G T F)) (hw : D.wall = E.wall)
    (hp : ∀ v, (D.Point v ↔ E.Point v) ∧ (E.Point v → D.charge v = E.charge v)) :
    CopyRecord E D G T F (E.featureLogs G T F) where
  points := (univ.filter E.Point).toList.map fun v ↦ ⟨v, v, sideAt v 0, G |E.charge v|⟩
  tips := E.tipEnds.toList.map fun f ↦ ⟨f, f, along f 1, T f⟩
  fragments := E.fragmentEnds.toList.map fun f ↦ ⟨f, f, along f 1, F f⟩
  carries := h
  labels := by simp [featureLogs, Function.comp_def]
  sites := by
    have he : univ.filter D.Point = univ.filter E.Point := filter_congr fun v _ ↦ (hp v).1
    simp [he, Function.comp_def]
  point := by
    simp only [List.mem_map, mem_toList, mem_filter, mem_univ, true_and]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hv, rfl, .inl ⟨(hp v).1.mpr hv, (hp v).2 hv, 0, .inl rfl⟩⟩
  tip := by
    simp only [List.mem_map, mem_toList]
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨hf, ⟨by simpa [tipEnds, hw] using hf, .inl rfl⟩, rfl⟩
  fragment := by
    simp only [List.mem_map, mem_toList]
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨hf, ⟨by simpa [tipEnds, hw] using (mem_filter.mp hf).1, .inl rfl⟩, rfl⟩

/-- Every summand of the retagged stencil starts with a complete record. -/
theorem stencil {lam : ℝ} {J r : ℕ} {u : Tile M} {l m : List ℤ} {a : Fin 2 → ℤ} {b : ℤ}
    {f g : Flag M} (hg : Geometry lam J r E u l m a b f g)
    (G : ℝ → ℝ) (T F : Flag M → ℝ) (p : ℂ × Diagram M)
    (hp : p ∈ (E.retag (tags (E.featureLogs G T F))).stencilTerms lam u l m a b) :
    Nonempty (CopyRecord E p.2 G T F (E.featureLogs G T F)) := by
  refine ⟨initial ((E.carries_featureLogs G T F).stencil p hp) ?_ ?_⟩
  all_goals
    simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
  · rfl
  · have hr := hg.retag (tags (E.featureLogs G T F))
    exact (hr.left e i).term_point (lam := lam) hr.regular hr.source (hr.right j)

variable (z : CopyRecord E D G T F xs)

include z in
/-- Every charged site has the original charge up to sign, as needed by `LeafData.inputs`. -/
theorem signedCopies (w : Tile M) (hw : D.Point w) :
    ∃ v, E.Point v ∧ (D.charge w = E.charge v ∨ D.charge w = -E.charge v) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp
    (z.sites.mem_iff.mpr (mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, hw⟩)))
  have h := z.point x hx
  exact ⟨x.origin, h.1, h.2.2.imp (·.charge) (·.charge)⟩

/-- Reindex by the actual point bijection, counting even zero-priced occurrences. -/
theorem pointSum :
    (z.points.map fun x ↦ x.tag.cost).sum = ∑ v with D.Point v, G |D.charge v| := by
  have h := (z.sites.map fun v ↦ G |D.charge v|).sum_eq
  rw [List.map_map, sum_map_toList] at h
  exact (congrArg List.sum (List.map_congr_left fun x hx ↦ (z.point x hx).price.symm)).trans h

/-- Logarithmic contribution of the two lists of wall costs. -/
def surface : ℝ :=
  (z.tips.map fun x ↦ x.tag.cost).sum + (z.fragments.map fun x ↦ x.tag.cost).sum

/-- The `features` identity of `LeafData`, with no assumed equality of aggregate costs. -/
theorem features (lam : ℝ) :
    budget lam D = vacuumLog lam M + (z.surface + ∑ v with D.Point v, G |D.charge v|) := by
  rw [budget, z.carries.tagCost_eq, (z.labels.map cost).sum_eq, ← z.pointSum, surface]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  ac_rfl

/-- Product of the original prices with one factor per occurrence. -/
def prices (L : List (FeatureCopy M (Flag M))) (C : Flag M → ℝ) : ℝ :=
  (L.map fun x ↦ exp (C x.origin)).prod

omit [NeZero M] in
private theorem prices_eq (L : List (FeatureCopy M (Flag M))) (C : Flag M → ℝ)
    (h : ∀ x ∈ L, x.tag.cost = C x.origin) :
    prices L C = exp (L.map fun x ↦ x.tag.cost).sum := by
  rw [prices, exp_list_sum, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x hx ↦ congrArg exp (h x hx).symm)

theorem exp_surface : exp z.surface = prices z.tips T * prices z.fragments F := by
  rw [surface, exp_add, prices_eq z.tips T (fun x hx ↦ (z.tip x hx).2.2),
    prices_eq z.fragments F (fun x hx ↦ (z.fragment x hx).2.2)]

variable {lam K : ℝ} {r : ℕ} {cap : Flag M → Flag M}

/-- The exact multiplicative form of the `ratio` field of `LeafData`. -/
theorem ratio_iff :
    D.loopRatio lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤ exp (z.surface + K) ↔
      D.loopRatio lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤
        prices z.tips T * prices z.fragments F * exp K := by
  rw [exp_add, z.exp_surface]

/-- Separate bounds on the tipped mean and the unweighted slit partition suffice.
Their logarithmic losses are added only once. -/
theorem ratio_of_comparisons (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) {kT kF : ℝ}
    (ht : D.capMean lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤
      prices z.tips T * exp kT)
    (hf : D.loopRatio lam cap 1 ≤ prices z.fragments F * exp kF) (hk : kT + kF ≤ K) :
    D.loopRatio lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤
      exp (z.surface + K) := by
  refine le_trans ?_ (exp_le_exp.mpr (add_le_add_right hk z.surface))
  rw [z.ratio_iff, loopRatio_eq_mul_capMean D cap h₀ h₁, exp_add]
  have hp : 0 ≤ D.loopRatio lam cap 1 :=
    (div_pos (D.loopMass_one_pos cap h₀ h₁) ((empty M).loopMass_one_pos id h₀ h₁)).le
  have hpos : 0 ≤ prices z.tips T * exp kT := by
    rw [prices_eq z.tips T (fun x hx ↦ (z.tip x hx).2.2)]
    positivity
  rw [mul_comm (D.loopRatio lam cap 1)]
  exact (mul_le_mul ht hf hp hpos).trans_eq (by ac_rfl)

/-- In the full (I4) comparison, the point prices and empty vacuum cancel exactly. -/
theorem baseline_iff (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    (∑ σ, D.capWeight lam cap σ) *
        D.capMean lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) *
        exp (∑ v with D.Point v, G |D.charge v|) ≤ exp (budget lam D + K) ↔
      D.loopRatio lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤
        prices z.tips T * prices z.fragments F * exp K := by
  rw [z.features, leafBaseline_iff D cap h₀ h₁, add_right_comm z.surface,
    exp_add (z.surface + K), mul_le_mul_iff_left₀ (exp_pos _), z.ratio_iff]

end CopyRecord
end StatMech.Tiles.Diagram
