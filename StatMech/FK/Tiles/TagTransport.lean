module

public import StatMech.FK.Tiles.MixedDifference
public import StatMech.FK.Tiles.TagBaseline

/-!
# Transport of feature costs in a mixed difference

A list records a flag and the original logarithmic cost of each feature. Tags add the costs
at a flag, even when several features use it. Axis cuts transport these tags by reflection.
For a band extraction the two retained lists must partition the features, and each child must
carry its list and a reflected copy. No estimate of a partition function is used here.
-/
@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ}

/-- A feature's original logarithmic cost and the flag carrying it in the present diagram. -/
structure FeatureLog (M : ℕ) where
  site : Flag M
  cost : ℝ

namespace FeatureLog

/-- The sum of all costs at the given flag, with multiplicity. -/
def tags (xs : List (FeatureLog M)) (f : Flag M) : ℝ :=
  (xs.map fun x ↦ if x.site = f then x.cost else 0).sum

/-- Keep each feature and place a second copy at its image under the given map. -/
def copies (m : Flag M → Flag M) (xs : List (FeatureLog M)) : List (FeatureLog M) :=
  xs ++ xs.map fun x ↦ { x with site := m x.site }

private theorem tags_cons (x : FeatureLog M) (xs : List (FeatureLog M)) (f : Flag M) :
    tags (x :: xs) f = (if x.site = f then x.cost else 0) + tags xs f := by
  simp [tags]

private theorem tags_zero {xs : List (FeatureLog M)} {f : Flag M}
    (h : ∀ x ∈ xs, x.site ≠ f) : tags xs f = 0 := by
  induction xs with
  | nil => simp [tags]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [tags_cons, ite_eq_right h.1, ih h.2, add_zero]

theorem sum_tags [NeZero M] (xs : List (FeatureLog M)) :
    ∑ f, tags xs f = (xs.map cost).sum := by
  induction xs with
  | nil => simp [tags]
  | cons x xs ih => simp [tags_cons, sum_add_distrib, ih]

theorem cost_copies (m : Flag M → Flag M) (xs : List (FeatureLog M)) :
    ((copies m xs).map cost).sum = 2 * (xs.map cost).sum := by
  simp [copies, Function.comp_def, two_mul]

/-- The total in both children is twice the original total. The two mirrors may differ. -/
theorem cost_split {xs ys zs : List (FeatureLog M)} (h : xs.Perm (ys ++ zs))
    (m₁ m₂ : Flag M → Flag M) :
    ((copies m₁ ys).map cost).sum + ((copies m₂ zs).map cost).sum = 2 * (xs.map cost).sum := by
  rw [cost_copies, cost_copies, (h.map cost).sum_eq, List.map_append, List.sum_append, mul_add]

end FeatureLog

open FeatureLog

variable {xs ys zs : List (FeatureLog M)} {D E : Diagram M}

/-- The listed features are off the walls and account for all the tags. -/
structure Carries (D : Diagram M) (xs : List (FeatureLog M)) : Prop where
  offWall : ∀ x ∈ xs, D.wall x.site = false
  base : ∀ f, D.wall f = false → D.base f = tags xs f

theorem carries_retag (h : ∀ x ∈ xs, D.wall x.site = false) : (D.retag (tags xs)).Carries xs :=
  ⟨h, fun f hf ↦ by simp [retag, show D.wall f = false from hf]⟩

variable [NeZero M]

/-- The baseline counts each listed cost once. No injectivity of the support is required. -/
theorem Carries.tagCost_eq (h : D.Carries xs) (b : ℝ) :
    tagCost b D = b + (xs.map cost).sum := by
  rw [tagCost, ← sum_tags]
  refine congrArg (b + ·) (sum_congr rfl fun f _ ↦ ?_)
  cases hf : D.wall f
  · exact h.base f hf
  · refine (tags_zero fun x hx he ↦ ?_).symm
    rw [← he, h.offWall x hx] at hf
    contradiction

theorem Carries.tagCost_split {D₁ D₂ : Diagram M} {m₁ m₂ : Flag M → Flag M}
    (hn : D.Carries xs) (h : xs.Perm (ys ++ zs))
    (h₁ : D₁.Carries (copies m₁ ys)) (h₂ : D₂.Carries (copies m₂ zs)) (b : ℝ) :
    tagCost b D₁ + tagCost b D₂ = 2 * tagCost b D := by
  rw [h₁.tagCost_eq, h₂.tagCost_eq, hn.tagCost_eq, add_add_add_comm, cost_split h, mul_add,
    two_mul b]

/-- The baseline part of the extraction copy law for every choice of terms. -/
theorem tagCost_extract_copies {N N₁ N₂ : Comb M} {m₁ m₂ : Flag M → Flag M} (b : ℝ)
    (h : xs.Perm (ys ++ zs)) (hn : ∀ p ∈ N, p.2.Carries xs)
    (h₁ : ∀ p ∈ N₁, p.2.Carries (copies m₁ ys)) (h₂ : ∀ p ∈ N₂, p.2.Carries (copies m₂ zs)) :
    ∀ p ∈ N, ∀ p₁ ∈ N₁, ∀ p₂ ∈ N₂, tagCost b p₁.2 + tagCost b p₂.2 = 2 * tagCost b p.2 := by
  intro p hp p₁ hp₁ p₂ hp₂
  exact (hn p hp).tagCost_split h (h₁ p₁ hp₁) (h₂ p₂ hp₂) b

omit [NeZero M] in
theorem carries_copies_retag {ι : Flag M → Flag M}
    (h : ∀ x ∈ xs, D.wall x.site = false ∧ D.wall (ι x.site) = false) :
    (D.retag (tags (copies ι xs))).Carries (copies ι xs) := by
  apply carries_retag
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact (h x hx).1
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact (h y hy).2

/-- After removing a band, assign the costs of each retained side and its image to its child.
Only the off-wall support in the two children needs to be checked for this identity. -/
theorem Carries.tagCost_extract_retag {D₁ D₂ : Diagram M} {m₁ m₂ : Flag M → Flag M}
    (hn : D.Carries xs) (P : FeatureLog M → Bool) (b : ℝ)
    (h₁ : ∀ x ∈ xs, P x = true → D₁.wall x.site = false ∧ D₁.wall (m₁ x.site) = false)
    (h₂ : ∀ x ∈ xs, P x = false → D₂.wall x.site = false ∧ D₂.wall (m₂ x.site) = false) :
    tagCost b (D₁.retag (tags (copies m₁ (xs.filter P)))) +
      tagCost b (D₂.retag (tags (copies m₂ (xs.filter fun x ↦ !P x)))) = 2 * tagCost b D := by
  refine hn.tagCost_split (List.filter_append_perm P xs).symm (carries_copies_retag ?_)
    (carries_copies_retag ?_) b
  · exact fun x hx ↦ h₁ x (List.mem_filter.1 hx).1 (List.mem_filter.1 hx).2
  · exact fun x hx ↦ h₂ x (List.mem_filter.1 hx).1 (by simpa using (List.mem_filter.1 hx).2)

/-! ### The labels at the root -/

/-- The last wall side on a bank, in the direction with the tile on the left. -/
def tipEnds (D : Diagram M) : Finset (Flag M) :=
  univ.filter fun f ↦ D.wall f ∧ D.wall (along f 1) = false

/-- Use the east or north bank to index straight fragments with free tips. A wall winding all
the way around the torus without a gap contributes no such end. -/
def fragmentEnds (D : Diagram M) : Finset (Flag M) :=
  D.tipEnds.filter fun f ↦ f.2.val < 2

/-- The original point, tip and fragment costs. A tip and its fragment may use the same gap
side. Point costs use the magnitude of the charge, including on odd copies. -/
def featureLogs (D : Diagram M) (G : ℝ → ℝ) (T F : Flag M → ℝ) : List (FeatureLog M) :=
  ((univ.filter D.Point).toList.map fun v ↦ ⟨sideAt v 0, G |D.charge v|⟩) ++
  (D.tipEnds.toList.map fun f ↦ ⟨along f 1, T f⟩) ++
  (D.fragmentEnds.toList.map fun f ↦ ⟨along f 1, F f⟩)

variable (D) (G : ℝ → ℝ) (T F : Flag M → ℝ)

theorem carries_featureLogs :
    (D.retag (tags (D.featureLogs G T F))).Carries (D.featureLogs G T F) := by
  apply carries_retag
  simp only [featureLogs, List.mem_append, List.mem_map, Finset.mem_toList]
  rintro x ((⟨v, hv, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩)
  · exact ((mem_filter.1 hv).2.2 0).1
  · exact (mem_filter.1 hf).2.2
  · exact (mem_filter.1 (mem_filter.1 hf).1).2.2

/-- The additive baseline is the offset plus the three original feature sums. -/
theorem tagCost_featureLogs (b : ℝ) :
    tagCost b (D.retag (tags (D.featureLogs G T F))) =
      b + (∑ v with D.Point v, G |D.charge v|) + (∑ f ∈ D.tipEnds, T f) +
        ∑ f ∈ D.fragmentEnds, F f := by
  rw [(D.carries_featureLogs G T F).tagCost_eq]
  simp [featureLogs, Function.comp_def, add_assoc]

variable {D} {lam : ℝ} {v : Tile M} {l m : List ℤ} {a : Fin 2 → ℤ} {b : ℤ} {f g : Flag M}

omit [NeZero M] in
/-- Marking the two paths does not move a label or change any cost. -/
theorem Carries.stencil (h : D.Carries xs) (p : ℂ × Diagram M)
    (hp : p ∈ D.stencilTerms lam v l m a b) : p.2.Carries xs := by
  simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
  exact ⟨h.offWall, h.base⟩

theorem tagCost_featureLogs_stencil (c : ℝ) (p : ℂ × Diagram M)
    (hp : p ∈ (D.retag (tags (D.featureLogs G T F))).stencilTerms lam v l m a b) :
    tagCost c p.2 = c + (∑ w with D.Point w, G |D.charge w|) + (∑ h ∈ D.tipEnds, T h) +
      ∑ h ∈ D.fragmentEnds, F h := by
  rw [tagCost_stencil _ c p hp, D.tagCost_featureLogs]

omit [NeZero M] in
theorem drop_retag (t : Flag M → ℝ) (lam : ℝ) (hf : D.Mark f) :
    (D.retag t).drop lam f = D.drop lam f := by
  simp [drop, retag, hf.1, hf.2.1]

theorem markCount_retag (D : Diagram M) (t : Flag M → ℝ) (lam w w' : ℝ) :
    (D.retag t).markCount lam w w' = D.markCount lam w w' := by
  refine congrArg Finset.card (filter_congr fun f _ ↦ ?_)
  by_cases hf : D.Mark f
  · rw [drop_retag t lam hf]
    rfl
  · exact iff_of_false (fun h ↦ hf h.1) (fun h ↦ hf h.1)

/-- Assigning new off-wall tags preserves every geometric hypothesis at the root. -/
theorem Geometry.retag {J r : ℕ} (h : Geometry lam J r D v l m a b f g) (t : Flag M → ℝ) :
    Geometry lam J r (D.retag t) v l m a b f g where
  regular := h.regular.retag t
  source := h.source
  banks := h.banks
  drop_left := (drop_retag t lam (h.left 0 0).mark).trans h.drop_left
  drop_right := (drop_retag t lam (h.right 0).mark).trans h.drop_right
  left := fun e i ↦ { h.left e i with }
  right := fun j ↦ { h.right j with }
  apart := h.apart
  marks := h.marks
  marks_s := (D.markCount_retag t lam _ _).trans h.marks_s
  marks_t := (D.markCount_retag t lam _ _).trans h.marks_t
  points := h.points
  charge_pos := h.charge_pos

/-- Recomputing the list after marking gives the very same features, locations and costs. -/
theorem Geometry.featureLogs_stencil {J r : ℕ} (h : Geometry lam J r D v l m a b f g)
    (p : ℂ × Diagram M) (hp : p ∈ D.stencilTerms lam v l m a b) :
    p.2.featureLogs G T F = D.featureLogs G T F := by
  simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
  let E := term lam D v (l ++ List.replicate i (a e)) (a e) (m ++ List.replicate j b) b
  have pt := (h.left e i).term_point (lam := lam) h.regular h.source (h.right j)
  have he : univ.filter E.Point = univ.filter D.Point :=
    filter_congr fun w _ ↦ (pt w).1
  change E.featureLogs G T F = D.featureLogs G T F
  unfold featureLogs
  rw [he]
  refine congrArg (· ++ _ ++ _) (List.map_congr_left fun w hw ↦ ?_)
  change FeatureLog.mk (sideAt w 0) (G |E.charge w|) = _
  have hc : E.charge w = D.charge w := (pt w).2 (mem_filter.1 (mem_toList.1 hw)).2
  rw [hc]

/-! ### Transport at an axis cut -/

omit [NeZero M] in
private theorem sum_filter_cost (P : Flag M → Prop) [DecidablePred P] (xs : List (FeatureLog M)) :
    ((xs.filter fun x ↦ decide (P x.site)).map cost).sum =
      (xs.map fun x ↦ if P x.site then x.cost else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : P x.site <;> simp [hx, ih]

/-- At a clear cut the tags on one side give precisely the original costs of the distant
points, tips and fragment ends on that side. -/
theorem Clear.featureLogs_half {r : ℕ} {axis : Bool} {k : ZMod M} (h : D.Clear r axis k)
    (s : Prop) :
    (((D.featureLogs G T F).filter fun x ↦ decide (Half axis k x.site.1 ↔ s)).map cost).sum =
      (∑ v ∈ univ.filter D.Point with Half axis k v ↔ s, G |D.charge v|) +
      (∑ f ∈ D.tipEnds with Half axis k f.1 ↔ s, T f) +
        ∑ f ∈ D.fragmentEnds with Half axis k f.1 ↔ s, F f := by
  have point (v) (hv : v ∈ univ.filter D.Point) :
      Half axis k (sideAt v 0).1 ↔ Half axis k v :=
    half_iff_of_near (fun g hg hn ↦ h.point v g hg hn (mem_filter.1 hv).2)
      (near_sideAt (by omega) v 0)
  have tip (f) (hf : f ∈ D.tipEnds) : Half axis k (along f 1).1 ↔ Half axis k f.1 := by
    refine half_iff_of_near (R := 4 * r + 1) (fun g hg hn ↦ ?_)
      (near_along f (by rw [abs_one]; push_cast; omega))
    have hw := (h.flag f g hg hn).1
    rw [(mem_filter.1 hf).2.1] at hw
    contradiction
  rw [sum_filter_cost (fun f ↦ Half axis k f.1 ↔ s)]
  simp only [featureLogs, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    Finset.sum_map_toList]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun x hx ↦ ?_
  · rw [point x hx]
  · rw [tip x hx]
  · rw [tip x (mem_filter.1 hx).1]

omit [NeZero M] in
private theorem tags_filter (P : Flag M → Bool) (xs : List (FeatureLog M)) (f : Flag M) :
    tags (xs.filter fun x ↦ P x.site) f = if P f then tags xs f else 0 := by
  induction xs with
  | nil => simp [tags]
  | cons x xs ih =>
    by_cases he : x.site = f
    · cases hp : P f <;> simp [tags_cons, he, hp, ih]
    · cases hp : P x.site <;> simp [tags_cons, he, hp, ih]

omit [NeZero M] in
private theorem tags_copies {ι : Flag M → Flag M} (hi : Function.Involutive ι)
    (xs : List (FeatureLog M)) (f : Flag M) :
    tags (copies ι xs) f = tags xs f + tags xs (ι f) := by
  have he (g : Flag M) : ι g = f ↔ g = ι f :=
    ⟨fun h ↦ (hi g).symm.trans (congrArg ι h), fun h ↦ (congrArg ι h).trans (hi f)⟩
  simp [copies, tags, Function.comp_def, he]

omit [NeZero M] in
private theorem Carries.copySide (hD : D.Carries xs) (hE : E.Carries xs)
    (P : Flag M → Bool) {ι : Flag M → Flag M} (hi : Function.Involutive ι)
    (hs : ∀ f, P (ι f) = !(P f)) (C : Diagram M)
    (hw : ∀ f, C.wall f = if P f then D.wall f else E.wall (ι f))
    (hb : ∀ f, C.base f = if P f then D.base f else E.base (ι f)) :
    C.Carries (copies ι (xs.filter fun x ↦ P x.site)) := by
  constructor
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨hx, hp⟩ := List.mem_filter.1 hx
      simp [hw, hp, hD.offWall x hx]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hy, hp⟩ := List.mem_filter.1 hy
    simp [hw, hs, hi y.site, hp, hE.offWall y hy]
  · intro f hf
    rw [tags_copies hi, tags_filter, tags_filter, hs, hb]
    cases hp : P f
    · simp [hw, hp] at hf
      simp [hE.base _ hf]
    · simp [hw, hp] at hf
      simp [hD.base _ hf]

/-- The two mixed joins of labelled diagrams carry the left and right sublists respectively,
each doubled by the actual torus mirror. -/
theorem Carries.cut (hD : D.Carries xs) (hE : E.Carries xs) (heven : Even M) (axis : Bool)
    (k : ZMod M) :
    (join axis k D (E.reflect axis k)).Carries
      (copies (mirror axis k) (xs.filter fun x ↦ decide (Half axis k x.site.1))) ∧
    (join axis k (D.reflect axis k) E).Carries
      (copies (mirror axis k) (xs.filter fun x ↦ !decide (Half axis k x.site.1))) := by
  let P (f : Flag M) := decide (Half axis k f.1)
  have hs (f : Flag M) : P (mirror axis k f) = !(P f) := by
    simp [P, mirror_eq, half_mirrorTile heven]
  constructor
  · apply hD.copySide hE P (mirror_mirror axis k) hs <;> intro f <;> simp [join, reflect, P]
  · apply hE.copySide hD (fun f ↦ !P f) (mirror_mirror axis k) (fun f ↦ by rw [hs])
    all_goals intro f; simp [join, reflect, P]

/-- Transport a common feature list to every term of the two children in a scheme cut. -/
theorem carries_cut {N A B : Comb M} {axis : Bool} {k : ZMod M} (heven : Even M)
    (hN : N.Perm (A.join axis k B)) (hne : N ≠ []) (hn : ∀ p ∈ N, p.2.Carries xs) :
    (∀ p ∈ A.join axis k (A.reflect axis k), p.2.Carries
      (copies (mirror axis k) (xs.filter fun x ↦ decide (Half axis k x.site.1)))) ∧
    (∀ p ∈ (B.reflect axis k).join axis k B, p.2.Carries
      (copies (mirror axis k) (xs.filter fun x ↦ !decide (Half axis k x.site.1)))) := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N hne
  obtain ⟨u, hu, v, hv, -⟩ := mem_join_iff.1 (hN.mem_iff.1 hp)
  have h (a) (ha : a ∈ A) (b) (hb : b ∈ B) : (join axis k a.2 b.2).Carries xs :=
    hn _ (hN.mem_iff.2 (mem_join_iff.2 ⟨a, ha, b, hb, rfl⟩))
  constructor
  · intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_join_iff.1 hp
    obtain ⟨a', ha', rfl⟩ := mem_reflect_iff.1 hq
    have hc := ((h a ha v hv).cut (h a' ha' v hv) heven axis k).1
    rw [join_join_left, (join_reflect_congr heven _ _ _).1] at hc
    exact hc
  · intro p hp
    obtain ⟨q, hq, b, hb, rfl⟩ := mem_join_iff.1 hp
    obtain ⟨b', hb', rfl⟩ := mem_reflect_iff.1 hq
    have hc := ((h u hu b' hb').cut (h u hu b hb) heven axis k).2
    rw [join_join_right, (join_reflect_congr heven _ _ _).2] at hc
    exact hc

/-- With a common list, the cut identity compares any two child terms to any parent term. -/
theorem tagCost_cut_of_carries {N A B : Comb M} {axis : Bool} {k : ZMod M} (heven : Even M)
    (hN : N.Perm (A.join axis k B)) (hn : ∀ p ∈ N, p.2.Carries xs) (c : ℝ) :
    ∀ p ∈ N, ∀ p₁ ∈ A.join axis k (A.reflect axis k), ∀ p₂ ∈ (B.reflect axis k).join axis k B,
      tagCost c p₁.2 + tagCost c p₂.2 = 2 * tagCost c p.2 := by
  intro p hp
  obtain ⟨h₁, h₂⟩ := carries_cut heven hN (List.ne_nil_of_mem hp) hn
  exact tagCost_extract_copies c
    (List.filter_append_perm (fun x ↦ decide (Half axis k x.site.1)) xs).symm hn h₁ h₂ p hp

end StatMech.Tiles.Diagram
