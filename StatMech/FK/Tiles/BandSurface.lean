module

public import StatMech.FK.Tiles.ShellSurface
import StatMech.FK.Tiles.CollarBox

/-!
# Original prices in the two diagonal norm children

Split the inherited occurrences by the actual tag lists of the vacant band. A tag on
either bank goes to the same child as its point or wall tip. Reflection then doubles
each retained list, preserving origins and matching the child points bijectively.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram
open FeatureLog FeatureCopy

variable {M : ℕ} [NeZero M] {r : ℕ} {N L R : Comb M} {d : ℂ × Diagram M}
  {E D A : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ} {xs ys : List (FeatureLog M)}

/-- A tag retained on one side certifies that the corresponding end is on that side. -/
theorem PlacedBand.tip_side (s : PlacedBand r N L R) (hd : d ∈ N)
    {f : Flag M} {x : FeatureLog M} (h : d.2.TipWitness f x) :
    (x ∈ s.ys → bandHalf s.lo true f) ∧ (x ∈ s.zs → bandHalf s.hi false f) := by
  rcases s.gap d hd f h.wall with ⟨hl, _⟩ | ⟨hr, _⟩
  · refine ⟨fun _ ↦ ?_, fun hx ↦ ((s.sitesR x hx).2 (hl.near (h.near le_rfl))).elim⟩
    unfold bandInterior at hl
    unfold bandHalf
    omega
  refine ⟨fun hx ↦ ((s.sitesL x hx).2 (hr.near (h.near le_rfl))).elim, fun _ ↦ ?_⟩
  unfold bandInterior at hr
  unfold bandHalf
  omega

namespace CopyRecord

variable (z : CopyRecord E D G T F xs) {q : Tile M → Prop} [DecidablePred q]
  {k : ZMod M} {W : Finset (Flag M)}

private theorem selected_sites
    (hp : ∀ x ∈ z.points, x.tag ∈ ys ↔ q x.here) :
    ((z.points.filter fun x ↦ decide (x.tag ∈ ys)).map here).Perm
      ((univ.filter D.Point).filter q).toList := by
  have nd := z.sites.symm.nodup (nodup_toList _)
  refine (List.perm_ext_iff_of_nodup (nd.sublist (List.filter_sublist.map here))
    (nodup_toList _)).mpr fun v ↦ ?_
  rw [List.mem_map, mem_toList, mem_filter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, hy⟩ := List.mem_filter.mp hx
    exact ⟨mem_toList.mp (z.sites.mem_iff.mp (List.mem_map.mpr ⟨x, hx, rfl⟩)),
      (hp x hx).mp (of_decide_eq_true hy)⟩
  rintro ⟨hv, hq⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (z.sites.mem_iff.mpr (mem_toList.mpr hv))
  exact ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true ((hp x hx).mpr hq)⟩, rfl⟩

/-- The two lists of point occurrences enumerate the child's charged corners exactly once. -/
theorem diagonal_sites
    (hp : ∀ x ∈ z.points, x.tag ∈ ys ↔ q x.here)
    (hs : DiagonalSide k D A ((univ.filter D.Point).filter q) W)
    (ho : ∀ f, D.string (opp f) = -D.string f) :
    let vs := (z.points.filter fun x ↦ decide (x.tag ∈ ys)).map here
    (vs ++ vs.map (diagCorner k)).Perm (univ.filter A.Point).toList := by
  intro vs
  have hv := z.selected_sites hp
  have nd : vs.Nodup := hv.symm.nodup (nodup_toList _)
  have mem (v) : v ∈ vs ↔ v ∈ (univ.filter D.Point).filter q :=
    hv.mem_iff.trans mem_toList
  have disj : vs.Disjoint (vs.map (diagCorner k)) := by
    intro v h₁ h₂
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h₂
    exact hs.points_apart w ((mem w).mp hw) ((mem _).mp h₁)
  refine (List.perm_ext_iff_of_nodup
    (nd.append (nd.map (diagCorner_involutive k).injective) disj) (nodup_toList _)).mpr fun v ↦ ?_
  rw [List.mem_append, mem_toList, mem_filter, and_iff_right (mem_univ v)]
  have pair (w) (hw : w ∈ vs) :=
    hs.point ho ((mem w).mp hw) (mem_filter.mp (mem_filter.mp ((mem w).mp hw)).1).2
  constructor
  · rintro (hw | hx)
    · exact (pair _ hw).1
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact (pair _ hw).2.1
  intro ha
  exact (hs.points_cover v ha).imp (mem _).mpr fun h ↦
    List.mem_map.mpr ⟨diagCorner k v, (mem _).mpr h, diagCorner_involutive k v⟩

/-- The parent charge gives the sign shared by all direct copies. -/
theorem pointWitness {x : FeatureCopy M (Tile M)} (hx : x ∈ z.points) :
    D.PointWitness x.here x.tag (D.charge x.here) := by
  rcases (z.point x hx).2.2 with h | h <;> exact ⟨h.point, rfl, h.site⟩

variable {p : Flag M → Prop}

/-- Tips and fragment tags retain their original indices in both copies of a half. -/
theorem diagonal_walls {cs : List (FeatureCopy M (Flag M))} {U : Finset (Flag M)}
    {C : Flag M → ℝ} (hc : ∀ x ∈ cs, x.origin ∈ U ∧ D.TipWitness x.here x.tag ∧
      x.tag.cost = C x.origin)
    (hw : ∀ a ∈ L, WallSide k D a.2 p)
    (hr : ∀ a ∈ L, ∀ f, a.2.wall (opp f) = a.2.wall f)
    (ht : ∀ f x, D.TipWitness f x → x ∈ ys → p f) :
    ∀ x ∈ doubled (opp ∘ diagFlag k) (diagFlag k) (cs.filter fun x ↦ decide (x.tag ∈ ys)),
      x.origin ∈ U ∧ x.tag.cost = C x.origin ∧ ∀ a ∈ L, a.2.TipWitness x.here x.tag := by
  have pair (x) (hx : x ∈ cs.filter fun x ↦ decide (x.tag ∈ ys)) (a) (ha : a ∈ L) :=
    let t := (hc x (List.mem_filter.mp hx).1).2.1
    t.diagonal (hr a ha) ((hw a ha).end_patch t.wall
      (ht _ _ t (of_decide_eq_true (List.mem_filter.mp hx).2)))
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · have h := hc x (List.mem_filter.mp hx).1
    exact ⟨h.1, h.2.2, fun a ha ↦ (pair x hx a ha).1⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have h := hc y (List.mem_filter.mp hy).1
  exact ⟨h.1, h.2.2, fun a ha ↦ (pair y hy a ha).2⟩

/-- The retained side of one parent term supplies the lists for each child summand. -/
def diagonalChild (hn : L ≠ []) (hl : ys.Perm (xs.filter fun x ↦ decide (x ∈ ys)))
    (hc : ∀ a ∈ L, a.2.Carries (copies (diagFlag k) ys))
    (hw : ∀ a ∈ L, WallSide k D a.2 p)
    (hs : ∀ a ∈ L, BandStrings k D a.2 p ((univ.filter D.Point).filter q))
    (ho : ∀ f, D.string (opp f) = -D.string f)
    (hr : ∀ a ∈ L, ∀ f, a.2.wall (opp f) = a.2.wall f)
    (hp : ∀ x ∈ z.points, x.tag ∈ ys ↔ q x.here)
    (ht : ∀ f x, D.TipWitness f x → x ∈ ys → p f) :
    SharedCopies E G T F L (copies (diagFlag k) ys) := by
  have side (a) (ha : a ∈ L) := (hw a ha).diagonal (hs a ha)
    (F := univ.filter fun f ↦ D.Mark f ∧ p f) (by simp)
  refine ⟨doubled (diagCorner k) (diagFlag k) (z.points.filter fun x ↦ decide (x.tag ∈ ys)),
    doubled (opp ∘ diagFlag k) (diagFlag k) (z.tips.filter fun x ↦ decide (x.tag ∈ ys)),
    doubled (opp ∘ diagFlag k) (diagFlag k) (z.fragments.filter fun x ↦ decide (x.tag ∈ ys)),
    hn, hc, labels_doubled _ _ (hl.trans (labels_filter _ z.labels)), ?_, ?_,
    diagonal_walls z.tip hw hr ht, diagonal_walls z.fragment hw hr ht⟩
  · intro a ha
    simpa only [doubled, List.map_append, List.map_map, Function.comp_def] using
      z.diagonal_sites hp (side a ha) ho
  have pair (x) (hx : x ∈ z.points.filter fun x ↦ decide (x.tag ∈ ys)) :
      E.Point x.origin ∧
      (D.charge x.here = E.charge x.origin ∨ D.charge x.here = -E.charge x.origin) ∧
      PointTag.Pair G L ys x.here x.tag (D.charge x.here) (diagCorner k x.here) (diagFlag k) := by
    obtain ⟨hx, hy⟩ := List.mem_filter.mp hx
    have hy' := of_decide_eq_true hy
    have h := z.point x hx
    have w := z.pointWitness hx
    have hv := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, w.point⟩, (hp _ hx).mp hy'⟩
    have both (a) (ha : a ∈ L) := w.diagonal (side a ha) ho hv
    exact ⟨h.1, h.2.2.imp (·.charge) (·.charge),
      ⟨hn, List.mem_append_left _ hy', h.price.symm, hc, fun a ha ↦ (both a ha).1⟩,
      hn, List.mem_append_right _ (List.mem_map.mpr ⟨x.tag, hy', rfl⟩),
      h.price.symm.trans (by rw [abs_neg]), hc, fun a ha ↦ (both a ha).2⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨hv, hs, hw⟩ := pair x hx
    exact ⟨hv, _, hs, hw.1⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hv, hs, hw⟩ := pair y hy
  refine ⟨hv, _, ?_, hw.2⟩
  rcases hs with e | e
  · exact .inr (congrArg Neg.neg e)
  · exact .inl ((congrArg Neg.neg e).trans (neg_neg _))

end CopyRecord

omit [NeZero M] in
/-- Filtering by membership recovers a side of a disjoint split, including repeats. -/
theorem FeatureLog.side_perm {zs : List (FeatureLog M)}
    (h : xs.Perm (ys ++ zs))
    (hd : ∀ x ∈ ys, x ∉ zs) :
    ys.Perm (xs.filter fun x ↦ decide (x ∈ ys)) := by
  let p := fun x ↦ decide (x ∈ ys)
  have hy : ys.filter p = ys := List.filter_eq_self.mpr fun _ hx ↦ decide_eq_true hx
  have hz : zs.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx ht ↦
    hd x (of_decide_eq_true ht) hx
  simpa only [List.filter_append, hy, hz, List.append_nil] using (h.filter p).symm

/-- One parent record supplies the complete inherited lists in all summands of both
children. The split concerns the original list with multiplicities, including coincident
tags. The two new lists on each side use exactly the mirrors specified by the band. -/
def PlacedBand.childCopies (s : PlacedBand r N L R) (hd : d ∈ N)
    (z : CopyRecord E d.2 G T F xs) (h : xs.Perm (s.ys ++ s.zs)) :
    SharedCopies E G T F L (copies (diagFlag s.lo) s.ys) ×
      SharedCopies E G T F R (copies (diagFlag s.hi) s.zs) := by
  have disj (x) (hy : x ∈ s.ys) (hz : x ∈ s.zs) := (s.sitesL x hy).2 (s.sitesR x hz).1
  have side (x) (hx : x ∈ z.points) :=
    let t := z.pointWitness hx
    s.point_side hd t.point (h.mem_iff.mp (z.labels.mem_iff.mpr (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))))) t.near
  have left (a) (ha : a ∈ L) : WallSide s.lo d.2 a.2 (bandHalf s.lo true) := by
    rw [s.lower d hd a ha]
    exact ((s.gap d hd).copies a.2 a.2).left.retag _
  have right (b) (hb : b ∈ R) : WallSide s.hi d.2 b.2 (bandHalf s.hi false) := by
    rw [s.upper d hd b hb]
    exact ((s.gap d hd).copies b.2 b.2).right.retag _
  constructor
  · refine z.diagonalChild s.left (side_perm h disj) ?_ left (s.stringsL d hd) (s.opposite d hd)
      (fun a ha ↦ (s.regular _ (List.mem_append_left _ ha)).1.wall_opp)
      (fun x hx ↦ (side x hx).1) (fun _ _ t ↦ (s.tip_side hd t).1)
    intro a ha
    exact (left a ha).carries (fun x hx ↦ (s.labels d hd).offWall x (List.mem_append_left _ hx))
      (fun x hx ↦ (s.sitesL x hx).1) (by rw [s.lower d hd a ha]; exact retag_twice _ _)
  have perm := side_perm (h.trans List.perm_append_comm) (fun x hz hy ↦ disj x hy hz)
  refine z.diagonalChild s.right perm ?_ right (s.stringsR d hd) (s.opposite d hd)
    (fun b hb ↦ (s.regular _ (List.mem_append_right _ hb)).1.wall_opp)
    (fun x hx ↦ (side x hx).2) (fun _ _ t ↦ (s.tip_side hd t).2)
  intro b hb
  exact (right b hb).carries (fun x hx ↦ (s.labels d hd).offWall x (List.mem_append_right _ hx))
    (fun x hx ↦ (s.sitesR x hx).1) (by rw [s.upper d hd b hb]; exact retag_twice _ _)

/-- The shared census is closed under diagonal extraction with the inherited split. -/
theorem SharedCopies.diagonal (z : SharedCopies E G T F N xs) (s : PlacedBand r N L R)
    (h : xs.Perm (s.ys ++ s.zs)) :
    Nonempty (SharedCopies E G T F L (copies (diagFlag s.lo) s.ys)) ∧
      Nonempty (SharedCopies E G T F R (copies (diagFlag s.hi) s.zs)) := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil N z.nonempty
  obtain ⟨l, u⟩ := s.childCopies ha (z.record a ha) h
  exact ⟨⟨l⟩, ⟨u⟩⟩

/-! ## Recovering a split from the physical placement

Distinct lists can give the same off-wall bases. Split the inherited list itself,
using regularity to decide the side at a site where the two periodic halves overlap.
This also handles zero totals without discarding any occurrences.
-/

namespace PlacedBand
variable {v w : Tile M} {t : Flag M}

private def Supports (D : Diagram M) (v : Tile M) (t : Flag M) : Prop :=
  (D.Point v ∧ Near 1 v t.1) ∨ ∃ a, D.TipWitness (v, a) ⟨t, 0⟩

private theorem tip_unique {f g : Flag M} {x : FeatureLog M} (hr : D.Regular r)
    (hf : D.TipWitness f x) (hg : D.TipWitness g x) : f = g := by
  have he : along g 1 = along f 1 ∨ along g 1 = opp (along f 1) := by
    rcases hg.site with h | h
    · exact hf.site.imp (h.symm.trans ·) (h.symm.trans ·)
    have e : along g 1 = opp x.site := by rw [h, opp_opp]
    rcases hf.site with j | j
    · exact .inr (by rw [e, j])
    exact .inl (by rw [e, j, opp_opp])
  rcases he with e | e
  · simpa [along_add, along_zero] using (congrArg (fun t ↦ along t (-1)) e).symm
  have eq : g = opp (along f 2) := by
    simpa [along_add, along_zero, along_opp_along] using congrArg (fun t ↦ along t (-1)) e
  have gap := hr.gap f hf.wall 1 (by simp) hf.gap 2 (by decide) (by have := hr.pos; omega)
  have hw := hg.wall
  rw [eq, hr.wall_opp] at hw
  simp [hw] at gap

private theorem Supports.near (h : Supports D v t) : Near 1 v t.1 := by
  rcases h with h | ⟨a, h⟩
  · exact h.2
  exact h.near le_rfl

private theorem Supports.unique (hr : D.Regular r) (hv : Supports D v t) (hw : Supports D w t) :
    v = w := by
  have hn := near_add hv.near (near_symm hw.near)
  have pos := hr.pos
  have far {v w : Tile M} (hn : Near (1 + 1) v w) (hv : D.Point v) (a : Fin 4) :
      D.wall (w, a) = false := by
    obtain ⟨i, j, hi, hj, e⟩ := hn
    rw [abs_le] at hi hj
    exact (hr.point_wall _ _ hv i j (by omega) (by omega) (by omega) (by omega) e).1
  rcases hv with hv | ⟨a, hv⟩ <;> rcases hw with hw | ⟨b, hw⟩
  · obtain ⟨i, j, hi, hj, e⟩ := hn
    exact hr.point_point v w hv.1 hw.1 ⟨i, j, by omega, by omega, e⟩
  · exact absurd hw.wall (by simp [far hn hv.1])
  · exact absurd hv.wall (by simp [far (near_symm hn) hw.1])
  exact congrArg Prod.fst (tip_unique hr hv hw)

private theorem Supports.of_tip {f : Flag M} {x : FeatureLog M} (h : D.TipWitness f x) :
    Supports D f.1 x.site :=
  .inr ⟨f.2, h.tip, h.site⟩

private theorem support (z : CopyRecord E D G T F xs) (x) (hx : x ∈ xs) :
    ∃ v, Supports D v x.site := by
  have h := z.labels.mem_iff.mp hx
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
  · have w := z.pointWitness hy
    exact ⟨_, .inl ⟨w.point, w.near⟩⟩
  · exact ⟨_, .of_tip (z.tip y hy).2.1⟩
  exact ⟨_, .of_tip (z.fragment y hy).2.1⟩

variable (s : PlacedBand r N L R)

private def lowerSite (D : Diagram M) (t : Flag M) : Prop :=
  bandHalf s.lo true t ∧ (¬bandHalf s.hi false t ∨
    ∃ v, Supports D v t ∧ bandHalf s.lo true (v, 0))

private theorem lowerSite_iff (hd : d ∈ N) (hr : d.2.Regular r) (h : Supports d.2 v t) :
    (s.lowerSite d.2 t ↔ bandHalf s.lo true (v, 0)) ∧
    (¬s.lowerSite d.2 t → bandHalf s.hi false t ∧ bandHalf s.hi false (v, 0)) := by
  have gap : (bandInterior s.lo true (v, 0) ∧ ¬bandHalf s.hi false (v, 0)) ∨
      (bandInterior s.hi false (v, 0) ∧ ¬bandHalf s.lo true (v, 0)) := by
    rcases h with h | ⟨a, h⟩
    · exact s.pointGap d hd v h.1
    exact s.gap d hd (v, a) h.wall
  rcases gap with ⟨hl, _⟩ | ⟨hu, hn⟩
  · have hv : bandHalf s.lo true (v, 0) := by unfold bandInterior at hl; unfold bandHalf; omega
    have ht : s.lowerSite d.2 t := ⟨hl.near h.near, .inr ⟨v, h, hv⟩⟩
    exact ⟨iff_of_true ht hv, fun he ↦ (he ht).elim⟩
  have hu' : bandHalf s.hi false t := hu.near h.near
  refine ⟨iff_of_false (fun he ↦ ?_) hn, fun _ ↦ ⟨hu', ?_⟩⟩
  · obtain ⟨w, hw, hl⟩ := he.2.resolve_left (not_not.mpr hu')
    exact hn (hw.unique hr h ▸ hl)
  unfold bandInterior at hu
  unfold bandHalf
  omega

omit [NeZero M] in
private theorem carried_tags (h : D.Carries xs) (h' : D.Carries ys) (f : Flag M) :
    tags xs f = tags ys f := by
  by_cases hf : D.wall f = false
  · exact (h.base f hf).symm.trans (h'.base f hf)
  have zero (zs : List (FeatureLog M)) (hz : ∀ x ∈ zs, D.wall x.site = false) :
      tags zs f = 0 := by
    induction zs with
    | nil => simp [tags]
    | cons x zs ih =>
      rw [List.forall_mem_cons] at hz
      have he : x.site ≠ f := fun e ↦ hf (e ▸ hz.1)
      simpa only [tags, List.map_cons, List.sum_cons, ite_eq_right he, zero_add] using ih hz.2
  exact (zero xs h.offWall).trans (zero ys h'.offWall).symm

omit [NeZero M] in
private theorem transport_tags (h : D.Carries xs) (h' : D.Carries ys) (k : ZMod M)
    (P : Flag M → Bool) :
    tags (copies (diagFlag k) (xs.filter fun x ↦ P x.site)) =
      tags (copies (diagFlag k) (ys.filter fun x ↦ P x.site)) := by
  have filt (zs : List (FeatureLog M)) (f : Flag M) :
      tags (zs.filter fun x ↦ P x.site) f = if P f then tags zs f else 0 := by
    have cons (x : FeatureLog M) (ws : List (FeatureLog M)) :
        tags (x :: ws) f = (if x.site = f then x.cost else 0) + tags ws f := by simp [tags]
    induction zs with
    | nil => simp [tags]
    | cons x zs ih =>
      by_cases he : x.site = f
      · cases hp : P f <;> simp [cons, he, hp, ih]
      · cases hp : P x.site <;> simp [cons, he, hp, ih]
  funext f
  have both (zs : List (FeatureLog M)) :
      tags (copies (diagFlag k) zs) f = tags zs f + tags zs (diagFlag k f) := by
    have he (g : Flag M) : diagFlag k g = f ↔ g = diagFlag k f :=
      ⟨fun e ↦ (diagFlag_involutive k g).symm.trans (congrArg (diagFlag k) e),
        fun e ↦ (congrArg (diagFlag k) e).trans (diagFlag_involutive k f)⟩
    simp [copies, tags, Function.comp_def, he]
  rw [both, both, filt, filt, filt, filt, carried_tags h h', carried_tags h h']

include s in
/-- Regularity separates the possible supports of a single flag. This recovers
occurrence lists from the parent census even if the band's own lists only agree
with that census through their off-wall bases. -/
theorem hasCopies (hd : d ∈ N) (hr : d.2.Regular r) (z : CopyRecord E d.2 G T F xs) :
    HasCopies E G T F r L ∧ HasCopies E G T F r R := by
  let P := fun t ↦ decide (s.lowerSite d.2 t)
  let Y := xs.filter fun x ↦ P x.site
  let Z := xs.filter fun x ↦ !P x.site
  have memY (x) : x ∈ Y ↔ x ∈ xs ∧ s.lowerSite d.2 x.site := by simp [Y, P]
  have memZ (x) : x ∈ Z ↔ x ∈ xs ∧ ¬s.lowerSite d.2 x.site := by simp [Z, P]
  have lower (x) (hx : x ∈ s.ys) : P x.site = true :=
    decide_eq_true ⟨(s.sitesL x hx).1, .inl (s.sitesL x hx).2⟩
  have upper (x) (hx : x ∈ s.zs) : ¬P x.site = true :=
    fun e ↦ (s.sitesR x hx).2 (of_decide_eq_true e).1
  have tagsL := transport_tags z.carries (s.labels d hd) s.lo P
  rw [List.filter_append, List.filter_eq_self.mpr lower, List.filter_eq_nil_iff.mpr upper,
    List.append_nil] at tagsL
  have tagsR := transport_tags z.carries (s.labels d hd) s.hi (fun t ↦ !P t)
  have y₀ : (s.ys.filter fun x ↦ !P x.site) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [lower x hx]
  have z₁ : (s.zs.filter fun x ↦ !P x.site) = s.zs :=
    List.filter_eq_self.mpr fun x hx ↦ by simpa using upper x hx
  rw [List.filter_append, y₀, z₁, List.nil_append] at tagsR
  have split : xs.Perm (Y ++ Z) :=
    (List.filter_append_perm (fun x : FeatureLog M ↦ P x.site) xs).symm
  have disj (x) (hy : x ∈ Y) (hz : x ∈ Z) := ((memZ x).mp hz).2 ((memY x).mp hy).2
  have side (x) (hx : x ∈ z.points) := s.lowerSite_iff hd hr
    (t := x.tag.site) (v := x.here) (.inl ⟨(z.pointWitness hx).point, (z.pointWitness hx).near⟩)
  have mem (x) (hx : x ∈ z.points) : x.tag ∈ xs :=
    z.labels.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  have left (a) (ha : a ∈ L) : WallSide s.lo d.2 a.2 (bandHalf s.lo true) := by
    rw [s.lower d hd a ha]
    exact ((s.gap d hd).copies a.2 a.2).left.retag _
  have right (b) (hb : b ∈ R) : WallSide s.hi d.2 b.2 (bandHalf s.hi false) := by
    rw [s.upper d hd b hb]
    exact ((s.gap d hd).copies b.2 b.2).right.retag _
  have rl (a) (ha : a ∈ L) := (s.regular _ (List.mem_append_left _ ha)).1
  have rr (b) (hb : b ∈ R) := (s.regular _ (List.mem_append_right _ hb)).1
  refine ⟨⟨rl, _, ⟨z.diagonalChild s.left (side_perm split disj) ?_ left (s.stringsL d hd)
    (s.opposite d hd) (fun a ha ↦ (rl a ha).wall_opp) ?_ ?_⟩⟩, rr, _, ⟨z.diagonalChild s.right
    (side_perm (split.trans List.perm_append_comm) (fun x hz hy ↦ disj x hy hz)) ?_ right
    (s.stringsR d hd) (s.opposite d hd) (fun b hb ↦ (rr b hb).wall_opp) ?_ ?_⟩⟩
  · intro a ha
    apply (left a ha).carries (fun x hx ↦ z.carries.offWall _ ((memY x).mp hx).1)
      (fun x hx ↦ ((memY x).mp hx).2.1)
    rw [show tags (copies (diagFlag s.lo) Y) = _ from tagsL, s.lower d hd a ha]
    exact retag_twice _ _
  · intro x hx
    rw [memY, and_iff_right (mem x hx), (side x hx).1]
  · intro f x h hx
    exact (s.lowerSite_iff hd hr (.of_tip h)).1.mp ((memY x).mp hx).2
  · intro b hb
    refine (right b hb).carries (fun x hx ↦ z.carries.offWall _ ((memZ x).mp hx).1) ?_ ?_
    · intro x hx
      obtain ⟨v, hv⟩ := support z x ((memZ x).mp hx).1
      exact ((s.lowerSite_iff hd hr hv).2 ((memZ x).mp hx).2).1
    rw [show tags (copies (diagFlag s.hi) Z) = _ from tagsR, s.upper d hd b hb]
    exact retag_twice _ _
  · intro x hx
    rw [memZ, and_iff_right (mem x hx), (side x hx).1]
  intro f x h hx
  exact ((s.lowerSite_iff hd hr (.of_tip h)).2 ((memZ x).mp hx).2).2

end PlacedBand

/-- A placed diagonal and a regular parent suffice, with no prescribed tag split. -/
theorem HasCopies.diagonal (h : HasCopies E G T F r N) (s : PlacedBand r N L R) :
    HasCopies E G T F r L ∧ HasCopies E G T F r R := by
  obtain ⟨hr, xs, ⟨z⟩⟩ := h
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil N z.nonempty
  exact s.hasCopies ha (hr a ha) (z.record a ha)

/-- In every scheme of the retagged stencil whose extractions are placed bands, each
leaf has one original-price list shared by all its summands, with a record per summand.
No estimate of extraction factors or of the FK comparisons enters this assertion. -/
theorem Scheme.placedRecords {lam e : ℝ} {J : ℕ} {u : Tile M} {l m : List ℤ} {a : Fin 2 → ℤ}
    {b : ℤ} {f g : Flag M} {Ext : Comb M → ℝ → Comb M → Comb M → Prop}
    {leaves : List (ℝ × Comb M)} (hg : Geometry lam J r E u l m a b f g)
    (hs : Scheme r Ext ((E.retag (tags (E.featureLogs G T F))).stencilTerms lam u l m a b) e leaves)
    (band : ∀ N e A B, Ext N e A B → PlacedBand r N A B) :
    ∀ q ∈ leaves, ∃ xs, ∀ p ∈ q.2, Nonempty (CopyRecord E p.2 G T F xs) := by
  intro q hq
  exact (hs.stencilCopies hg (fun _ _ _ _ he h ↦ h.diagonal (band _ _ _ _ he)) q hq).records

end StatMech.Tiles.Diagram
