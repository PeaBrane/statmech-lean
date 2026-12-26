module

public import StatMech.FK.Tiles.SurfaceBudget

/-!
# Feature occurrences at an axis reflection

A retained half contributes two copies of every feature. Point occurrences continue
to enumerate the charged corners bijectively, even for mixed terms of the norm square.
Tip and fragment prices stay attached to the original ends.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram
open FeatureLog

variable {M : ℕ} {xs : List (FeatureLog M)}

namespace FeatureCopy

/-- Attach the reflected copy of each occurrence, changing only its location and tag site. -/
def doubled {ι : Type} (m : ι → ι) (j : Flag M → Flag M) (C : List (FeatureCopy M ι)) :
    List (FeatureCopy M ι) :=
  C ++ C.map fun x ↦ ⟨x.origin, m x.here, ⟨j x.tag.site, x.tag.cost⟩⟩

variable {pts : List (FeatureCopy M (Tile M))} {tips frags : List (FeatureCopy M (Flag M))}

/-- A split by tag retains the exact multiplicity in each of the three lists. -/
theorem labels_filter (s : FeatureLog M → Bool)
    (h : xs.Perm (pts.map tag ++ tips.map tag ++ frags.map tag)) :
    (xs.filter s).Perm ((pts.filter fun x ↦ s x.tag).map tag ++
      (tips.filter fun x ↦ s x.tag).map tag ++ (frags.filter fun x ↦ s x.tag).map tag) := by
  simpa only [List.filter_append, List.filter_map, Function.comp_def] using h.filter s

/-- Copying each list separately gives the same multiset as copying their concatenation. -/
theorem labels_doubled (m : Tile M → Tile M) (j : Flag M → Flag M)
    (h : xs.Perm (pts.map tag ++ tips.map tag ++ frags.map tag)) :
    (copies j xs).Perm ((doubled m j pts).map tag ++ (doubled (opp ∘ j) j tips).map tag ++
      (doubled (opp ∘ j) j frags).map tag) := by
  refine (h.append (h.map fun x ↦ { x with site := j x.site })).trans ?_
  rw [← Multiset.coe_eq_coe]
  simp only [doubled, List.map_append, List.map_map, Function.comp_def, ← Multiset.coe_add]
  ac_rfl

end FeatureCopy

variable [NeZero M] {E D : Diagram M} {N A B : Comb M} {G : ℝ → ℝ} {T F : Flag M → ℝ}
  {r : ℕ} {a : Bool} {k : ZMod M}

/-- A single census for all terms at a node. The signs at each point also agree across
terms. Membership of the labels and all off-wall base values refer to the same list. -/
structure SharedCopies (E : Diagram M) (G : ℝ → ℝ) (T F : Flag M → ℝ) (N : Comb M)
    (xs : List (FeatureLog M)) where
  points : List (FeatureCopy M (Tile M))
  tips : List (FeatureCopy M (Flag M))
  fragments : List (FeatureCopy M (Flag M))
  nonempty : N ≠ []
  carries : ∀ p ∈ N, p.2.Carries xs
  labels : xs.Perm (points.map FeatureCopy.tag ++ tips.map FeatureCopy.tag ++
    fragments.map FeatureCopy.tag)
  sites : ∀ p ∈ N, (points.map FeatureCopy.here).Perm (univ.filter p.2.Point).toList
  point : ∀ x ∈ points, E.Point x.origin ∧ ∃ q,
    (q = E.charge x.origin ∨ q = -E.charge x.origin) ∧ PointTag G N xs x.here x.tag q
  tip : ∀ x ∈ tips, x.origin ∈ E.tipEnds ∧ x.tag.cost = T x.origin ∧
    ∀ p ∈ N, p.2.TipWitness x.here x.tag
  fragment : ∀ x ∈ fragments, x.origin ∈ E.fragmentEnds ∧ x.tag.cost = F x.origin ∧
    ∀ p ∈ N, p.2.TipWitness x.here x.tag

namespace SharedCopies

/-- The leaf record for any summand, retaining the common lists. -/
def record (z : SharedCopies E G T F N xs) (p) (hp : p ∈ N) : CopyRecord E p.2 G T F xs where
  points := z.points
  tips := z.tips
  fragments := z.fragments
  carries := z.carries p hp
  labels := z.labels
  sites := z.sites p hp
  point x hx := by
    obtain ⟨hv, _, hs, hw⟩ := z.point x hx
    exact hw.matches hv hs hp
  tip x hx := ⟨(z.tip x hx).1, (z.tip x hx).2.2 p hp, (z.tip x hx).2.1⟩
  fragment x hx := ⟨(z.fragment x hx).1, (z.fragment x hx).2.2 p hp, (z.fragment x hx).2.1⟩

/-- All terms of the stencil have the same original point, tip and fragment lists. -/
theorem stencil {lam : ℝ} {J : ℕ} {u : Tile M} {l m : List ℤ} {a : Fin 2 → ℤ} {b : ℤ}
    {f g : Flag M} (hg : Geometry lam J r E u l m a b f g) (G : ℝ → ℝ) (T F : Flag M → ℝ) :
    let xs := E.featureLogs G T F
    let N := (E.retag (tags xs)).stencilTerms lam u l m a b
    Nonempty (SharedCopies E G T F N xs) := by
  intro xs N
  have wall (p) (hp : p ∈ N) : p.2.wall = E.wall := by
    simp only [N, stencilTerms, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
    rfl
  refine ⟨⟨(univ.filter E.Point).toList.map (fun v ↦ ⟨v, v, sideAt v 0, G |E.charge v|⟩),
    E.tipEnds.toList.map (fun f ↦ ⟨f, f, along f 1, T f⟩),
    E.fragmentEnds.toList.map (fun f ↦ ⟨f, f, along f 1, F f⟩),
    by simp [N, stencilTerms], (E.carries_featureLogs G T F).stencil,
    by simp [xs, featureLogs, Function.comp_def], ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    have he : univ.filter p.2.Point = univ.filter E.Point := by
      simp only [N, stencilTerms, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
      have hr := hg.retag (tags xs)
      exact filter_congr fun v _ ↦
        ((hr.left e i).term_point (lam := lam) hr.regular hr.source (hr.right j) v).1
    simp [he, Function.comp_def]
  · simp only [List.mem_map, mem_toList, mem_filter, mem_univ, true_and]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hv, _, .inl rfl, (PointTag.stencil hg G T F).mpr hv⟩
  · simp only [List.mem_map, mem_toList]
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨hf, rfl, fun p hp ↦ ⟨by simpa [tipEnds, wall p hp] using hf, .inl rfl⟩⟩
  simp only [List.mem_map, mem_toList]
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨hf, rfl, fun p hp ↦
    ⟨by simpa [tipEnds, wall p hp] using (mem_filter.mp hf).1, .inl rfl⟩⟩

private def keep (a : Bool) (k : ZMod M) (s : Bool) (v : Tile M) : Bool :=
  if s then decide (Half a k v) else !decide (Half a k v)

private def mixed (a : Bool) (k : ZMod M) (s : Bool) (D D' : Diagram M) : Diagram M :=
  if s then join a k D (D'.reflect a k) else join a k (D'.reflect a k) D

variable {s : Bool} {D' : Diagram M}

omit [NeZero M] in
private theorem mixed_eq {v : Tile M} (h : keep a k s v) :
    (if Half a k v then join a k D (D'.reflect a k) else join a k (D'.reflect a k) D) =
      mixed a k s D D' := by
  cases s <;> simp [keep] at h <;> simp [mixed, h]

private theorem mixed_regular (hd : D.Regular r) (hd' : D'.Regular r)
    (hc : D.Clear r a k) (hc' : D'.Clear r a k) (ha : D.Agree r a k D') (s : Bool) :
    (mixed a k s D D').Regular r ∧
      ∀ v, OnCut a k (cutSide a v) → (mixed a k s D D').charge v = 0 := by
  obtain ⟨hl, hr⟩ := join_reflect_aux hd hd' hc hc' ha
  cases s
  · exact hr
  exact hl

-- Mirror a flag incident to v whose image belongs to the tile indexed by the image corner.
private theorem keep_mirror (hd : D.Regular r) (hc : D.Clear r a k) (s : Bool)
    {v : Tile M} (hv : D.Point v) :
    keep a k s (mirrorCorner a k v) = !(keep a k s v) := by
  let x : FeatureLog M := ⟨opp (sideAt v (flipDir a 1)), 0⟩
  have hx : D.PointWitness v x (D.charge v) := ⟨hv, rfl, _, .inr rfl⟩
  have e : (mirror a k x.site).1 = mirrorCorner a k v := by
    change (mirror a k (opp (sideAt v (flipDir a 1)))).1 = _
    rw [mirror_opp, mirror_sideAt, flipDir_flipDir, opp_opp]
    rfl
  cases s <;> simp [keep, ← e, mirror_eq, half_mirrorTile hd.even, hx.half hc]

omit [NeZero M] in
private theorem point_of_same {v : Tile M} (hv : D.Point v)
    (h : ∀ d, D.Same D' (sideAt v d)) : D'.Point v := by
  have e : D.charge v = D'.charge v := sum_congr rfl fun d _ ↦ (h d).string
  refine ⟨e ▸ hv.1, fun d ↦ ?_⟩
  rw [← (h d).wall, ← (h d).source]
  exact hv.2 d

-- In particular no extra point is created at the join of two different summands.
private theorem mixed_cover (hd : D.Regular r) (hd' : D'.Regular r)
    (hc : D.Clear r a k) (hc' : D'.Clear r a k) (ha : D.Agree r a k D')
    {v : Tile M} (hv : (mixed a k s D D').Point v) :
    (D.Point v ∧ keep a k s v) ∨
    (D'.Point (mirrorCorner a k v) ∧ keep a k s (mirrorCorner a k v)) := by
  have off := mt ((mixed_regular hd hd' hc hc' ha s).2 v) hv.1
  by_cases h : keep a k s v = true
  · refine .inl ⟨point_of_same hv fun d ↦ ?_, h⟩
    cases s <;> simp [keep] at h
    · exact same_join_right _ _ _ (mt (half_sideAt off d).mp h)
    exact same_join_left _ _ _ ((half_sideAt off d).mpr h)
  have hp : (D'.reflect a k).Point v := by
    apply point_of_same hv
    intro d
    cases s <;> simp [keep] at h
    · exact same_join_left _ _ _ ((half_sideAt off d).mpr h)
    exact same_join_right _ _ _ (mt (half_sideAt off d).mp h)
  rw [point_reflect a k hd'.string_opp hd'.wall_opp hd'.source_opp] at hp
  have he := keep_mirror hd' hc' s hp
  rw [mirrorCorner_mirrorCorner] at he
  exact .inr ⟨hp, by simpa [he] using h⟩

open FeatureCopy

private theorem kept_sites (z : SharedCopies E G T F N xs) {p} (hp : p ∈ N)
    (hc : p.2.Clear r a k) (s : Bool) (v : Tile M) :
    v ∈ (z.points.filter fun x ↦ keep a k s x.tag.site.1).map here ↔
      p.2.Point v ∧ keep a k s v := by
  have half (x) (hx : x ∈ z.points) :
      keep a k s x.tag.site.1 = keep a k s x.here := by
    obtain ⟨-, _, -, hw⟩ := z.point x hx
    simp only [keep, (hw.witness p hp).half hc]
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hx, hs⟩ := List.mem_filter.mp hx
    obtain ⟨-, _, -, hw⟩ := z.point x hx
    exact ⟨(hw.witness p hp).point, (half x hx).symm.trans hs⟩
  rintro ⟨hv, hs⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp
    ((z.sites p hp).mem_iff.mpr (mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, hv⟩)))
  exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, (half x hx).trans hs⟩, rfl⟩

private theorem mixed_sites (z : SharedCopies E G T F N xs) {p p'}
    (hp : p ∈ N) (hp' : p' ∈ N) (hd : p.2.Regular r) (hd' : p'.2.Regular r)
    (hc : p.2.Clear r a k) (hc' : p'.2.Clear r a k) (ha : p.2.Agree r a k p'.2)
    (s : Bool) :
    let C := mixed a k s p.2 p'.2
    let pts := z.points.filter fun x ↦ keep a k s x.tag.site.1
    ((doubled (mirrorCorner a k) (mirror a k) pts).map here).Perm
      (univ.filter C.Point).toList := by
  intro C pts
  let vs := pts.map here
  let m := mirrorCorner a k
  have inv : Function.Involutive m := mirrorCorner_mirrorCorner a k
  have nd : vs.Nodup := by
    have h := (z.sites p hp).symm.nodup (nodup_toList _)
    exact h.sublist (List.filter_sublist.map _)
  have dis : List.Disjoint vs (vs.map m) := by
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨hu, hs⟩ := (z.kept_sites hp hc s u).mp hu
    have hm := ((z.kept_sites hp hc s (m u)).mp hv).2
    simp [m, keep_mirror hd hc s hu, hs] at hm
  have e : (doubled m (mirror a k) pts).map here = vs ++ vs.map m := by
    simp only [doubled, List.map_append, List.map_map, vs, Function.comp_def]
  rw [e]
  apply (List.perm_ext_iff_of_nodup (nd.append (nd.map inv.injective) dis)
    (nodup_toList _)).mpr
  intro v
  rw [mem_toList, mem_filter, and_iff_right (mem_univ _), List.mem_append]
  constructor
  · intro hv
    have both (u) (hu : u ∈ vs) : C.Point u ∧ C.Point (m u) := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      obtain ⟨hx, hs⟩ := List.mem_filter.mp hx
      obtain ⟨-, _, -, hw⟩ := z.point x hx
      have hw' := (hw.witness p hp).axis (hw.witness p' hp') hd' hc
      rw [mixed_eq hs] at hw'
      exact ⟨hw'.1.point, hw'.2.point⟩
    rcases hv with hv | hv
    · exact (both _ hv).1
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (both _ hu).2
  intro hv
  rcases mixed_cover hd hd' hc hc' ha (s := s) hv with h | h
  · exact .inl ((z.kept_sites hp hc s _).mpr h)
  exact .inr (List.mem_map.mpr ⟨m v, (z.kept_sites hp' hc' s _).mpr h, inv v⟩)

/-- At an axis child the lists are the actual retained occurrences and their images.
The second copy of a wall end is marked on the opposite bank. -/
def AxisChild (z : SharedCopies E G T F N xs) (r : ℕ) (a : Bool) (k : ZMod M)
    (test : FeatureLog M → Bool) (C : Comb M) : Prop :=
  (∀ p ∈ C, p.2.Regular r) ∧
  ∃ w : SharedCopies E G T F C (copies (mirror a k) (xs.filter test)),
    w.points = doubled (mirrorCorner a k) (mirror a k) (z.points.filter fun x ↦ test x.tag) ∧
    w.tips = doubled (opp ∘ mirror a k) (mirror a k) (z.tips.filter fun x ↦ test x.tag) ∧
    w.fragments = doubled (opp ∘ mirror a k) (mirror a k)
      (z.fragments.filter fun x ↦ test x.tag)

private theorem side (z : SharedCopies E G T F N xs)
    (hr : ∀ p ∈ N, p.2.Regular r) (hc : ∀ p ∈ N, p.2.Clear r a k)
    (s : Bool) {C : Comb M} (hn : C ≠ [])
    (rep : ∀ t ∈ C, ∃ p ∈ N, ∃ q ∈ N, p.2.Agree r a k q.2 ∧ t.2 = mixed a k s p.2 q.2)
    (car : ∀ t ∈ C, t.2.Carries (copies (mirror a k) (xs.filter fun y ↦ keep a k s y.site.1)))
    (pair : ∀ v x q, PointTag G N xs v x q → keep a k s v →
      PointTag.Pair G C (xs.filter fun y ↦ keep a k s y.site.1) v x q
        (mirrorCorner a k v) (mirror a k)) :
    z.AxisChild r a k (fun y ↦ keep a k s y.site.1) C := by
  let test (y : FeatureLog M) := keep a k s y.site.1
  let j := mirror a k
  let m := mirrorCorner a k
  let pts := z.points.filter fun x ↦ test x.tag
  let tips := z.tips.filter fun x ↦ test x.tag
  let frags := z.fragments.filter fun x ↦ test x.tag
  have walls (L : List (FeatureCopy M (Flag M))) (U : Finset (Flag M)) (W : Flag M → ℝ)
      (hw : ∀ x ∈ L, x.origin ∈ U ∧ x.tag.cost = W x.origin ∧
        ∀ p ∈ N, p.2.TipWitness x.here x.tag) :
      ∀ x ∈ doubled (opp ∘ j) j (L.filter fun x ↦ test x.tag),
        x.origin ∈ U ∧ x.tag.cost = W x.origin ∧ ∀ p ∈ C, p.2.TipWitness x.here x.tag := by
    have both (x) (hx : x ∈ L) (hs : test x.tag) (t) (ht : t ∈ C) :
        t.2.TipWitness x.here x.tag ∧
          t.2.TipWitness (opp (j x.here)) ⟨j x.tag.site, x.tag.cost⟩ := by
      obtain ⟨p, hp, q, hq, ha, he⟩ := rep t ht
      have h := ((hw x hx).2.2 p hp).axis (hr _ hp) (hr _ hq) (hc _ hp) (hc _ hq) ha
      rw [mixed_eq hs, ← he] at h
      exact ⟨h.1, h.2.1⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨hx, hs⟩ := List.mem_filter.mp hx
      exact ⟨(hw x hx).1, (hw x hx).2.1, fun t ht ↦ (both x hx hs t ht).1⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hy, hs⟩ := List.mem_filter.mp hy
    exact ⟨(hw y hy).1, (hw y hy).2.1, fun t ht ↦ (both y hy hs t ht).2⟩
  constructor
  · intro t ht
    obtain ⟨p, hp, q, hq, ha, he⟩ := rep t ht
    rw [he]
    exact (mixed_regular (hr _ hp) (hr _ hq) (hc _ hp) (hc _ hq) ha s).1
  refine ⟨⟨doubled m j pts, doubled (opp ∘ j) j tips, doubled (opp ∘ j) j frags, hn,
    car, labels_doubled m j (labels_filter test z.labels), ?_, ?_,
    walls _ _ _ z.tip, walls _ _ _ z.fragment⟩, rfl, rfl, rfl⟩
  · intro t ht
    obtain ⟨p, hp, q, hq, ha, he⟩ := rep t ht
    rw [he]
    exact z.mixed_sites hp hq (hr _ hp) (hr _ hq) (hc _ hp) (hc _ hq) ha s
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N z.nonempty
  have both (x) (hx : x ∈ pts) : E.Point x.origin ∧ ∃ q,
      (q = E.charge x.origin ∨ q = -E.charge x.origin) ∧
      PointTag.Pair G C (xs.filter test) x.here x.tag q (m x.here) j := by
    obtain ⟨hx, hs⟩ := List.mem_filter.mp hx
    obtain ⟨hv, q, he, hw⟩ := z.point x hx
    change keep a k s x.tag.site.1 = true at hs
    simp only [keep, (hw.witness p hp).half (hc p hp)] at hs
    exact ⟨hv, q, he, pair _ _ _ hw hs⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨hv, q, he, hw⟩ := both x hx
    exact ⟨hv, q, he, hw.1⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hv, q, he, hw⟩ := both y hy
  refine ⟨hv, -q, ?_, hw.2⟩
  rcases he with rfl | rfl
  · exact .inr rfl
  exact .inl (neg_neg _)

/-- A clear cut propagates a single census to both norm squares, including their mixed
terms. Each child is regular, so the result can be applied at the next cut. -/
theorem axis (z : SharedCopies E G T F N xs) (hN : N.Perm (A.join a k B))
    (hr : ∀ p ∈ N, p.2.Regular r) (hc : ∀ p ∈ N, p.2.Clear r a k)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p.2.Agree r a k q.2)
    (hB : ∀ p ∈ B, ∀ q ∈ B, p.2.Agree r a k q.2) :
    z.AxisChild r a k (fun y ↦ decide (Half a k y.site.1)) (A.join a k (A.reflect a k)) ∧
    z.AxisChild r a k (fun y ↦ !decide (Half a k y.site.1)) ((B.reflect a k).join a k B) := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N z.nonempty
  obtain ⟨u, hu, v, hv, -⟩ := mem_join_iff.mp (hN.mem_iff.mp hp)
  have he := (hr _ hp).even
  obtain ⟨hl, hrr⟩ := carries_cut he hN z.nonempty z.carries
  have mem (i) (hi : i ∈ A) (j) (hj : j ∈ B) :
      (i.1 * j.1, join a k i.2 j.2) ∈ N :=
    hN.mem_iff.mpr (mem_join_iff.mpr ⟨i, hi, j, hj, rfl⟩)
  constructor
  · refine z.side hr hc true (List.ne_nil_of_mem (mem_join_iff.mpr
      ⟨u, hu, _, mem_reflect_iff.mpr ⟨u, hu, rfl⟩, rfl⟩)) ?_ hl ?_
    · intro t ht
      obtain ⟨i, hi, q, hq, rfl⟩ := mem_join_iff.mp ht
      obtain ⟨j, hj, rfl⟩ := mem_reflect_iff.mp hq
      refine ⟨_, mem i hi v hv, _, mem j hj v hv, (hA i hi j hj).join_left v.2, ?_⟩
      simp only [mixed, ite_true, join_join_left, (join_reflect_congr he _ _ _).1]
    intro _ _ _ hw hs
    exact (hw.axis hN hr hc).1 (by simpa [keep] using hs)
  refine z.side hr hc false (List.ne_nil_of_mem (mem_join_iff.mpr
    ⟨_, mem_reflect_iff.mpr ⟨v, hv, rfl⟩, v, hv, rfl⟩)) ?_ hrr ?_
  · intro t ht
    obtain ⟨q, hq, i, hi, rfl⟩ := mem_join_iff.mp ht
    obtain ⟨j, hj, rfl⟩ := mem_reflect_iff.mp hq
    refine ⟨_, mem u hu i hi, _, mem u hu j hj, (hB i hi j hj).join_right u.2, ?_⟩
    simp [mixed, join_join_right, (join_reflect_congr he _ _ _).2]
  intro _ _ _ hw hs
  exact (hw.axis hN hr hc).2 (by simpa [keep] using hs)

end SharedCopies

/-- At a regular node, the existence of one census shared by every summand. -/
def HasCopies (E : Diagram M) (G : ℝ → ℝ) (T F : Flag M → ℝ) (r : ℕ) (N : Comb M) : Prop :=
  (∀ p ∈ N, p.2.Regular r) ∧ ∃ xs, Nonempty (SharedCopies E G T F N xs)

/-- Every term of the node has a record for the same list of actual labels. -/
theorem HasCopies.records (h : HasCopies E G T F r N) :
    ∃ xs, ∀ p ∈ N, Nonempty (CopyRecord E p.2 G T F xs) := by
  obtain ⟨_, xs, ⟨z⟩⟩ := h
  exact ⟨xs, fun p hp ↦ ⟨z.record p hp⟩⟩

variable {Ext : Comb M → ℝ → Comb M → Comb M → Prop} {e : ℝ} {L : List (ℝ × Comb M)}

/-- Propagate the census to all leaves of a scheme. Only extraction steps require a
separate transport lemma. All axis cuts use the regularity inherited at the current node. -/
theorem Scheme.hasCopies (hs : Scheme r Ext N e L) (root : HasCopies E G T F r N)
    (he : ∀ N e A B, Ext N e A B → HasCopies E G T F r N →
      HasCopies E G T F r A ∧ HasCopies E G T F r B) :
    ∀ q ∈ L, HasCopies E G T F r q.2 := by
  induction hs with
  | leaf N =>
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact root
  | @cut N A B _ _ _ _ a k hN hk hA hB _ _ ih₁ ih₂ =>
    obtain ⟨hr, xs, ⟨z⟩⟩ := root
    have hc (p) (hp : p ∈ N) : p.2.Clear r a k :=
      (hk p (List.mem_append_left _ (List.mem_append_left _ hp))).1
    obtain ⟨⟨hl, l, -⟩, ⟨hr, u, -⟩⟩ := z.axis hN hr hc hA hB
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact (List.mem_append.mp ht).elim (ih₁ ⟨hl, _, ⟨l⟩⟩ t) (ih₂ ⟨hr, _, ⟨u⟩⟩ t)
  | extract hx _ _ ih₁ ih₂ =>
    obtain ⟨hl, hr⟩ := he _ _ _ _ hx root
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact (List.mem_append.mp ht).elim (ih₁ hl t) (ih₂ hr t)

/-- All leaves of a scheme starting from the retagged stencil have common records,
provided the extraction rule transports them. This concerns only the occurrence lists,
independently of the FK estimates. -/
theorem Scheme.stencilCopies {lam : ℝ} {J : ℕ} {u : Tile M} {l m : List ℤ} {a : Fin 2 → ℤ}
    {b : ℤ} {f g : Flag M} (hg : Geometry lam J r E u l m a b f g)
    (hs : Scheme r Ext ((E.retag (tags (E.featureLogs G T F))).stencilTerms lam u l m a b) e L)
    (he : ∀ N e A B, Ext N e A B → HasCopies E G T F r N →
      HasCopies E G T F r A ∧ HasCopies E G T F r B) :
    ∀ q ∈ L, HasCopies E G T F r q.2 := by
  refine hs.hasCopies ⟨?_, _, SharedCopies.stencil hg G T F⟩ he
  intro p hp
  simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
  have h := hg.retag (tags (E.featureLogs G T F))
  exact (h.left e i).term_regular h.regular h.source (h.right j) (h.apart e i j)

/-- Every leaf of a tree of axis cuts has a common label list with a record for every
summand. This holds for arbitrary original prices, including coincident and zero costs. -/
theorem Scheme.axisRecords {lam : ℝ} {J : ℕ} {u : Tile M} {l m : List ℤ} {a : Fin 2 → ℤ}
    {b : ℤ} {f g : Flag M} (hg : Geometry lam J r E u l m a b f g)
    (hs : Scheme r (fun _ _ _ _ ↦ False)
      ((E.retag (tags (E.featureLogs G T F))).stencilTerms lam u l m a b) e L) :
    ∀ q ∈ L, ∃ xs, ∀ p ∈ q.2, Nonempty (CopyRecord E p.2 G T F xs) := by
  intro q hq
  exact (hs.stencilCopies hg (fun _ _ _ _ h ↦ h.elim) q hq).records

end StatMech.Tiles.Diagram
