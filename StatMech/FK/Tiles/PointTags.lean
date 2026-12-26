module

public import StatMech.FK.Tiles.PlacedBand
import Mathlib.Tactic.FinCases

/-!
# Point costs at the two kinds of reflection

Track a distant point and an incident flag through a stencil, mixed axis joins and
diagonal extractions. The chosen flag can change banks. The charge changes sign on
the mirror copy, but both copies retain the same original cost.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

open FeatureLog

variable {M : ℕ} {D E : Diagram M} {v : Tile M} {x : FeatureLog M} {q : ℝ}
  {r : ℕ} {a : Bool} {k : ZMod M}

/-- A signed charge at a distant point, with a label on either flag of an incident edge. -/
structure PointWitness (D : Diagram M) (v : Tile M) (x : FeatureLog M) (q : ℝ) : Prop where
  point : D.Point v
  charge : D.charge v = q
  site : ∃ d, x.site = sideAt v d ∨ x.site = opp (sideAt v d)

namespace PointWitness

theorem offWall (h : D.PointWitness v x q) (ho : ∀ f, D.wall (opp f) = D.wall f) :
    D.wall x.site = false := by
  obtain ⟨d, e | e⟩ := h.site
  · rw [e, (h.point.2 d).1]
  · rw [e, ho, (h.point.2 d).1]

private theorem near_site {f : Flag M} {d : Fin 4} {R : ℕ} (hr : 1 ≤ R)
    (hf : f = sideAt v d ∨ f = opp (sideAt v d)) : Near R v f.1 := by
  rcases hf with rfl | rfl
  · exact near_sideAt hr v d
  have e : (opp (sideAt v d)).1 = (sideAt v (d + 1)).1 := by
    fin_cases d <;> simp [opp, sideAt, dir, move, sub_eq_add_neg]
  rw [e]
  exact near_sideAt hr v _

/-- Both possible banks stay within one tile of the point, even after repeated reflections. -/
theorem near (h : D.PointWitness v x q) : Near 1 v x.site.1 := by
  obtain ⟨_, hf⟩ := h.site
  exact near_site le_rfl hf

theorem half (h : D.PointWitness v x q) (hc : D.Clear r a k) :
    Half a k x.site.1 ↔ Half a k v := by
  obtain ⟨_, hf⟩ := h.site
  exact half_iff_of_near (fun g hg hn ↦ hc.point v g hg hn h.point) (near_site (by omega) hf)

private theorem retained (h : D.PointWitness v x q) (hs : ∀ d, E.Same D (sideAt v d)) :
    E.PointWitness v x q := by
  have e : E.charge v = D.charge v := sum_congr rfl fun d _ ↦ (hs d).string
  refine ⟨⟨e ▸ h.point.1, fun d ↦ ?_⟩, e.trans h.charge, h.site⟩
  rw [(hs d).wall, (hs d).source]
  exact h.point.2 d

private theorem reflected_site (h : D.PointWitness v x q) {m : Flag M → Flag M}
    (hm : BankReflection m) (w : Tile M)
    (hedge : ∀ d, ∃ e, m (sideAt v d) = opp (sideAt w e)) :
    ∃ e, m x.site = sideAt w e ∨ m x.site = opp (sideAt w e) := by
  obtain ⟨d, hd⟩ := h.site
  obtain ⟨e, he⟩ := hedge d
  refine ⟨e, ?_⟩
  rcases hd with hd | hd
  · exact .inr ((congrArg m hd).trans he)
  · left
    rw [hd, hm.swap, he, opp_opp]

variable [NeZero M]

/-- The original point tag occurs in the canonical list with the magnitude cost. -/
theorem featureLogs (G : ℝ → ℝ) (T F : Flag M → ℝ) (hp : D.Point v) :
    ⟨sideAt v 0, G |D.charge v|⟩ ∈ D.featureLogs G T F ∧
      D.PointWitness v ⟨sideAt v 0, G |D.charge v|⟩ (D.charge v) := by
  refine ⟨?_, hp, rfl, 0, .inl rfl⟩
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
    (List.mem_map.mpr ⟨v, mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, hp⟩), rfl⟩))))

/-- A mixed axis join copies the point and its cost from the two indicated terms.
The common signed charge is needed at this point only. -/
theorem axis (h : D.PointWitness v x q) (h' : E.PointWitness v x q)
    (he : E.Regular r) (hc : D.Clear r a k) :
    let C := if Half a k x.site.1 then join a k D (E.reflect a k) else join a k (E.reflect a k) D
    C.PointWitness v x q ∧
      C.PointWitness (mirrorCorner a k v) ⟨mirror a k x.site, x.cost⟩ (-q) := by
  intro C
  have side {f : Flag M} {d : Fin 4} (hf : f = sideAt v d ∨ f = opp (sideAt v d)) :
      Half a k f.1 ↔ Half a k x.site.1 :=
    (half_iff_of_near (fun g hg hn ↦ hc.point v g hg hn h.point)
      (near_site (by omega) hf)).trans (h.half hc).symm
  have flip (f : Flag M) : Half a k (mirror a k f).1 ↔ ¬Half a k f.1 := by
    rw [mirror_eq, half_mirrorTile he.even]
  have other (d : Fin 4) :
      Half a k (sideAt (mirrorCorner a k v) d).1 ↔ ¬Half a k x.site.1 := by
    rw [← mirror_mirror a k (sideAt (mirrorCorner a k v) d), flip, mirror_sideAt,
      mirrorCorner_mirrorCorner, side (.inr rfl)]
  have hm : (E.reflect a k).PointWitness (mirrorCorner a k v) ⟨mirror a k x.site, x.cost⟩ (-q) := by
    refine ⟨?_, ?_, h'.reflected_site (.axis a k) _ fun d ↦ ⟨_, mirror_sideAt a k v d⟩⟩
    · rw [point_reflect a k he.string_opp he.wall_opp he.source_opp, mirrorCorner_mirrorCorner]
      exact h'.point
    · rw [charge_reflect a k he.string_opp, mirrorCorner_mirrorCorner, h'.charge]
  refine ⟨h.retained fun d ↦ ?_, hm.retained fun d ↦ ?_⟩
  · have hs := side (d := d) (.inl rfl)
    unfold C
    split
    · exact same_join_left _ _ _ (hs.mpr ‹_›)
    · exact same_join_right _ _ _ (mt hs.mp ‹_›)
  · unfold C
    split
    · exact same_join_right _ _ _ (fun ht ↦ (other d).mp ht ‹_›)
    · exact same_join_left _ _ _ ((other d).mpr ‹_›)

omit [NeZero M] in
/-- Diagonal reflection exchanges the two incident flags and reverses the charge. -/
theorem diagonal {V : Finset (Tile M)} {F : Finset (Flag M)} (h : D.PointWitness v x q)
    (s : DiagonalSide k D E V F) (ho : ∀ f, D.string (opp f) = -D.string f) (hv : v ∈ V) :
    E.PointWitness v x q ∧ E.PointWitness (diagCorner k v) ⟨diagFlag k x.site, x.cost⟩ (-q) := by
  obtain ⟨hp, hp', he, he'⟩ := s.point ho hv h.point
  refine ⟨⟨hp, he.trans h.charge, h.site⟩, hp', by rw [he', h.charge],
    h.reflected_site (.diagonal k) _ fun d ↦ ?_⟩
  have e := congrArg (diagFlag k) (sideAt_diagCorner k (diagCorner k v) d)
  rw [diagCorner_involutive k v, diagFlag_involutive k _] at e
  exact ⟨_, e⟩

end PointWitness

variable {N A B : Comb M} {G : ℝ → ℝ} {xs : List (FeatureLog M)}

/-- One occurrence in a common list, witnessed at the same point with the same signed charge
in every summand. The baseline function is evaluated at the magnitude of that charge. -/
structure PointTag (G : ℝ → ℝ) (N : Comb M) (xs : List (FeatureLog M))
    (v : Tile M) (x : FeatureLog M) (q : ℝ) : Prop where
  nonempty : N ≠ []
  mem : x ∈ xs
  cost : x.cost = G |q|
  carries : ∀ p ∈ N, p.2.Carries xs
  witness : ∀ p ∈ N, p.2.PointWitness v x q

namespace PointTag

/-- The two occurrences contributed by a retained point. The image retains the same scalar
cost at the reflected site, with the opposite signed charge. -/
def Pair (G : ℝ → ℝ) (N : Comb M) (ys : List (FeatureLog M)) (v : Tile M)
    (x : FeatureLog M) (q : ℝ) (w : Tile M) (m : Flag M → Flag M) : Prop :=
  PointTag G N (copies m ys) v x q ∧ PointTag G N (copies m ys) w ⟨m x.site, x.cost⟩ (-q)

private theorem pair (h : PointTag G N xs v x q) {ys : List (FeatureLog M)}
    {w : Tile M} {m : Flag M → Flag M} (hy : x ∈ ys) (hn : A ≠ [])
    (hc : ∀ p ∈ A, p.2.Carries (copies m ys))
    (hw : ∀ p ∈ A, p.2.PointWitness v x q ∧ p.2.PointWitness w ⟨m x.site, x.cost⟩ (-q)) :
    Pair G A ys v x q w m := by
  refine ⟨⟨hn, List.mem_append_left _ hy, h.cost, hc, fun p hp ↦ (hw p hp).1⟩,
    hn, List.mem_append_right _ (List.mem_map.mpr ⟨x, hy, rfl⟩), ?_, hc, fun p hp ↦ (hw p hp).2⟩
  exact h.cost.trans (by rw [abs_neg])

/-- The two tags in a pair represent distinct physical points, even at zero cost. -/
theorem Pair.apart {w : Tile M} {m : Flag M → Flag M} (h : Pair G N xs v x q w m) :
    v ≠ w := by
  rintro rfl
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N h.1.nonempty
  have hw := h.1.witness p hp
  have e : q = -q := hw.charge.symm.trans (h.2.witness p hp).charge
  exact hw.point.1 (hw.charge.trans (CharZero.eq_neg_self_iff.mp e))

variable [NeZero M]

/-- An original point corresponds exactly to its canonical tag in the retagged stencil. -/
theorem stencil {lam : ℝ} {J : ℕ} {u : Tile M} {l m : List ℤ} {a : Fin 2 → ℤ} {b : ℤ}
    {f g : Flag M} (hg : Geometry lam J r D u l m a b f g) (G : ℝ → ℝ) (T F : Flag M → ℝ) :
    let xs := D.featureLogs G T F
    let N := (D.retag (tags xs)).stencilTerms lam u l m a b
    PointTag G N xs v ⟨sideAt v 0, G |D.charge v|⟩ (D.charge v) ↔ D.Point v := by
  intro xs N
  have pt (p : ℂ × Diagram M) (hp : p ∈ N) :
      (p.2.Point v ↔ D.Point v) ∧ (D.Point v → p.2.charge v = D.charge v) := by
    simp only [N, stencilTerms, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
    exact ((hg.retag (tags xs)).left e i).term_point (lam := lam) (hg.regular.retag _)
      hg.source ((hg.retag (tags xs)).right j) v
  constructor
  · intro h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N h.nonempty
    exact (pt p hp).1.mp (h.witness p hp).point
  intro hv
  refine ⟨by simp [N, stencilTerms], (PointWitness.featureLogs G T F hv).1, rfl,
    (D.carries_featureLogs G T F).stencil, fun p hp ↦ ?_⟩
  exact ⟨(pt p hp).1.mpr hv, (pt p hp).2 hv, 0, .inl rfl⟩

/-- In either axis child, the half containing the point contributes both signed copies
to every mixed summand, on the actual filtered and doubled list of labels. -/
theorem axis (h : PointTag G N xs v x q) (hN : N.Perm (A.join a k B))
    (hr : ∀ p ∈ N, p.2.Regular r) (hc : ∀ p ∈ N, p.2.Clear r a k) :
    (Half a k v → Pair G (A.join a k (A.reflect a k))
      (xs.filter fun y ↦ decide (Half a k y.site.1)) v x q (mirrorCorner a k v) (mirror a k)) ∧
    (¬Half a k v → Pair G ((B.reflect a k).join a k B)
      (xs.filter fun y ↦ !decide (Half a k y.site.1)) v x q (mirrorCorner a k v) (mirror a k)) := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N h.nonempty
  obtain ⟨u, hu, w, hw, -⟩ := mem_join_iff.mp (hN.mem_iff.mp hp)
  have heven := (hr p hp).even
  have hs := (h.witness p hp).half (hc p hp)
  obtain ⟨hL, hR⟩ := carries_cut heven hN h.nonempty h.carries
  have mem (i) (hi : i ∈ A) (j) (hj : j ∈ B) :
      (i.1 * j.1, join a k i.2 j.2) ∈ N :=
    hN.mem_iff.mpr (mem_join_iff.mpr ⟨i, hi, j, hj, rfl⟩)
  constructor
  · intro hv
    have hx := hs.mpr hv
    refine h.pair (List.mem_filter.mpr ⟨h.mem, by simp [hx]⟩)
      (List.ne_nil_of_mem (mem_join_iff.mpr
        ⟨u, hu, _, mem_reflect_iff.mpr ⟨u, hu, rfl⟩, rfl⟩)) hL ?_
    intro t ht
    obtain ⟨i, hi, s, hs, rfl⟩ := mem_join_iff.mp ht
    obtain ⟨j, hj, rfl⟩ := mem_reflect_iff.mp hs
    have hi' := mem i hi w hw
    have hj' := mem j hj w hw
    have ht := (h.witness _ hi').axis (h.witness _ hj') (hr _ hj') (hc _ hi')
    simpa only [ite_eq_left hx, join_join_left, (join_reflect_congr heven _ _ _).1] using ht
  intro hv
  have hx := mt hs.mp hv
  refine h.pair (List.mem_filter.mpr ⟨h.mem, by simp [hx]⟩)
    (List.ne_nil_of_mem (mem_join_iff.mpr
      ⟨_, mem_reflect_iff.mpr ⟨w, hw, rfl⟩, w, hw, rfl⟩)) hR ?_
  intro t ht
  obtain ⟨s, hs, i, hi, rfl⟩ := mem_join_iff.mp ht
  obtain ⟨j, hj, rfl⟩ := mem_reflect_iff.mp hs
  have hi' := mem u hu i hi
  have hj' := mem u hu j hj
  have ht := (h.witness _ hi').axis (h.witness _ hj') (hr _ hj') (hc _ hi')
  simpa only [ite_eq_right hx, join_join_right, (join_reflect_congr heven _ _ _).2] using ht

/-- The signed point margins select exactly the same side as the incident flag whenever
the band split includes this label. This holds in particular for a permutation of the
inherited list. Equality of aggregate costs alone does not imply membership. -/
theorem point_side (h : PointTag G N xs v x q) (s : PlacedBand r N A B)
    (hx : x ∈ s.ys ++ s.zs) :
    (x ∈ s.ys ↔ bandHalf s.lo true (v, 0)) ∧ (x ∈ s.zs ↔ ¬bandHalf s.lo true (v, 0)) := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil N h.nonempty
  have hw := h.witness d hd
  exact s.point_side hd hw.point hx hw.near

/-- Either diagonal child receives both copies of each point retained on its side,
with the original cost in every summand of that child. -/
theorem diagonal (h : PointTag G N xs v x q) (s : PlacedBand r N A B)
    (hx : x ∈ s.ys ++ s.zs) :
    (bandHalf s.lo true (v, 0) → Pair G A s.ys v x q (diagCorner s.lo v) (diagFlag s.lo)) ∧
    (¬bandHalf s.lo true (v, 0) → Pair G B s.zs v x q (diagCorner s.hi v) (diagFlag s.hi)) := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil N h.nonempty
  have hw := h.witness d hd
  obtain ⟨hy, hz⟩ := h.point_side s hx
  have left (p) (hp : p ∈ A) : WallSide s.lo d.2 p.2 (bandHalf s.lo true) := by
    rw [s.lower d hd p hp]
    exact ((s.gap d hd).copies p.2 p.2).left.retag _
  have right (p) (hp : p ∈ B) : WallSide s.hi d.2 p.2 (bandHalf s.hi false) := by
    rw [s.upper d hd p hp]
    exact ((s.gap d hd).copies p.2 p.2).right.retag _
  constructor
  · intro hv
    refine h.pair (hy.mpr hv) s.left (fun p hp ↦ ?_) fun p hp ↦ ?_
    · exact (left p hp).carries
        (fun y he ↦ (s.labels d hd).offWall y (List.mem_append_left _ he))
        (fun y he ↦ (s.sitesL y he).1) (by rw [s.lower d hd p hp]; exact retag_twice _ _)
    have side := (left p hp).diagonal (s.stringsL d hd p hp)
      (F := univ.filter fun f ↦ d.2.Mark f ∧ bandHalf s.lo true f) (by simp)
    exact hw.diagonal side (s.opposite d hd)
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw.point⟩, hv⟩)
  intro hv
  refine h.pair (hz.mpr hv) s.right (fun p hp ↦ ?_) fun p hp ↦ ?_
  · exact (right p hp).carries
      (fun y he ↦ (s.labels d hd).offWall y (List.mem_append_right _ he))
      (fun y he ↦ (s.sitesR y he).1) (by rw [s.upper d hd p hp]; exact retag_twice _ _)
  have side := (right p hp).diagonal (s.stringsR d hd p hp)
    (F := univ.filter fun f ↦ d.2.Mark f ∧ bandHalf s.hi false f) (by simp)
  exact hw.diagonal side (s.opposite d hd)
    (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw.point⟩, hv⟩)

end PointTag

end StatMech.Tiles.Diagram
