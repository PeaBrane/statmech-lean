module

public import StatMech.FK.Tiles.MixedDifference
public import StatMech.FK.Tiles.StringLines
import Mathlib.Tactic.Ring

/-!
# Support of the terms at an axis cut

A flag in a descendant comes from a root flag by selecting some of the ancestor mirrors.
For distant points one must also exclude charges created at the joins. Regularity at the
root and clearance of the ancestor cuts suffice. Reflect corners as vertices, which can
differ by one from the corresponding reflected tile indices even after many reflections.
-/

@[expose] public section
noncomputable section
open Classical
namespace StatMech.Tiles.Diagram.BoxFrame.Trace

variable {M : ℕ} {r : ℕ} {p : BoxFrame M} {cut : List Bool → Seam M} {h : List Bool}

/-- The actual seams at the ancestors of a node, most recent first. -/
def past {α : Type*} (cut : List Bool → α) : List Bool → List α
  | [] => []
  | _ :: h => cut h :: past cut h

/-- Clearance at the strict ancestors only. The next cut is still free to be chosen. -/
def ClearPast (p : BoxFrame M) (r : ℕ) (cut : List Bool → Seam M) : List Bool → Prop
  | [] => True
  | _ :: h => ClearPast p r cut h ∧ (p.node cut h).Clear r (cut h)

/-- Apply a selected sublist of mirrors in chronological order to a flag. -/
def flags (w : List (Seam M)) (f : Flag M) : Flag M :=
  w.foldr (fun s ↦ mirror s.1 s.2) f

/-- Apply the selected mirrors to a vertex when `vertex` is true, else to a tile. -/
def image (vertex : Bool) (w : List (Seam M)) (u : Tile M) : Tile M :=
  w.foldr (fun s ↦ if vertex then mirrorCorner s.1 s.2 else mirrorTile s.1 s.2) u

theorem flags_tile (w : List (Seam M)) (f : Flag M) : (flags w f).1 = image false w f.1 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change (mirror s.1 s.2 (flags w f)).1 = mirrorTile s.1 s.2 (image false w f.1)
    rw [mirror_eq, ← ih]

/-- The initial vertex remains a corner of its tile. Each reflection toggles the
offset in one coordinate, so the correction is at most one, independently of depth. -/
theorem corner_offset (w : List (Seam M)) (u : Tile M) :
    ∃ i j : ℤ, 0 ≤ i ∧ i ≤ 1 ∧ 0 ≤ j ∧ j ≤ 1 ∧
      image true w u = move (image false w u) i j := by
  induction w with
  | nil => exact ⟨0, 0, by decide, by decide, by decide, by decide, by simp [image, move]⟩
  | cons s w ih =>
    obtain ⟨i, j, hi, hi', hj, hj', he⟩ := ih
    rcases s with ⟨a, k⟩
    change ∃ i j : ℤ, 0 ≤ i ∧ i ≤ 1 ∧ 0 ≤ j ∧ j ≤ 1 ∧ mirrorCorner a k (image true w u) =
      move (mirrorTile a k (image false w u)) i j
    rw [he]
    cases a
    · exact ⟨1 - i, j, by omega, by omega, hj, hj',
        Prod.ext (by simp [mirrorTile, mirrorCorner, move]; ring) rfl⟩
    · exact ⟨i, 1 - j, hi, hi', by omega, by omega,
        Prod.ext rfl (by simp [mirrorTile, mirrorCorner, move]; ring)⟩

private theorem represented (p : BoxFrame M) (x : Assignment p.boxes.arity) :
    ∃ z ∈ p.terms, z.2 = p.boxes.diagram x :=
  ⟨_, p.perm.mem_iff.mpr (List.mem_map.mpr ⟨x, by simp, rfl⟩), rfl⟩

private theorem factors {s : Seam M} {side : Bool} {q : ℂ × Diagram M}
    (hq : q ∈ (p.child s side).terms) :
    ∃ x y : Assignment p.boxes.arity,
      q.2 = join s.1 s.2 (p.boxes.diagram x) ((p.boxes.diagram y).reflect s.1 s.2) ∨
      q.2 = join s.1 s.2 ((p.boxes.diagram y).reflect s.1 s.2) (p.boxes.diagram x) := by
  cases side
  · let S := p.boxes.inside s.1 s.2
    let N := (p.boxes.restrict S).terms
    change q ∈ N.join s.1 s.2 (N.reflect s.1 s.2) at hq
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_join_iff.mp hq
    obtain ⟨z, hz, rfl⟩ := mem_reflect_iff.mp hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    exact ⟨p.boxes.extend S i, p.boxes.extend S j, .inl rfl⟩
  · let S := fun i ↦ ¬p.boxes.inside s.1 s.2 i
    let N := (p.boxes.restrict S).terms
    change q ∈ (N.reflect s.1 s.2).join s.1 s.2 N at hq
    obtain ⟨y, hy, x, hx, rfl⟩ := mem_join_iff.mp hq
    obtain ⟨z, hz, rfl⟩ := mem_reflect_iff.mp hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    exact ⟨p.boxes.extend S i, p.boxes.extend S j, .inr rfl⟩

private theorem same_half {E A B : Diagram M} {a : Bool} {k : ZMod M}
    (e : E = join a k A B ∨ E = join a k B A) (u : Tile M) :
    (∀ f : Flag M, (Half a k f.1 ↔ Half a k u) → E.Same A f) ∨
    (∀ f : Flag M, (Half a k f.1 ↔ Half a k u) → E.Same B f) := by
  rcases e with rfl | rfl <;> by_cases h : Half a k u
  · exact .inl fun f hf ↦ same_join_left _ _ f (hf.mpr h)
  · exact .inr fun f hf ↦ same_join_right _ _ f (mt hf.mp h)
  · exact .inr fun f hf ↦ same_join_left _ _ f (hf.mpr h)
  · exact .inl fun f hf ↦ same_join_right _ _ f (mt hf.mp h)

/-- Flags trace back to actual root terms. Walls, sources and strings retain their
respective supports. This uses neither regularity nor clearance. -/
theorem flag {q : ℂ × Diagram M} (hq : q ∈ (p.node cut h).terms) (f : Flag M) :
    ∃ z ∈ p.terms, ∃ g w, List.Sublist w (past cut h) ∧ f = flags w g ∧ q.2.wall f = z.2.wall g ∧
      (q.2.source f = none ↔ z.2.source g = none) ∧ q.2.string f = z.2.string g := by
  induction h generalizing q f with
  | nil => exact ⟨q, hq, f, [], .slnil, rfl, rfl, Iff.rfl, rfl⟩
  | cons side h ih =>
    rw [node] at hq
    obtain ⟨x, y, e⟩ := factors hq
    rcases same_half e f.1 with ha | hb
    · obtain ⟨a, ha', ea⟩ := represented (p.node cut h) x
      obtain ⟨z, hz, g, w, hw, hf, h₁, h₂, h₃⟩ := ih ha' f
      have hs := ha f Iff.rfl
      refine ⟨z, hz, g, w, .cons _ hw, hf, ?_⟩
      rw [hs.wall, hs.source, hs.string, ← ea]
      exact ⟨h₁, h₂, h₃⟩
    · obtain ⟨b, hb', eb⟩ := represented (p.node cut h) y
      obtain ⟨z, hz, g, w, hw, hf, h₁, h₂, h₃⟩ := ih hb' (mirror (cut h).1 (cut h).2 f)
      have hs := hb f Iff.rfl
      refine ⟨z, hz, g, cut h :: w, .cons_cons _ hw, ?_, ?_⟩
      · change f = mirror (cut h).1 (cut h).2 (flags w g)
        rw [← hf, mirror_mirror]
      rw [hs.wall, hs.source, hs.string, ← eb]
      simp only [reflect, Option.map_eq_none_iff]
      exact ⟨h₁, h₂, h₃⟩

private theorem point_same {E A : Diagram M} {v : Tile M} (hv : E.Point v)
    (hs : ∀ d, E.Same A (sideAt v d)) : A.Point v ∧ E.charge v = A.charge v := by
  have e : E.charge v = A.charge v := Finset.sum_congr rfl fun d _ ↦ (hs d).string
  refine ⟨⟨e ▸ hv.1, fun d ↦ ?_⟩, e⟩
  rw [← (hs d).wall, ← (hs d).source]
  exact hv.2 d

variable [NeZero M]

/-- Every descendant term is regular. Each of its distant points is an original distant
point reflected in some sublist of the ancestor cuts, with one sign change per mirror. -/
theorem point (hr : ∀ z ∈ p.terms, z.2.Regular r) (hc : ClearPast p r cut h)
    {q : ℂ × Diagram M} (hq : q ∈ (p.node cut h).terms) :
    q.2.Regular r ∧ ∀ v, q.2.Point v →
      ∃ z ∈ p.terms, ∃ u w, List.Sublist w (past cut h) ∧ z.2.Point u ∧ v = image true w u ∧
        q.2.charge v = (-1) ^ w.length * z.2.charge u := by
  induction h generalizing q with
  | nil =>
    refine ⟨hr q hq, fun v hv ↦ ⟨q, hq, v, [], .slnil, hv, rfl, ?_⟩⟩
    simp
  | cons side h ih =>
    rw [node] at hq
    obtain ⟨x, y, e⟩ := factors hq
    obtain ⟨a, ha, ea⟩ := represented (p.node cut h) x
    obtain ⟨b, hb, eb⟩ := represented (p.node cut h) y
    rw [← ea, ← eb] at e
    obtain ⟨hc, hs⟩ := hc
    obtain ⟨ra, pa⟩ := ih hc ha
    obtain ⟨rb, pb⟩ := ih hc hb
    have hg := (p.node cut h).boxes.agree hs.1 x y
    rw [← ea, ← eb] at hg
    have hj := join_reflect_aux ra rb (hs.2 a ha) (hs.2 b hb) hg
    have hj' : q.2.Regular r ∧ ∀ v, OnCut (cut h).1 (cut h).2 (cutSide (cut h).1 v) →
        q.2.charge v = 0 := by
      rcases e with e | e <;> rw [e]
      · exact hj.1
      · exact hj.2
    refine ⟨hj'.1, fun v hv ↦ ?_⟩
    have off := mt (hj'.2 v) hv.1
    rcases same_half e v with h₁ | h₂
    · obtain ⟨hp, ep⟩ := point_same hv fun d ↦ h₁ _ (half_sideAt off d)
      obtain ⟨z, hz, u, w, hw, hu, ev, ec⟩ := pa v hp
      exact ⟨z, hz, u, w, .cons _ hw, hu, ev, ep.trans ec⟩
    · obtain ⟨hp, ep⟩ := point_same hv fun d ↦ h₂ _ (half_sideAt off d)
      rw [point_reflect _ _ rb.string_opp rb.wall_opp rb.source_opp] at hp
      rw [charge_reflect _ _ rb.string_opp] at ep
      obtain ⟨z, hz, u, w, hw, hu, ev, ec⟩ := pb _ hp
      refine ⟨z, hz, u, cut h :: w, .cons_cons _ hw, hu, ?_, ?_⟩
      · change v = mirrorCorner (cut h).1 (cut h).2 (image true w u)
        rw [← ev, mirrorCorner_mirrorCorner]
      rw [ep, ec, List.length_cons, pow_succ']
      ring

open StatMech.Tiles.Diagram.Seam

/-- An integer seam before reduction, including the choice of torus half. -/
structure Line where
  axis : Bool
  lower : Bool
  coord : ℤ

/-- Torus seam associated to a lifted line. -/
def Line.seam (M : ℕ) (s : Line) : Seam M := (s.axis, key M s.lower s.coord)

omit [NeZero M] in
theorem past_seam (M : ℕ) (L : List Bool → Line) (h : List Bool) :
    past (Line.seam M ∘ L) h = (past L h).map (Line.seam M) := by
  induction h <;> simp [past, *]

/-- Pull one coordinate back across one lifted vertex line. -/
def pull (vertex a : Bool) (s : Line) (t : ℤ) : ℤ :=
  if a = s.axis then 2 * s.coord - (if vertex then 0 else 1) - t else t

/-- Pull a test coordinate back through the mirrors, starting with the most recent.
Parallel reflections use the vertex formula at points and the tile formula at flags. -/
def preimage (vertex a : Bool) (w : List Line) (c : ℤ) : ℤ :=
  w.foldl (fun t s ↦ pull vertex a s t) c

/-- Test the original coordinate against preimages of the origin and the proposed seam.
The first inequality keeps the image inside the chart, the second gives its margin. -/
def RootAway (vertex a : Bool) (w : List Line) (c : ℤ) (B d : ℕ) (u : Tile M) : Prop :=
  ∃ t : ℤ, normal a u = (t : ZMod M) ∧ |t - preimage vertex a w 0| ≤ B ∧
    (d : ℤ) ≤ |t - preimage vertex a w c|

variable {u : Tile M} {a vertex : Bool} {w : List Line} {c t : ℤ} {B d : ℕ}

omit [NeZero M] in
private theorem step_lift (he : Even M) (s : Line) (hu : normal a u = (t : ZMod M)) :
    normal a ((if vertex then mirrorCorner (s.seam M).1 (s.seam M).2
      else mirrorTile (s.seam M).1 (s.seam M).2) u) = (pull vertex a s t : ZMod M) := by
  rcases s with ⟨b, lower, k⟩
  cases a <;> cases b <;> cases vertex <;>
    simp [normal, mirrorCorner, mirrorTile, Line.seam, pull, double_key he] at hu ⊢ <;> rw [hu]

omit [NeZero M] in
/-- Distances from an image to test coordinates are exactly the distances from the
original lift to their preimages. In particular no error grows with the number of cuts. -/
theorem image_lift (he : Even M) (vertex : Bool) (w : List Line)
    (hu : normal a u = (t : ZMod M)) :
    ∃ y : ℤ, normal a (image vertex (w.map (Line.seam M)) u) = (y : ZMod M) ∧
      ∀ z, |y - z| = |t - preimage vertex a w z| := by
  induction w with
  | nil => exact ⟨t, hu, fun _ ↦ rfl⟩
  | cons s w ih =>
    obtain ⟨y, hy, hd⟩ := ih
    refine ⟨pull vertex a s y, step_lift he s hy, fun z ↦ ?_⟩
    change |pull vertex a s y - z| = |t - preimage vertex a w (pull vertex a s z)|
    rw [← hd]
    unfold pull
    split
    · rw [← abs_neg (y - _)]
      congr 1
      omega
    · rfl

omit [NeZero M] in
theorem RootAway.away (hr : RootAway vertex a w c B d u) (he : Even M) :
    Away a c B d (image vertex (w.map (Line.seam M)) u) := by
  obtain ⟨t, ht, hb, hd⟩ := hr
  obtain ⟨y, hy, hdist⟩ := image_lift he vertex w ht
  rw [← hdist, sub_zero] at hb
  rw [← hdist] at hd
  exact ⟨y, hy, hb, hd⟩

/-- Non-string clearance at a descendant from tests on the root terms and a separate
test on its actual centers. It suffices to check all sublists of the ancestor seams,
including copies that might have been discarded. -/
theorem clearance (hr : ∀ z ∈ p.terms, z.2.Regular r) (hc : ClearPast p r cut h)
    (hw : past cut h = w.map (Line.seam M))
    (room : (B : ℤ) + |c| + 4 * r + 5 ≤ (M / 2 : ℕ))
    (centers : ∀ i, Away a c B (4 * r + 5) ((p.node cut h).boxes.center i))
    (walls : ∀ z ∈ p.terms, ∀ f, z.2.wall f = true ∨ z.2.source f ≠ none →
      ∀ l, List.Sublist l w → RootAway false a l c B (4 * r + 3) f.1)
    (points : ∀ z ∈ p.terms, ∀ u, z.2.Point u →
      ∀ l, List.Sublist l w → RootAway true a l c B (4 * r + 3) u) :
    (p.node cut h).Clearance r B a c := by
  refine ⟨room, centers, ?_, ?_⟩
  · intro q hq f hf
    obtain ⟨z, hz, g, l, hl, ef, ew, es, _⟩ := flag hq f
    rw [hw] at hl
    obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp hl
    rw [ew, ne_eq, es] at hf
    rw [ef, flags_tile]
    exact (walls z hz g hf l' hl').away (hr z hz).even
  · intro q hq v hv
    obtain ⟨z, hz, u, l, hl, hu, ev, _⟩ := (point hr hc hq).2 v hv
    rw [hw] at hl
    obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp hl
    rw [ev]
    exact (points z hz u hu l' hl').away (hr z hz).even

/-- Clearance can be checked inductively on any family of requests closed under taking
ancestors. String avoidance is required only on the chosen tree, and the other tests
may use clearance at the strict ancestors via `clearance`. -/
theorem clear_tree (he : Even M) (L : List Bool → Line) (P : List Bool → Prop)
    (prev : ∀ b h, P (b :: h) → P h)
    (test : ∀ h, P h → ClearPast p r (Line.seam M ∘ L) h →
      (p.node (Line.seam M ∘ L) h).Clearance r B (L h).axis (L h).coord)
    (strings : ∀ h, P h → ∀ q ∈ (p.node (Line.seam M ∘ L) h).terms, ∀ f,
      OnCut (L h).axis (key M (L h).lower (L h).coord) f → q.2.string f = 0)
    (hh : P h) : (p.node (Line.seam M ∘ L) h).Clear r ((L h).seam M) := by
  have prior : ClearPast p r (Line.seam M ∘ L) h := by
    induction h with
    | nil => trivial
    | cons b h ih =>
      have hp := prev b h hh
      have hc := ih hp
      exact ⟨hc, (test h hp hc).clear he (L h).lower (strings h hp)⟩
  exact (test h hh prior).clear he (L h).lower (strings h hh)

/-- Either flag of one of the two prospective marked steps following a fixed prefix. -/
def MarkedFlag (v : Tile M) (l : List ℤ) (c : ℤ) (f : Flag M) : Prop :=
  ∃ i : Fin 2, let g := lastSide v (l ++ List.replicate i c) c
    f = g ∨ f = opp g

/-- The root data for the stencil tests: regularity, unchanged walls and distant points,
and only the displayed prospective marked steps as possible sources. -/
theorem stencil_support {lam : ℝ} {J : ℕ} {D : Diagram M} {v : Tile M} {l m : List ℤ}
    {a : Fin 2 → ℤ} {b : ℤ} {x y : Flag M} (hg : Geometry lam J r D v l m a b x y)
    {q : ℂ × Diagram M} (hq : q ∈ (BoxFrame.stencil D lam v l m a b).terms) :
    q.2.Regular r ∧ q.2.wall = D.wall ∧ (∀ u, q.2.Point u ↔ D.Point u) ∧
    ∀ f, q.2.source f ≠ none → (∃ e, MarkedFlag v l (a e) f) ∨ MarkedFlag v m b f := by
  change q ∈ D.stencilTerms lam v l m a b at hq
  simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨e, _, i, _, j, _, rfl⟩ := hq
  have hl := hg.left e i
  have hm := hg.right j
  refine ⟨hl.term_regular hg.regular hg.source hm (hg.apart e i j), rfl,
    fun u ↦ (hl.term_point hg.regular hg.source hm u).1, fun f hf ↦ ?_⟩
  simp only [mark, hg.source] at hf
  split at hf
  · exact .inr ⟨j, by assumption⟩
  split at hf
  · exact .inl ⟨e, i, by assumption⟩
  exact (hf rfl).elim

/-- Clear all the requested cuts of a stencil from its original walls and distant
points, its candidate marked steps, the actual center margins, and string avoidance
on the chosen tree. The root tests use only integer preimages of the lifts. -/
theorem clear_stencil_tree {lam : ℝ} {J : ℕ} {D : Diagram M} {v : Tile M} {l m : List ℤ}
    {a : Fin 2 → ℤ} {b : ℤ} {x y : Flag M} (hg : Geometry lam J r D v l m a b x y)
    (L : List Bool → Line) (P : List Bool → Prop) (prev : ∀ b h, P (b :: h) → P h)
    (room : ∀ s, P s → (B : ℤ) + |(L s).coord| + 4 * r + 5 ≤ (M / 2 : ℕ))
    (centers : ∀ s, P s → ∀ i, Away (L s).axis (L s).coord B (4 * r + 5)
      (((stencil D lam v l m a b).node (Line.seam M ∘ L) s).boxes.center i))
    (support : ∀ s, P s → ∀ f,
      D.wall f = true ∨ (∃ e, MarkedFlag v l (a e) f) ∨ MarkedFlag v m b f →
      ∀ w, List.Sublist w (past L s) → RootAway false (L s).axis w (L s).coord B (4 * r + 3) f.1)
    (points : ∀ s, P s → ∀ u, D.Point u →
      ∀ w, List.Sublist w (past L s) → RootAway true (L s).axis w (L s).coord B (4 * r + 3) u)
    (strings : ∀ s, P s → ∀ q ∈ ((stencil D lam v l m a b).node (Line.seam M ∘ L) s).terms,
      ∀ f, OnCut (L s).axis (key M (L s).lower (L s).coord) f → q.2.string f = 0)
    (hh : P h) : ((stencil D lam v l m a b).node (Line.seam M ∘ L) h).Clear r ((L h).seam M) := by
  refine clear_tree (B := B) hg.regular.even L P prev ?_ strings hh
  intro s hs hprior
  refine clearance (fun _ hz ↦ (stencil_support hg hz).1) hprior (past_seam M L s)
    (room s hs) (centers s hs) ?_ ?_
  · intro z hz f hf
    obtain ⟨_, hw, _, hsource⟩ := stencil_support hg hz
    rw [hw] at hf
    exact support s hs f (hf.imp_right (hsource f))
  · intro z hz u hu
    exact points s hs u (((stencil_support hg hz).2.2.1 u).mp hu)

end StatMech.Tiles.Diagram.BoxFrame.Trace
