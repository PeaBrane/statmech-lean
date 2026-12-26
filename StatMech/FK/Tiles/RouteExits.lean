module

public import StatMech.FK.Tiles.ChartLifts
public import StatMech.FK.Tiles.PivotSources
import Mathlib.Tactic.FinCases

/-!
# Leaving a polygon bank along a common prefix

Both possible marked sides touch the corner one step beyond the prefix. Keeping that
one corner free excludes old traversals in either direction. A vacant path after the
initial normal step and clearance at the endpoint suffice for the remaining exit tests.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace StatMech.Tiles
namespace Diagram

variable {M r : ℕ} {v w : Tile M} {l m : List ℤ} {c : ℤ} {f : Flag M} {D : Diagram M}

/-- Corners of the path, including the start and end and retaining repeated visits. -/
def pathCorners : Tile M → List ℤ → List (Tile M)
  | v, [] => [v]
  | v, d :: l => v :: pathCorners (pathEnd v [d]) l

private theorem start_mem (v : Tile M) (l : List ℤ) : v ∈ pathCorners v l := by
  cases l <;> exact List.mem_cons_self

private theorem end_mem (v : Tile M) (l : List ℤ) : pathEnd v l ∈ pathCorners v l := by
  induction l generalizing v with
  | nil => exact List.mem_cons_self
  | cons d l ih => exact List.mem_cons_of_mem _ (ih (pathEnd v [d]))

private theorem corners_snoc (v : Tile M) (l : List ℤ) (c : ℤ) :
    pathCorners v (l ++ [c]) = pathCorners v l ++ [step (pathEnd v l) (c : ZMod 4)] := by
  induction l generalizing v with
  | nil => rfl
  | cons d l ih => exact congrArg (v :: ·) (ih (pathEnd v [d]))

private theorem edge_corners (h : f ∈ sides v l) :
    ∃ u d, f = sideAt u d ∧ u ∈ pathCorners v l ∧ step u d ∈ pathCorners v l := by
  induction l generalizing v with
  | nil => simp [sides] at h
  | cons d l ih =>
    rw [sides, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, _, rfl, List.mem_cons_self, List.mem_cons_of_mem _ (start_mem _ l)⟩
    obtain ⟨u, b, e, hu, hu'⟩ := ih h
    exact ⟨u, b, e, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hu'⟩

private theorem touched {u : Tile M} {d : Fin 4}
    (h : sideAt u d ∈ sides v l ∨ opp (sideAt u d) ∈ sides v l) :
    u ∈ pathCorners v l ∧ step u d ∈ pathCorners v l := by
  rcases h with h | h
  · obtain ⟨q, b, e, hq, hq'⟩ := edge_corners h
    obtain ⟨rfl, rfl⟩ := sideAt_inj.mp e
    exact ⟨hq, hq'⟩
  obtain ⟨q, b, e, hq, hq'⟩ := edge_corners h
  have e' := congrArg opp e
  rw [opp_opp, opp_sideAt] at e'
  rw [opp_sideAt] at e
  have hstep : step u d = q := (sideAt_inj.mp e).1
  exact ⟨(sideAt_inj.mp e').1.symm ▸ hq', hstep.symm ▸ hq⟩

/-- Neither choice of marked edge has occurred on a path avoiding their common corner. -/
theorem missed_marks (i : Fin 2)
    (h : step (pathEnd v l) (c : ZMod 4) ∉ pathCorners w m) :
    lastSide v (l ++ List.replicate i c) c ∉ sides w m ∧
      opp (lastSide v (l ++ List.replicate i c) c) ∉ sides w m := by
  rw [← not_or, lastSide, pathEnd_append]
  intro he
  have ht := touched he
  fin_cases i
  · exact h ht.2
  · exact h ht.1

private theorem simple_marks (i : Fin 2)
    (h : step (pathEnd v l) (c : ZMod 4) ∉ pathCorners v l) :
    lastSide v (l ++ List.replicate i c) c ∉ sides v (l ++ List.replicate i c) ∧
      opp (lastSide v (l ++ List.replicate i c) c) ∉ sides v (l ++ List.replicate i c) := by
  have he := missed_marks i h
  fin_cases i
  · simpa using he
  simp only [List.replicate_one, sides_append, sides, List.mem_append,
    List.mem_singleton, not_or]
  refine ⟨⟨he.1, ?_⟩, he.2, ?_⟩
  · rw [lastSide, pathEnd_append]
    intro e
    have hs : step (pathEnd v l) (c : ZMod 4) = pathEnd v l := (sideAt_inj.mp e).1
    exact h (by rw [hs]; exact end_mem v l)
  intro e
  have eq := (opp_sideAt (pathEnd v (l ++ [c])) (c : ZMod 4)).symm.trans e
  exact (by decide : ∀ d : Fin 4, d + 2 ≠ d) (c : ZMod 4) (sideAt_inj.mp eq).2

variable [NeZero M]

/-- Leave by the normal side at the chosen bank. Every corner after that step, including
the arrival corner, is incident to no wall. -/
def ExitsBank (D : Diagram M) (v : Tile M) (l : List ℤ) (f : Flag M) : Prop :=
  ∃ (d : ℤ) (t : List ℤ), l = d :: t ∧ sideAt v (d : ZMod 4) = stem f ∧
    ∀ y ∈ pathCorners (pathEnd v [d]) t, y ∈ D.vacant

/-- The normal step identifies the start, even when the rest of the path self-intersects. -/
theorem ExitsBank.start {d : Fin 4} (h : D.ExitsBank v l (sideAt w d)) : v = w := by
  obtain ⟨_, _, _, e, -⟩ := h
  exact (sideAt_inj.mp (eq_sideAt_of_stem e.symm).2).1.symm

private theorem ExitsBank.extend (h : D.ExitsBank v l f)
    (hv : step (pathEnd v l) (c : ZMod 4) ∈ D.vacant) (i : Fin 2) :
    D.ExitsBank v (l ++ List.replicate i c) f := by
  fin_cases i
  · simpa using h
  obtain ⟨d, t, rfl, ed, ht⟩ := h
  refine ⟨d, t ++ [c], rfl, ed, fun y hy ↦ ?_⟩
  rw [corners_snoc, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact ht y hy
  · exact hv

private theorem vacant_side (hy : w ∈ D.vacant) (d : Fin 4) :
    D.wall (sideAt w d) = false ∧ ∀ x, D.wall x → stem x ≠ sideAt w d := by
  have hc := (mem_filter.mp hy).2
  refine ⟨hc d, fun x hx e ↦ ?_⟩
  rw [(eq_sideAt_of_stem e).2, hc] at hx
  contradiction

private theorem ExitsBank.crossing (h : D.ExitsBank v l f)
    (ho : ∀ g, D.wall (opp g) = D.wall g) (hf : D.wall f) :
    (sides v l).head? = some (stem f) ∧ (sides v l).count (stem f) = 1 ∧
    (∀ g ∈ sides v l, D.wall g = false) ∧
    ∀ x, D.wall x → opp (stem x) ∉ sides v l ∧ (stem x ∈ sides v l → x = f) := by
  obtain ⟨d, t, rfl, ed, ht⟩ := h
  have tails (x) (hx : D.wall x) : stem x ∉ sides (pathEnd v [d]) t := by
    intro e
    obtain ⟨y, b, eq, hy, -⟩ := edge_corners e
    exact (vacant_side (ht y hy) b).2 x hx eq
  have arrive (g) (hg : g ∈ sides v (d :: t)) :
      D.wall g = false ∧ ∀ x, D.wall x → opp (stem x) ≠ g := by
    obtain ⟨y, b, e, hy⟩ : ∃ y b, g = sideAt y b ∧
        step y b ∈ pathCorners (pathEnd v [d]) t := by
      rw [sides, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨_, _, rfl, start_mem _ t⟩
      obtain ⟨y, b, e, -, hy⟩ := edge_corners hg
      exact ⟨y, b, e, hy⟩
    obtain ⟨hw, hs⟩ := vacant_side (ht _ hy) (b + 2)
    refine ⟨by rw [← ho, e, opp_sideAt]; exact hw, fun x hx eq ↦ hs x hx ?_⟩
    rw [← opp_opp (stem x), eq, e, opp_sideAt]
    rfl
  refine ⟨by rw [sides, ed]; rfl, ?_, fun g hg ↦ (arrive g hg).1, fun x hx ↦ ⟨?_, ?_⟩⟩
  · simp [sides, ed, List.count_eq_zero_of_not_mem (tails f hf)]
  · exact fun hg ↦ (arrive _ hg).2 x hx rfl
  intro hg
  rw [sides, List.mem_cons] at hg
  have e := hg.resolve_right (tails x hx)
  obtain ⟨ex, hx'⟩ := eq_sideAt_of_stem e
  obtain ⟨ef, hf'⟩ := eq_sideAt_of_stem ed.symm
  have hd : x.2 = f.2 := add_right_cancel (ex.symm.trans ef)
  exact hx'.trans ((congrArg (fun a ↦ sideAt v (a + 3)) hd).trans hf'.symm)

variable {ι : Type*} [Fintype ι] {P : PolygonRoutes M ι} {a : Fin 4 → Fin 4}
  {lam : ℝ} {A B : ChargeList lam}

/-- Clearances at a prefix endpoint before choosing either direction or marked step.
Only the background routes of nonzero angle need to miss the unit neighbourhood. -/
structure ProbeClear (lam : ℝ) (r : ℕ) (D : Diagram M) (P : PolygonRoutes M ι)
    (q : Tile M) : Prop where
  walls : ∀ g, Near (4 * r + 3) q g.1 → D.wall g = false
  points : ∀ j, ¬Near (4 * r + 3) q (P.point j)
  routes : ∀ k, let s := P.routes lam (polygonShort lam) k
    s.angle ≠ 0 → ∀ y ∈ pathCorners s.start s.steps, ¬Near 1 q y

omit [NeZero M] in
private theorem near_step (v : Tile M) (d : Fin 4) : Near 1 v (step v d) := by
  have hd : ∀ b : Fin 4, |(dir b).1| ≤ 1 ∧ |(dir b).2| ≤ 1 := by decide
  exact ⟨_, _, (hd d).1, (hd d).2, rfl⟩

omit [NeZero M] in
private theorem near_mark_tile (v : Tile M) (l : List ℤ) (c : ℤ) (i : Fin 2) :
    Near 2 (pathEnd v l) (lastSide v (l ++ List.replicate i c) c).1 := by
  rw [lastSide, pathEnd_append]
  fin_cases i
  · exact near_sideAt (by decide) (pathEnd v l) (c : ZMod 4)
  · exact near_add (near_step _ (c : ZMod 4)) (near_sideAt le_rfl _ (c : ZMod 4))

/-- A single bank crossing and endpoint test suffice for both choices of marked step.
The one directional test excludes the intervening corner from the incoming prefix. -/
theorem Polygon.leaves_of_exit (h : D.Polygon lam r P a A B) (h₀ : 0 < lam)
    {b : Bool} (he : D.ExitsBank v l (polygonBank P.vertex a 0 b))
    (hc : D.ProbeClear lam r P (pathEnd v l))
    (hf : step (pathEnd v l) (c : ZMod 4) ∉ pathCorners v l) (i : Fin 2) :
    D.Leaves r v (l ++ List.replicate i c) c (polygonBank P.vertex a 0 b) := by
  have hn := near_step (pathEnd v l) (c : ZMod 4)
  have hv : step (pathEnd v l) (c : ZMod 4) ∈ D.vacant := by
    refine mem_filter.mpr ⟨mem_univ _, fun d ↦ hc.walls _ ?_⟩
    rw [show 4 * r + 3 = 1 + (4 * r + 2) by omega]
    exact near_add hn (near_sideAt (by omega) _ _)
  obtain ⟨head, once, wall, stems⟩ := (he.extend hv i).crossing h.wall_opp (h.bank_wall 0 b)
  have hm := near_mark_tile v l c i
  refine ⟨(h.marks.mark_iff h.wall_opp _).mpr ⟨0, b, rfl⟩, head, once, wall, stems,
    simple_marks i hf, ?_, ?_, ?_⟩
  · rw [h.string]
    apply AvoidSide.zero
    exact fun k hk ↦ missed_marks i (fun hy ↦ hc.routes k hk _ hy hn)
  · intro g hg
    apply hc.walls g
    rw [show 4 * r + 3 = 2 + (4 * r + 1) by omega]
    exact near_add hm hg
  intro w hw hw'
  obtain ⟨j, rfl⟩ := (h.located.point_iff h.string h₀ w).mp hw
  apply hc.points j
  rw [show 4 * r + 3 = 2 + (4 * r + 1) by omega]
  exact near_add hm (near_symm hw')

end Diagram
open Diagram

namespace TorusStencil

/-- The corner between the two new sides is absent from the corresponding prefix. -/
def FreshSteps (t : TorusStencil) : Prop :=
  (∀ e, step (pathEnd t.v t.l) (t.a e : ZMod 4) ∉ pathCorners t.v t.l) ∧
    step (pathEnd t.v t.m) (t.b : ZMod 4) ∉ pathCorners t.v t.m

variable {ι : Type*} [Fintype ι] {t : TorusStencil} {lam : ℝ} {r J : ℕ}
  {P : PolygonRoutes t.M ι} {a : Fin 4 → Fin 4} {A B : ChargeList lam}

/-- Local tests on the two incoming paths. Neither the paths nor the clearances
depend on which of the two new edges receives the mark. -/
structure PrefixExits (t : TorusStencil) (lam : ℝ) (r : ℕ) (P : PolygonRoutes t.M ι)
    (a : Fin 4 → Fin 4) : Prop where
  inside : t.D.ExitsBank t.v t.l (polygonBank P.vertex a 0 false)
  outside : t.D.ExitsBank t.v t.m (polygonBank P.vertex a 0 true)
  first : t.D.ProbeClear lam r P (pathEnd t.v t.l)
  second : t.D.ProbeClear lam r P (pathEnd t.v t.m)
  fresh : t.FreshSteps

namespace PrefixExits

theorem start (z : t.PrefixExits lam r P a) : t.v = P.vertex 0 := z.inside.start

/-- The four left exits required by the lattice drawing. -/
theorem left (z : t.PrefixExits lam r P a) (h : t.D.Polygon lam r P a A B) (h₀ : 0 < lam)
    (e i : Fin 2) :
    t.D.Leaves r t.v (t.l ++ List.replicate i (t.a e)) (t.a e) (polygonBank P.vertex a 0 false) :=
  h.leaves_of_exit h₀ z.inside z.first (z.fresh.1 e) i

/-- The two right exits required by the lattice drawing. -/
theorem right (z : t.PrefixExits lam r P a) (h : t.D.Polygon lam r P a A B) (h₀ : 0 < lam)
    (i : Fin 2) :
    t.D.Leaves r t.v (t.m ++ List.replicate i t.b) t.b (polygonBank P.vertex a 0 true) :=
  h.leaves_of_exit h₀ z.outside z.second z.fresh.2 i

/-- With separation of the two paths, the same witnesses supply the geometry and
movable sources of the actual initial boxes for every choice of baseline labels. -/
theorem geometry_sources (z : t.PrefixExits lam r P a) (h : t.D.Polygon lam r P a A B)
    (h₀ : 0 < lam) (h₁ : lam ≤ Real.pi / 3) (hJ : A.entries.card + B.entries.card ≤ J)
    (ha : ∀ e i j : Fin 2, Apart r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
      (t.m ++ List.replicate j t.b) t.b) :
    Geometry lam J r t.D t.v t.l t.m t.a t.b (polygonBank P.vertex a 0 false)
      (polygonBank P.vertex a 0 true) ∧
    ∀ G T R, (t.initial lam G T R).boxes.HasSources := by
  have hl := z.left h h₀
  have hr := z.right h h₀
  refine ⟨?_, fun G T R ↦ t.initial_sources lam G T R h.source hl hr ha⟩
  rw [z.start] at hl hr ha ⊢
  exact h.geometry h₀ h₁ hl hr ha hJ

end PrefixExits
end TorusStencil

namespace PlaneTrace

/-- The lifted corners in traversal order, including both endpoints. -/
def walkCorners : ℤ × ℤ → List ℤ → List (ℤ × ℤ)
  | x, [] => [x]
  | x, d :: l => x :: walkCorners (x + dir (d : ZMod 4)) l

private theorem project_step (M : ℕ) (x : ℤ × ℤ) (d : Fin 4) :
    tile M (x + dir d) = step (tile M x) d := by
  simp [tile, step, move]

theorem project_walkCorners (M : ℕ) (x : ℤ × ℤ) (l : List ℤ) :
    (walkCorners x l).map (tile M) = pathCorners (tile M x) l := by
  induction l generalizing x with
  | nil => rfl
  | cons d l ih =>
    rw [walkCorners, List.map_cons, ih, project_step M x (d : ZMod 4)]
    rfl

variable {x : ℤ × ℤ} {l : List ℤ} {N M : ℕ} {d : Fin 4}

/-- For the inward or outward bank, turn one quarter clockwise from the backward
wall direction. Vacancy is tested on the projection of the lifted tail. -/
theorem exitsBank_of_normal [NeZero M] {D : Diagram M} {c : ℤ}
    (hd : (c : ZMod 4) = (d + 3 : Fin 4))
    (hv : ∀ y ∈ walkCorners (x + dir (c : ZMod 4)) l, tile M y ∈ D.vacant) :
    D.ExitsBank (tile M x) (c :: l) (sideAt (tile M x) d) := by
  refine ⟨c, l, rfl, ?_, ?_⟩
  · have h : ∀ u : Tile M, sideAt u (d + 3) = stem (sideAt u d) := by
      rintro ⟨u, v⟩
      fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
        simp [stem, along, sideAt, dir, move, sub_eq_add_neg]
    exact (congrArg (sideAt (tile M x)) hd).trans (h _)
  have e := project_walkCorners M (x + dir (c : ZMod 4)) l
  rw [project_step M x (c : ZMod 4)] at e
  change ∀ y ∈ pathCorners (step (tile M x) (c : ZMod 4)) l, y ∈ D.vacant
  rw [← e]
  intro y hy
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
  exact hv w hw

private theorem in_box (hx : x ∈ box N) (d : Fin 4) : x + dir d ∈ box (N + 1) := by
  simp only [box, mem_product, mem_Icc] at hx
  fin_cases d <;> simp [box, dir] <;> omega

private theorem walk_bounds (hx : x ∈ box N) (l : List ℤ) :
    endpoint x l ∈ box (N + l.length) ∧ ∀ y ∈ walkCorners x l, y ∈ box (N + l.length) := by
  induction l generalizing N x with
  | nil => exact ⟨hx, by simpa [walkCorners] using hx⟩
  | cons d l ih =>
    obtain ⟨he, hc⟩ := ih (in_box hx (d : ZMod 4))
    rw [List.length_cons, show N + (l.length + 1) = N + 1 + l.length by omega]
    refine ⟨he, fun y hy ↦ ?_⟩
    rw [walkCorners, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp only [box, mem_product, mem_Icc] at hx ⊢
      omega
    · exact hc y hy

/-- At a fixed mesh it suffices to test the next corner in the plane, with one
period bound depending only on the starting box and the prefix length. -/
theorem project_fresh (hx : x ∈ box N) (hM : 2 * (N + l.length + 1) < M)
    (hf : endpoint x l + dir d ∉ walkCorners x l) :
    step (pathEnd (tile M x) l) d ∉ pathCorners (tile M x) l := by
  rw [← project_walkCorners, ← tile_endpoint, ← project_step]
  intro h
  obtain ⟨y, hy, ey⟩ := List.mem_map.mp h
  obtain ⟨he, hc⟩ := walk_bounds hx l
  have hb : y ∈ box (N + l.length + 1) := by
    have hh := hc y hy
    simp only [box, mem_product, mem_Icc] at hh ⊢
    omega
  have eq := tile_injOn hM hb (in_box he d) ey
  exact hf (eq ▸ hy)

/-- The same three planar corner tests work along any sequence of growing tori. -/
theorem Routes.Projects.freshSteps {q : Routes} {seq : ℕ → TorusStencil} (h : q.Projects seq)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    (hl : ∀ e, endpoint q.x q.l + dir (q.a e : ZMod 4) ∉ walkCorners q.x q.l)
    (hr : endpoint q.x q.m + dir (q.b : ZMod 4) ∉ walkCorners q.x q.m) :
    ∀ᶠ k in atTop, (seq k).FreshSteps := by
  let N := q.x.1.natAbs + q.x.2.natAbs
  have hx : q.x ∈ box N := by
    simp only [box, mem_product, mem_Icc, N]
    omega
  filter_upwards [h, hM.eventually (eventually_gt_atTop (2 * (N + q.l.length + 1))),
    hM.eventually (eventually_gt_atTop (2 * (N + q.m.length + 1)))] with k hk hk₁ hk₂
  obtain ⟨hv, el, em, ea, eb⟩ := hk
  rw [TorusStencil.FreshSteps, hv, el, em, ea, eb]
  exact ⟨fun e ↦ project_fresh hx hk₁ (hl e), project_fresh hx hk₂ hr⟩

end PlaneTrace
end StatMech.Tiles
