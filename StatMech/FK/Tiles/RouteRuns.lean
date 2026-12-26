module

public import StatMech.FK.Tiles.StringLines
public import StatMech.FK.Tiles.UniformReduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Straight strings and the root seam budget

For a fixed axis, a straight run can block only the vertex line through its start.
Take the union over the exterior routes and the two common prefixes. The six possible
marked prefixes add at most two more lines, one through each probe, for all eight terms
together. The bound is independent of the lengths of the runs and the torus period.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles
namespace Diagram

variable {M : ℕ} {a : Bool} {f : Flag M} {v : Tile M} {l m : List ℤ}

open Seam

/-- A path made from at most `k` straight runs. Each block gives its length and direction. -/
def RunBound (l : List ℤ) (k : ℕ) : Prop :=
  ∃ blocks : List (ℕ × ℤ), blocks.length ≤ k ∧
    blocks.flatMap (fun p ↦ List.replicate p.1 p.2) = l

theorem RunBound.replicate (n : ℕ) (d : ℤ) : RunBound (List.replicate n d) 1 :=
  ⟨[(n, d)], le_rfl, by simp⟩

theorem RunBound.append {k j : ℕ} (hl : RunBound l k) (hm : RunBound m j) :
    RunBound (l ++ m) (k + j) := by
  obtain ⟨s, hs, rfl⟩ := hl
  obtain ⟨t, ht, rfl⟩ := hm
  exact ⟨s ++ t, by rw [List.length_append]; exact Nat.add_le_add hs ht, List.flatMap_append⟩

private theorem parallel_opp (h : normal a (dir f.2) ≠ 0) :
    normal a (dir (opp f).2) ≠ 0 := by
  obtain ⟨t, b⟩ := f
  cases a <;> fin_cases b <;> simp [opp, normal, dir] at h ⊢

private theorem line_step (a : Bool) (v : Tile M) (d : Fin 4)
    (h : normal a (dir (sideAt v d).2) ≠ 0) :
    normal a (dir d) = 0 ∧ line a (sideAt v d) = normal a v := by
  cases a <;> fin_cases d <;> simp [normal, dir, sideAt, line] at h ⊢

private theorem line_run {n : ℕ} {d : ℤ} (h : normal a (dir f.2) ≠ 0)
    (hf : f ∈ sides v (List.replicate n d)) :
    normal a (dir (d : ZMod 4)) = 0 ∧ line a f = normal a v := by
  induction n generalizing v with
  | zero => simp [sides] at hf
  | succ n ih =>
    rw [List.replicate_succ, sides, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact line_step a v _ h
    obtain ⟨hd, he⟩ := ih hf
    refine ⟨hd, he.trans ?_⟩
    change normal a (step v (d : ZMod 4)) = normal a v
    cases a <;> simp [normal, step, move] at hd ⊢ <;> simp [hd]

/-- The coordinate is the same from either tile adjacent to a side of the run. -/
theorem line_of_mem_replicate {n : ℕ} {d : ℤ} (h : normal a (dir f.2) ≠ 0)
    (hf : f ∈ sides v (List.replicate n d) ∨ opp f ∈ sides v (List.replicate n d)) :
    line a f = normal a v := by
  rcases hf with hf | hf
  · exact (line_run h hf).2
  exact (line_opp a f).symm.trans (line_run (parallel_opp h) hf).2

/-- Parallel lines occupied by a path, before any cancellation of opposite traversals. -/
def pathLines (a : Bool) (v : Tile M) (l : List ℤ) : Finset (ZMod M) :=
  ((sides v l).toFinset.filter fun f ↦ normal a (dir f.2) ≠ 0).image (line a)

theorem pathLines_replicate (a : Bool) (v : Tile M) (n : ℕ) (d : ℤ) :
    pathLines a v (List.replicate n d) ⊆ {normal a v} := by
  intro z hz
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hz
  obtain ⟨hf, h⟩ := mem_filter.mp hf
  exact mem_singleton.mpr (line_of_mem_replicate h (.inl (List.mem_toFinset.mp hf)))

theorem sides_append (v : Tile M) (l m : List ℤ) :
    sides v (l ++ m) = sides v l ++ sides (pathEnd v l) m := by
  induction l generalizing v with
  | nil => rfl
  | cons d l ih => exact congrArg (sideAt v (d : ZMod 4) :: ·) (ih (pathEnd v [d]))

theorem pathLines_append (a : Bool) (v : Tile M) (l m : List ℤ) :
    pathLines a v (l ++ m) = pathLines a v l ∪ pathLines a (pathEnd v l) m := by
  rw [pathLines, sides_append, List.toFinset_append, filter_union, image_union]
  rfl

/-- All straight extensions of a common prefix can be covered by the same extra line. -/
theorem pathLines_extend (a : Bool) (v : Tile M) (l : List ℤ) (n : ℕ) (d : ℤ) :
    pathLines a v (l ++ List.replicate n d) ⊆
      insert (normal a (pathEnd v l)) (pathLines a v l) := by
  rw [pathLines_append, union_comm, ← singleton_union]
  exact union_subset_union (pathLines_replicate ..) (Subset.refl _)

theorem RunBound.card_pathLines {k : ℕ} (h : RunBound l k) (a : Bool) (v : Tile M) :
    (pathLines a v l).card ≤ k := by
  obtain ⟨s, hs, rfl⟩ := h
  refine le_trans ?_ hs
  clear hs
  induction s generalizing v with
  | nil => simp [pathLines, sides]
  | cons p s ih =>
    rw [List.flatMap_cons, pathLines_append, List.length_cons, Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card (pathLines_replicate ..)).trans_eq (card_singleton _)) (ih _))

theorem line_mem_pathLines {θ : ℝ} (h : normal a (dir f.2) ≠ 0) (hs : pathString θ v l f ≠ 0) :
    line a f ∈ pathLines a v l := by
  by_cases hf : f ∈ sides v l
  · exact mem_image.mpr ⟨_, mem_filter.mpr ⟨List.mem_toFinset.mpr hf, h⟩, rfl⟩
  have ho : opp f ∈ sides v l := by
    by_contra hn
    exact hs (pathString_eq_zero_of_notMem hf hn)
  exact mem_image.mpr ⟨_, mem_filter.mpr ⟨List.mem_toFinset.mpr ho, parallel_opp h⟩, line_opp a f⟩

variable {ι : Type*} [Fintype ι] {R : ι → Route M}

/-- One set of possible line obstructions for all the routes. -/
def routeLines (a : Bool) (R : ι → Route M) : Finset (ZMod M) :=
  univ.biUnion fun i ↦ pathLines a (R i).start (R i).steps

theorem line_mem_routeLines (h : normal a (dir f.2) ≠ 0) (hs : routeString R f ≠ 0) :
    line a f ∈ routeLines a R := by
  by_contra hn
  apply hs
  refine sum_eq_zero fun i hi ↦ ?_
  by_contra hne
  exact hn (mem_biUnion.mpr ⟨i, hi, line_mem_pathLines h hne⟩)

theorem card_routeLines {k : ι → ℕ} (hr : ∀ i, RunBound (R i).steps (k i)) (a : Bool) :
    (routeLines a R).card ≤ ∑ i, k i :=
  card_biUnion_le.trans (sum_le_sum fun i _ ↦ (hr i).card_pathLines a _)

variable [NeZero M] {D : Diagram M}

/-- A single cover of all eight terms, allowing the four left prefixes and both right
prefixes. In particular there is no multiplicity factor for the terms in the difference. -/
theorem stringLines_stencilTerms_subset (hD : D.string = routeString R) (lam : ℝ)
    (v : Tile M) (l m : List ℤ) (u : Fin 2 → ℤ) (w : ℤ) (a : Bool) :
    (D.stencilTerms lam v l m u w).stringLines a ⊆ routeLines a R ∪
      insert (normal a (pathEnd v l)) (pathLines a v l) ∪
      insert (normal a (pathEnd v m)) (pathLines a v m) := by
  intro z hz
  obtain ⟨q, hq, f, hs, hd, rfl⟩ := Comb.mem_stringLines.mp hz
  simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨e, -, i, -, j, -, rfl⟩ := hq
  simp only [mark, hD] at hs
  by_cases hr : routeString R f = 0
  · by_cases hl : pathString (lam + Real.pi) v (l ++ List.replicate i (u e)) f = 0
    · rw [hr, hl, zero_add, zero_add] at hs
      exact mem_union_right _ (pathLines_extend a v m j w (line_mem_pathLines hd hs))
    exact mem_union_left _ (mem_union_right _
      (pathLines_extend a v l i (u e) (line_mem_pathLines hd hl)))
  exact mem_union_left _ (mem_union_left _ (line_mem_routeLines hd hr))

/-- An arbitrary family of exterior routes contributes at most its total number of runs. -/
theorem card_stringLines_stencilTerms {k : ι → ℕ} {L U : ℕ} (hD : D.string = routeString R)
    (hr : ∀ i, RunBound (R i).steps (k i)) (hl : RunBound l L) (hm : RunBound m U)
    (lam : ℝ) (v : Tile M) (u : Fin 2 → ℤ) (w : ℤ) (a : Bool) :
    ((D.stencilTerms lam v l m u w).stringLines a).card ≤ (∑ i, k i) + (L + 1) + (U + 1) := by
  refine (card_le_card (stringLines_stencilTerms_subset hD lam v l m u w a)).trans ?_
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (card_union_le _ _).trans (Nat.add_le_add (card_routeLines hr a)
      ((card_insert_le _ _).trans (Nat.succ_le_succ (hl.card_pathLines a v))))
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (hm.card_pathLines a v))

/-- Count each short route, each distant route and each common prefix once. The extra
two lines cover the final straight extensions in every direction. -/
theorem PolygonRoutes.card_stringLines_stencilTerms {P : PolygonRoutes M ι} {k : ℕ}
    {lam : ℝ} {q : Fin 4 → ℝ} (hD : D.string = routeString (P.routes lam q))
    (hs : ∀ i, RunBound (P.short i) k) (hd : ∀ i, RunBound (P.distant i) k)
    (hl : RunBound l k) (hm : RunBound m k) (v : Tile M) (u : Fin 2 → ℤ) (w : ℤ) (a : Bool) :
    ((D.stencilTerms lam v l m u w).stringLines a).card ≤ (Fintype.card ι + 6) * k + 2 := by
  have hr : ∀ i, RunBound ((P.routes lam q) i).steps k := by
    rintro (i | j)
    · exact hs i
    exact hd j
  refine (Diagram.card_stringLines_stencilTerms (k := fun _ ↦ k) hD hr hl hm
    lam v u w a).trans_eq ?_
  rw [sum_const, card_univ, smul_eq_mul, Fintype.card_sum, Fintype.card_fin]
  ring

end Diagram

open Diagram

/-- The bound for the labeled combination used at the root of the extraction scheme.
Only the sizes of the two fixed charge lists and the number of runs per path occur. -/
theorem TorusStencil.card_stringLines_labeled {t : TorusStencil} {ι : Type*} [Fintype ι]
    {P : PolygonRoutes t.M ι} {k r : ℕ} {lam : ℝ} {b : Fin 4 → Fin 4} {A B : ChargeList lam}
    (hp : t.D.Polygon lam r P b A B) (hs : ∀ i, RunBound (P.short i) k)
    (hd : ∀ i, RunBound (P.distant i) k) (hl : RunBound t.l k) (hm : RunBound t.m k)
    (G : ℝ → ℝ) (T F : Flag t.M → ℝ) (a : Bool) :
    (((t.labeled G T F).D.stencilTerms lam t.v t.l t.m t.a t.b).stringLines a).card ≤
      (A.entries.card + B.entries.card + 6) * k + 2 := by
  have hcard : A.entries.card + B.entries.card = Fintype.card ι := by
    rw [← hp.left, ← hp.right]
    simp only [PolygonRoutes.entries, Multiset.card_map, card_val, ← Bool.not_eq_true]
    rw [card_filter_add_card_filter_not, card_univ]
  rw [hcard]
  exact PolygonRoutes.card_stringLines_stencilTerms (D := (t.labeled G T F).D)
    hp.string hs hd hl hm t.v t.a t.b a

end StatMech.Tiles
