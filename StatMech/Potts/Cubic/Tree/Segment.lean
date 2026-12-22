module

public import StatMech.Potts.Cubic.Tree.Metric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Shortest open paths between spheres

A segment starts at a site and stops at the first visit to a given distance from it, along a
path that is shortest in the open graph between any two of its sites. It contains a shorter
segment from each of its ends.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Tree

variable {d N : ℕ} {A : Finset (Fin d × Torus d N)} {γ : ℕ → Torus d N} {m r : ℕ}

def graph (A : Finset (Fin d × Torus d N)) : SimpleGraph (Torus d N) :=
  SimpleGraph.fromRel (OpenAdj A)

theorem graph_adj {x y : Torus d N} : (graph A).Adj x y ↔ x ≠ y ∧ OpenAdj A x y := by
  rw [graph, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id adj_symm, .inl⟩

theorem linked_iff {x y : Torus d N} :
    (torusNet d N).Linked A x y ↔ (graph A).Reachable x y := by
  constructor
  · intro h
    have := (torusNet d N).eq_of_compatible A (σ := (graph A).connectedComponentMk)
      (fun e he ↦ ?_) h
    · exact SimpleGraph.ConnectedComponent.exact this
    refine SimpleGraph.ConnectedComponent.sound ?_
    by_cases hxy : (torusNet d N).src e = (torusNet d N).dst e
    · rw [hxy]
    · exact (graph_adj.mpr ⟨hxy, e.1, .inl ⟨he, rfl⟩⟩).reachable
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih =>
      refine Eq.trans ?_ ih
      obtain ⟨i, h | h⟩ := (graph_adj.mp h).2
      · rw [h.2]
        exact (torusNet d N).edge_linked A h.1
      · rw [h.2]
        exact ((torusNet d N).edge_linked A h.1).symm

/-- The first `m` steps are open, and no two of the sites have a shorter open connection. -/
structure Geodesic (A : Finset (Fin d × Torus d N)) (γ : ℕ → Torus d N) (m : ℕ) : Prop where
  root : (torusNet d N).Linked A 0 (γ 0)
  step : ∀ i < m, OpenAdj A (γ i) (γ (i + 1))
  short : ∀ i j, i ≤ j → j ≤ m → ∀ w : (graph A).Walk (γ i) (γ j), j - i ≤ w.length

namespace Geodesic

theorem linked (h : Geodesic A γ m) {i : ℕ} (hi : i ≤ m) :
    (torusNet d N).Linked A 0 (γ i) := by
  induction i with
  | zero => exact h.root
  | succ i ih =>
    refine (ih (by omega)).trans ?_
    obtain ⟨j, hj | hj⟩ := h.step i (by omega)
    · rw [hj.2]
      exact (torusNet d N).edge_linked A hj.1
    · rw [hj.2]
      exact ((torusNet d N).edge_linked A hj.1).symm

theorem take (h : Geodesic A γ m) {m' : ℕ} (hm : m' ≤ m) : Geodesic A γ m' :=
  ⟨h.root, fun i hi ↦ h.step i (by omega), fun i j hij hj ↦ h.short i j hij (by omega)⟩

theorem reverse (h : Geodesic A γ m) : Geodesic A (fun i ↦ γ (m - i)) m := by
  refine ⟨h.linked (by omega), fun i hi ↦ ?_, fun i j hij hj w ↦ ?_⟩
  · have := adj_symm (h.step (m - (i + 1)) (by omega))
    rwa [show m - (i + 1) + 1 = m - i by omega] at this
  · have := h.short (m - j) (m - i) (by omega) (by omega) w.reverse
    rw [SimpleGraph.Walk.length_reverse] at this
    omega

theorem inj (h : Geodesic A γ m) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (e : γ i = γ j) :
    i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi e.symm (by omega)).symm
  have := h.short i j hij hj (SimpleGraph.Walk.nil.copy rfl e)
  simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil] at this
  omega

theorem no_chord (h : Geodesic A γ m) {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ m) :
    ¬OpenAdj A (γ i) (γ j) := by
  intro e
  have hne : γ i ≠ γ j := fun e ↦ by
    have := h.inj (by omega) hj e
    omega
  have := h.short i j (by omega) hj (graph_adj.mpr ⟨hne, e⟩).toWalk
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

theorem detour (h : Geodesic A γ m) (hN : 4 ≤ N) {i j : ℕ} (hij : i < j) (hj : j ≤ m)
    {w : Torus d N} (hi : OpenAdj A w (γ i)) (hw : OpenAdj A w (γ j)) : j = i + 2 := by
  have a := graph_adj.mpr ⟨adj_ne hN (adj_symm hi), adj_symm hi⟩
  have b := graph_adj.mpr ⟨adj_ne hN hw, hw⟩
  have := h.short i j hij.le hj (.cons a (.cons b .nil))
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  by_contra hne
  obtain rfl : j = i + 1 := by omega
  exact no_triangle hN (adj_symm hi) hw (h.step i (by omega))

theorem turn (h : Geodesic A γ m) {i : ℕ} (hi : i + 2 ≤ m) : γ (i + 2) ≠ γ i := fun e ↦ by
  have := h.inj hi (by omega) e
  omega

end Geodesic

/-- A geodesic stopped at its first visit to distance `r` from its start. -/
structure Segment (A : Finset (Fin d × Torus d N)) (γ : ℕ → Torus d N) (m r : ℕ) : Prop
    extends Geodesic A γ m where
  below : ∀ i < m, torusDist (γ 0) (γ i) < r
  hit : r ≤ torusDist (γ 0) (γ m)

variable [NeZero N]

namespace Segment

theorem dist_le (h : Segment A γ m r) {i : ℕ} (hi : i ≤ m) : torusDist (γ 0) (γ i) ≤ r := by
  rcases hi.lt_or_eq with hi | rfl
  · exact (h.below i hi).le
  rcases i with _ | i
  · simp [dist_self]
  have h1 := h.below i (by omega)
  have h2 := dist_adj (h.step i (by omega))
  have h3 := dist_triangle (γ 0) (γ i) (γ (i + 1))
  omega

theorem dist_eq (h : Segment A γ m r) : torusDist (γ 0) (γ m) = r :=
  (h.dist_le le_rfl).antisymm h.hit

end Segment

theorem Geodesic.dist_le (h : Geodesic A γ m) {i : ℕ} (hi : i ≤ m) :
    torusDist (γ 0) (γ i) ≤ i := by
  induction i with
  | zero => simp [dist_self]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := dist_adj (h.step i (by omega))
    have h3 := dist_triangle (γ 0) (γ i) (γ (i + 1))
    omega

omit [NeZero N] in
theorem Geodesic.stop (h : Geodesic A γ m) (hr : r ≤ torusDist (γ 0) (γ m)) :
    ∃ m' ≤ m, Segment A γ m' r := by
  have hex : ∃ i, r ≤ torusDist (γ 0) (γ i) := ⟨m, hr⟩
  have hle := Nat.find_min' hex hr
  exact ⟨Nat.find hex, hle, h.take hle, fun i hi ↦ not_le.mp (Nat.find_min hex hi),
    Nat.find_spec hex⟩

omit [NeZero N] in
/-- A segment contains a shorter segment from each end. -/
theorem Segment.split {R : ℕ} (h : Segment A γ m R) (hr : r ≤ R) :
    (∃ m' ≤ m, Segment A γ m' r) ∧ ∃ m' ≤ m, Segment A (fun i ↦ γ (m - i)) m' r := by
  refine ⟨h.toGeodesic.stop (hr.trans h.hit), h.reverse.stop ?_⟩
  simp only [Nat.sub_zero, Nat.sub_self]
  rw [dist_comm]
  exact hr.trans h.hit

/-- An open connection to distance `r` contains a segment. -/
theorem exists_segment (h : Reaches d N A r) : ∃ γ m, γ 0 = 0 ∧ Segment A γ m r := by
  have hex : ∃ m, ∃ y, ∃ w : (graph A).Walk 0 y, w.length = m ∧ r ≤ torusDist 0 y := by
    obtain ⟨y, hy, hl⟩ := h
    obtain ⟨w⟩ := linked_iff.mp hl
    exact ⟨_, y, w, rfl, hy⟩
  obtain ⟨y, w, hw, hy⟩ := Nat.find_spec hex
  have hmin {z : Torus d N} (v : (graph A).Walk 0 z) (hz : r ≤ torusDist 0 z) :
      w.length ≤ v.length := hw ▸ Nat.find_min' hex ⟨z, v, rfl, hz⟩
  have h0 := w.getVert_zero
  have h1 := w.getVert_length
  refine ⟨w.getVert, w.length, h0, ⟨?_, fun i hi ↦ ?_, fun i j hij hj v ↦ ?_⟩, fun i hi ↦ ?_, ?_⟩
  · rw [h0]
    exact rfl
  · exact (graph_adj.mp (w.adj_getVert_succ hi)).2
  · have := hmin (((w.take i).append v).append (w.drop j)) hy
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at this
    omega
  · rw [h0]
    by_contra hc
    have := hmin (w.take i) (not_lt.mp hc)
    rw [SimpleGraph.Walk.take_length] at this
    omega
  · rwa [h0, h1]

end StatMech.Cubic.Tree
