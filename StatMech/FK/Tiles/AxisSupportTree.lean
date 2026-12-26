module

public import StatMech.FK.Tiles.PivotSources
public import StatMech.FK.Tiles.RootBoxes

/-!
# Support and movable sources along physical axis folds

At depth `d` each term needs at most `J * 2 ^ d` support squares of the original radius.
Clearance is tested on the frame reached by each prefix, before choosing a side. This also
controls the discarded child. The menu and its terminal folds use one chronological path.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
open Diagram Filter

namespace Diagram.BoxFrame

variable {M r R J : ℕ} {p : BoxFrame M} {cs ds xs : List (Seam M × Bool)}
  {c : Seam M × Bool} {empty : Comb M → Prop}

/-- Each cut is clear on the actual parent obtained by the preceding cuts. -/
def ClearAlong (p : BoxFrame M) (r : ℕ) (ds : List (Seam M × Bool)) : Prop :=
  ∀ ⦃xs c⦄, List.IsPrefix (xs ++ [c]) ds → (p.follow xs).Clear r c.1

theorem ClearAlong.cons (hc : p.Clear r c.1) (ht : (p.child c.1 c.2).ClearAlong r ds) :
    p.ClearAlong r (c :: ds) := by
  rintro (_ | ⟨a, xs⟩) b ⟨ys, e⟩
  · obtain ⟨rfl, -⟩ := List.cons.inj e
    exact hc
  obtain ⟨ha, tail⟩ := List.cons.inj e
  subst a
  exact ht (xs := xs) (c := b) ⟨ys, tail⟩

theorem Free.clearAlong (h : p.Free r empty ds) : p.ClearAlong r ds := by
  induction ds generalizing p with
  | nil => rintro xs c ⟨ys, e⟩; simp at e
  | cons c ds ih =>
    obtain ⟨s, b⟩ := c
    exact ClearAlong.cons h.1 (ih h.2.2)

/-- Join the reverse-order row history to the chronological end and column folds. -/
theorem Trace.ClearPast.clearAlong {cut : List Bool → Seam M} {q : List Bool}
    (hc : Trace.ClearPast p r cut q) (ht : (p.node cut q).ClearAlong r cs) :
    p.ClearAlong r (branchCuts cut q ++ cs) := by
  induction q generalizing cs with
  | nil => exact ht
  | cons b q ih =>
    rw [branchCuts, List.append_assoc]
    exact ih hc.1 (ClearAlong.cons hc.2 ht)

/-- Support counts are per summand. Sources are required for every surviving index,
even when several histories have the same destination. -/
structure AxisBounds (p : BoxFrame M) (r R J : ℕ) : Prop where
  support : BoxSupported R J p.terms
  regular : ∀ z ∈ p.terms, z.2.Regular r
  sources : p.boxes.HasSources

namespace AxisBounds

/-- Each surviving history has a genuine source in every term of the physical product. -/
theorem survivor_source (h : (p.follow ds).AxisBounds r R J) (i : p.Copies ds)
    {z : ℂ × Diagram M} (hz : z ∈ (p.follow ds).terms) :
    ∃ f : Flag M, Near 2 (destination i) f.1 ∧ z.2.source f ≠ none := by
  obtain ⟨e, he⟩ := p.trace_follow ds
  obtain ⟨j, rfl⟩ := e.surjective i
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ((p.follow ds).perm.mem_iff.mp hz)
  have hs := h.sources.source j x
  rw [he j] at hs
  exact hs

variable [NeZero M]

/-- Either mirror product at a clear seam preserves the cut scale and the support radius. -/
theorem child {s : Seam M} (h : p.AxisBounds r R J) (hc : p.Clear r s) (b : Bool) :
    (p.child s b).AxisBounds r R (2 * J) := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ h.support.ne
  have he := (h.regular z hz).even
  refine ⟨?_, ?_, h.sources.child he hc.1 b⟩
  · have hs := hc.axis.boxSupported he h.support
    cases b
    · exact hs.1
    · exact hs.2
  intro q hq
  have past : Trace.ClearPast p r (fun _ ↦ s) [b] := ⟨trivial, hc⟩
  exact (Trace.point h.regular past hq).1

/-- The support budget grows only with the number of cuts already taken. -/
theorem follow_prefix (h : p.AxisBounds r R J) (hc : p.ClearAlong r ds)
    (hp : List.IsPrefix xs ds) :
    (p.follow xs).AxisBounds r R (J * 2 ^ xs.length) := by
  induction xs using List.reverseRecOn with
  | nil => simpa [follow] using h
  | append_singleton xs c ih =>
    have prev := ih ((List.prefix_append xs [c]).trans hp)
    rw [follow_append, List.length_append, List.length_singleton, pow_succ, ← mul_assoc,
      mul_comm _ 2]
    exact prev.child (hc hp) c.2

theorem follow (h : p.AxisBounds r R J) (hc : p.ClearAlong r ds) :
    (p.follow ds).AxisBounds r R (J * 2 ^ ds.length) :=
  h.follow_prefix hc ⟨[], List.append_nil _⟩

/-- On the frame used by the terminal readout, both parts of the history count once. -/
theorem node_follow {cut : List Bool → Seam M} {q : List Bool} (h : p.AxisBounds r R J)
    (hc : Trace.ClearPast p r cut q) (hf : (p.node cut q).Free r empty cs) :
    ((p.node cut q).follow cs).AxisBounds r R (J * 2 ^ (q.length + cs.length)) := by
  rw [BoxFrame.node_follow]
  simpa only [List.length_append, length_branchCuts] using h.follow (hc.clearAlong hf.clearAlong)

/-- A fixed depth budget controls all physical prefixes on the path. -/
theorem of_depth {d : ℕ} (h : p.AxisBounds r R J)
    (path : p.ClearAlong r ds ∧ ds.length ≤ d) (hp : List.IsPrefix xs ds) :
    (p.follow xs).AxisBounds r R (J * 2 ^ d) := by
  have hw := h.follow_prefix path.1 hp
  have le := hp.length_le.trans path.2
  exact ⟨hw.support.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)),
    hw.regular, hw.sources⟩

/-- The same estimate applies to the discarded side without a leaf hypothesis. -/
theorem split (h : p.AxisBounds r R J) (hc : p.ClearAlong r ds)
    (hp : List.IsPrefix (xs ++ [c]) ds) (b : Bool) :
    ((p.follow xs).child c.1 b).AxisBounds r R (J * 2 ^ (xs.length + 1)) := by
  rw [pow_succ, ← mul_assoc, mul_comm _ 2]
  exact (h.follow_prefix hc ((List.prefix_append xs [c]).trans hp)).child (hc hp) b

end AxisBounds
end Diagram.BoxFrame

open Diagram.BoxFrame

/-- The actual rounded row cuts followed by the terminal cuts give a clear path with the
fixed design depth. The input on the preliminary menu concerns internal requests only. -/
theorem TorusStencil.Pattern.axisPath {M r n : ℕ} {lam c₀ ε base X : ℝ}
    {T : TorusStencil.Pattern lam c₀} {D : Fold.CellChart ℕ} {a : ProbePair}
    {p : BoxFrame M} {cut : List Bool → BoxFrame.Seam M} {q : List Bool} {u : List ℕ}
    {cs : List (BoxFrame.Seam M × Bool)} {empty : Comb M → Prop}
    (split : ∀ {h w j}, (h, w, some j) ∈ T.plan.jobs → (p.node cut h).Clear r (cut h))
    (job : (q, u, none) ∈ T.plan.jobs)
    (along : Follows n ε (T.terminal D base a X q u) cs)
    (free : (p.node cut q).Free r empty cs) :
    p.ClearAlong r (branchCuts cut q ++ cs) ∧ (branchCuts cut q ++ cs).length ≤ T.axisDepth := by
  have menu := T.plan.fixed.menu
  rw [T.plan.fixed_spec.2] at menu
  have past : Trace.ClearPast p r cut q :=
    menu.propagate (fun h _ ↦ Trace.ClearPast p r cut h) trivial
      (fun _ _ _ hj hp ↦ ⟨⟨hp, split hj⟩, ⟨hp, split hj⟩⟩) _ job
  refine ⟨past.clearAlong free.clearAlong, ?_⟩
  obtain ⟨d, hd, hlen⟩ := menu.history (q := q) (List.mem_map.mpr ⟨_, job, rfl⟩)
  have hq : q.length ≤ T.plan.fixed.s := by
    simp only [List.reverse_nil, List.nil_append] at hd
    simpa only [← hd, List.length_reverse] using hlen
  rw [List.length_append, length_branchCuts, ← along.length_eq, T.terminal_length]
  refine Nat.add_le_add hq ?_
  apply Nat.add_le_add_left
  cases T.winner u
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- On the labeled eight-term stencil, the original geometry supplies regularity and
movable sources independently of the values of all three price functions. -/
theorem TorusStencil.initial_axisBounds {t : TorusStencil} {lam : ℝ} {r R J N : ℕ}
    {f g : Flag t.M} {G : ℝ → ℝ} {T F : Flag t.M → ℝ}
    (hg : Geometry lam N r t.D t.v t.l t.m t.a t.b f g)
    (hs : BoxSupported R J (t.initial lam G T F).terms) :
    (t.initial lam G T F).AxisBounds r R J :=
  ⟨hs, fun _ hz ↦ (Trace.stencil_support (hg.retag (FeatureLog.tags (t.D.featureLogs G T F))) hz).1,
    t.initial_sources lam G T F hg.source hg.left hg.right hg.apart⟩

namespace PlaneTrace

/-- For bounded projected routes on a fixed mesh, one square per term suffices for the
actual labeled root on all sufficiently large tori with the indicated polygon and exits. -/
theorem Routes.Projects.initial_axisBounds {q : Routes} {seq : ℕ → TorusStencil}
    {F : Finset Port} {A n r : ℕ} {α lam : ℝ} {u v : ChargeList lam} (h : q.Projects seq)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    (hd : FixedData (fun k ↦ (seq k).D) F)
    (hf : ∀ p ∈ F, p.1 ∈ box (A * n)) (hx : q.x ∈ box (A * n))
    (hl : q.l.length ≤ A * n) (hm : q.m.length ≤ A * n)
    (hα : 0 < α) (hn : 0 < n) (hr : α * n ≤ r) (h₀ : 0 < lam) (h₁ : lam ≤ Real.pi / 3)
    (poly : ∀ᶠ k in atTop, let t := seq k
      ∃ (j : ℕ) (P : PolygonRoutes t.M (Fin j)) (a : Fin 4 → Fin 4),
        t.D.Polygon lam r P a u v ∧ t.v = P.vertex 0 ∧
        (∀ e i : Fin 2, t.D.Leaves r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
          (polygonBank P.vertex a 0 false)) ∧
        (∀ i : Fin 2, t.D.Leaves r t.v (t.m ++ List.replicate i t.b) t.b
          (polygonBank P.vertex a 0 true)) ∧
        ∀ e i j : Fin 2, Apart r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
          (t.m ++ List.replicate j t.b) t.b) :
    ∀ᶠ k in atTop, ∀ (B : FeatureCosts) (T R : Flag (seq k).M → ℝ),
      ((seq k).initial lam (B.G lam n) T R).AxisBounds r (rootWidth A α * r) 1 := by
  filter_upwards [h.initial_boxSupported hM hd hf hx hl hm hα hn hr lam, poly] with k hs hp B T R
  obtain ⟨j, P, a, polygon, start, left, right, apart⟩ := hp
  rw [start] at left right apart
  have hg := polygon.geometry h₀ h₁ left right apart le_rfl
  rw [← start] at hg
  exact TorusStencil.initial_axisBounds hg (hs B T R)

end PlaneTrace
end StatMech.Tiles
