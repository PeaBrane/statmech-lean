module

public import StatMech.FK.Tiles.LatticeRoot
public import StatMech.FK.Tiles.SecondaryGaps
public import StatMech.FK.Tiles.SiteBoxes
import Mathlib.Tactic.Linarith

/-!
# Axis clearance from the support of one assignment

An axis is horizontal when `a = true`, so its normal is the second coordinate. All
levels are in lattice units. A wall or fixed source may be recorded at an incident
vertex. Moving a choice can affect a flag two tiles from its center, hence a point
three tiles away. The same bounds protect switches on both banks of a mark.
String runs along either periodic seam are handled separately by rounding.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
namespace Diagram

variable {M r B R : ℕ} {a : Bool} {c : ℤ} {W P S X : Set ℤ}

namespace Seam

/-- A lift of the normal coordinate into a set of integer levels. -/
def LevelLift (a : Bool) (W : Set ℤ) (u : Tile M) : Prop :=
  ∃ t ∈ W, normal a u = (t : ZMod M)

/-- The full radius-`R` neighborhood fits the chart and misses the seam collar. -/
def LevelGap (r B : ℕ) (c : ℤ) (R : ℕ) (W : Set ℤ) : Prop :=
  ∀ t ∈ W, |t| + R ≤ (B : ℤ) ∧ 4 * (r : ℤ) + 3 + R ≤ |t - c|

/-- Moving the witness by at most `R` tiles spends at most `R` units of normal clearance. -/
theorem LevelGap.near {u v : Tile M} (gap : LevelGap r B c R W)
    (hu : LevelLift a W u) (hv : Near R u v) : Away a c B (4 * r + 3) v := by
  obtain ⟨t, ht, he⟩ := hu
  obtain ⟨b, d, hb, hd, rfl⟩ := hv
  have hn : |normal a (b, d)| ≤ R := by cases a <;> assumption
  obtain ⟨size, far⟩ := gap t ht
  refine ⟨t + normal a (b, d), ?_, (abs_add_le ..).trans (by omega), ?_⟩
  · cases a <;> simp [normal, move] at he ⊢ <;> rw [he]
  have := abs_sub_le t (t + normal a (b, d)) c
  rw [sub_add_cancel_left, abs_neg] at this
  omega

open SecondaryGaps in
/-- A common rounding window for all surviving levels with known preimages in the
original solid or protected set. The history uses `true` for a vertical cut. -/
theorem LevelGap.of_vacant {d n : ℕ} {L : Type*} {I : L → Type*} {C : BranchCuts d I}
    {runs : Finset Run} {A U : Bool → Finset ℝ} {σ ε : ℝ} {q : Fin d → ℝ}
    {z : Fin d → ℤ} {i : Fin d} (h : Vacant runs A U σ ε C q)
    (hn : 0 < n) (mesh : ((4 * r + 2 + R : ℕ) : ℝ) ≤ ε * n)
    (round : ∀ j, |(z j : ℝ) - q j * n| ≤ ε * n)
    (size : ∀ t ∈ W, |t| + R ≤ (B : ℤ))
    (lift : ∀ t ∈ W, ∃ l p, (p ∈ remaining runs U σ ∨ coord (C.vertical i) p ∈ A (C.vertical i)) ∧
      |coord (C.vertical i) p -
        axisProjection ((C.ancestors l i).map fun j ↦ (j.1, (z j.2 : ℝ) / n)) ((t : ℝ) / n)| ≤ ε) :
    LevelGap r B (z i) R W := by
  intro t ht
  obtain ⟨l, p, hp, he⟩ := lift t ht
  have := h.away hn mesh round hp he
  exact ⟨size t ht, by omega⟩

/-- A gap measured against a single real target, allowing a displacement of `ε`
in spatial units. The support and collar radii are still in lattice units. -/
def TargetGap (r B n : ℕ) (x ε : ℝ) (R : ℕ) (W : Set ℤ) : Prop :=
  ∀ t ∈ W, |t| + R ≤ (B : ℤ) ∧ ε + (4 * (r : ℝ) + 3 + R) / n ≤ |(t : ℝ) / n - x|

/-- Every cut in the rounding window works with the same levels and collar. -/
theorem TargetGap.round {n : ℕ} {x ε : ℝ} (h : TargetGap r B n x ε R W)
    (hn : 0 < n) (hc : |(c : ℝ) / n - x| ≤ ε) : LevelGap r B c R W := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  intro t ht
  obtain ⟨size, gap⟩ := h t ht
  have he : (4 * (r : ℝ) + 3 + R) / n ≤ |(t : ℝ) / n - c / n| := by
    linarith only [gap, hc, abs_sub_le ((t : ℝ) / n) (c / n) x]
  rw [← sub_div, abs_div, abs_of_pos pos, div_le_div_iff_of_pos_right pos] at he
  exact ⟨size, by exact_mod_cast he⟩

end Seam

open Seam
namespace BoxFrame

/-- Support of the zero assignment. `W` and `S` locate wall and source vertices, `P`
the distant points and `X` the box centers. A source in a box needs no extra level.
Both sides of a mark are wall flags, including the tile carrying its stem. -/
structure AxisSupport (p : BoxFrame M) (a : Bool) (W P S X : Set ℤ) : Prop where
  walls : ∀ f, (p.boxes.diagram 0).wall f → ∃ u, LevelLift a W u ∧ Near 1 u f.1
  points : ∀ v, (p.boxes.diagram 0).Point v → LevelLift a P v
  sources : ∀ f, (p.boxes.diagram 0).source f ≠ none →
    (∃ u, LevelLift a S u ∧ Near 1 u f.1) ∨ ∃ i, Near 2 (p.boxes.center i) f.1
  centers : ∀ i, LevelLift a X (p.boxes.center i)

variable {p : BoxFrame M} {q : ℂ × Diagram M}

private theorem same_zero (hq : q ∈ p.terms) {f : Flag M}
    (h : ¬∃ i, Near 2 (p.boxes.center i) f.1) : q.2.Same (p.boxes.diagram 0) f := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (p.perm.mem_iff.mp hq)
  exact p.boxes.same x 0 f fun i hi ↦ (h ⟨i, hi⟩).elim

private theorem point_zero (hq : q ∈ p.terms) {v : Tile M} (hv : q.2.Point v)
    (h : ¬∃ i, Near 3 (p.boxes.center i) v) : (p.boxes.diagram 0).Point v := by
  have hs (d) := same_zero hq (f := sideAt v d) fun ⟨i, hi⟩ ↦
    h ⟨i, near_add hi (near_symm (near_sideAt le_rfl v d))⟩
  have eq : q.2.charge v = (p.boxes.diagram 0).charge v :=
    Finset.sum_congr rfl fun d _ ↦ (hs d).string
  refine ⟨eq ▸ hv.1, fun d ↦ ?_⟩
  rw [← (hs d).wall, ← (hs d).source]
  exact hv.2 d

/-- Four tests on integer levels give non-string clearance for the whole frame.
No regularity or clearance at ancestor cuts is required. The room bound reserves
the same collar at the opposite periodic seam. -/
theorem AxisSupport.clearance (h : p.AxisSupport a W P S X)
    (room : (B : ℤ) + |c| + 4 * r + 5 ≤ (M / 2 : ℕ))
    (wall : LevelGap r B c 1 W) (point : LevelGap r B c 0 P)
    (source : LevelGap r B c 1 S) (box : LevelGap r B c 3 X) : p.Clearance r B a c := by
  refine ⟨room, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨t, ht, eq⟩ := h.centers i
    obtain ⟨size, far⟩ := box t ht
    exact ⟨t, eq, by omega, by omega⟩
  · intro q hq f hf
    by_cases hn : ∃ i, Near 2 (p.boxes.center i) f.1
    · obtain ⟨i, b, d, hb, hd, he⟩ := hn
      exact box.near (h.centers i) ⟨b, d, by omega, by omega, he⟩
    have eq := same_zero hq hn
    rw [eq.wall, eq.source] at hf
    rcases hf with hw | hs
    · obtain ⟨u, hu, hf⟩ := h.walls f hw
      exact wall.near hu hf
    obtain ⟨u, hu, hf⟩ := (h.sources f hs).resolve_right hn
    exact source.near hu hf
  · intro q hq v hv
    by_cases hn : ∃ i, Near 3 (p.boxes.center i) v
    · obtain ⟨i, hi⟩ := hn
      exact box.near (h.centers i) hi
    obtain ⟨t, ht, eq⟩ := h.points v (point_zero hq hv hn)
    obtain ⟨size, far⟩ := point t ht
    exact ⟨t, eq, by omega, by omega⟩

/-- The row test used by a frozen menu. One set of levels per type and request
can cover the reference assignments for all rounded histories. In particular this
test does not presuppose that the earlier cuts already avoid string lines. -/
theorem row_clearance {α : Type*} {T : Fold.RowPlan α} {target : List Bool → ℝ}
    {n K : ℕ} {ε : ℝ} (hn : 0 < n) (room : 2 * (B + K + 4 * r + 5) ≤ M)
    (levels : ∀ {h u j}, (h, u, some j) ∈ T.jobs →
      |target h| + ε ≤ (K : ℝ) / n ∧ ∃ W P S X,
        TargetGap r B n (target h) ε 1 W ∧ TargetGap r B n (target h) ε 0 P ∧
        TargetGap r B n (target h) ε 1 S ∧ TargetGap r B n (target h) ε 3 X ∧
        ∀ c, CloseRows T target n ε c → (p.node (rowSeams M c) h).AxisSupport true W P S X) :
    ∀ c, CloseRows T target n ε c → ∀ {h u j}, (h, u, some j) ∈ T.jobs →
      (p.node (rowSeams M c) h).Clearance r B true (c h) := by
  intro c close h u j job
  obtain ⟨bound, W, P, S, X, hw, hp, hs, hx, support⟩ := levels job
  have hc : |(c h : ℝ) / n - target h| ≤ ε := close _ job
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have size : |(c h : ℝ) / n| ≤ (K : ℝ) / n := by
    linarith only [bound, hc, abs_sub_abs_le_abs_sub ((c h : ℝ) / n) (target h)]
  rw [abs_div, abs_of_pos pos, div_le_div_iff_of_pos_right pos] at size
  have : |c h| ≤ (K : ℤ) := by exact_mod_cast size
  exact (support c close).clearance (by omega) (hw.round hn hc) (hp.round hn hc)
    (hs.round hn hc) (hx.round hn hc)

/-- The tile of the stem is that of the second wall flag, whatever the bank. -/
theorem Clearance.mark_stem (h : p.Clearance r B a c) (hq : q ∈ p.terms)
    {f : Flag M} (hf : q.2.Mark f) : Away a c B (4 * r + 3) (stem f).1 :=
  h.flags _ hq (along f 1) (.inl hf.2.1)

variable [NeZero M]

/-- No switch supporting a small arc over a mark or loop around a point is in
the radius-`2r+1` collar of either seam, for either choice of half. -/
theorem Clearance.switches (h : p.Clearance r B a c) (hq : q ∈ p.terms) (hr : q.2.Regular r)
    {s} (hs : s ∈ q.2.sites) {v : Tile M} (hv : v ∈ q.2.siteSupport r s)
    (lower : Bool) {g : Flag M} (hg : OnCut a (key M lower c) g) : ¬Near (2 * r + 1) g.1 v := by
  have hb := hr.collarRegions.contains s hs hv
  have away (u : Tile M) (hu : Away a c B (4 * r + 3) u) (hn : Near (2 * r) u v) :
      ¬Near (2 * r + 1) g.1 v := by
    intro he
    have hm : (B : ℤ) + |c| + (4 * r + 1 : ℕ) + 2 ≤ (M / 2 : ℕ) := by
      have := h.room
      omega
    apply not_near hr.even lower hm hu hg
    simpa only [show 2 * r + 1 + 2 * r = 4 * r + 1 by omega] using near_add he (near_symm hn)
  rcases s with f | w
  · have hf : q.2.Mark f := by simpa [sites] using hs
    exact away _ (h.flags _ hq _ (.inl hf.1)) (near_of_bankBox hb)
  have hw : q.2.Point w := by simpa [sites] using hs
  obtain ⟨i, j, hi, hj, he⟩ := near_of_pointBox hb
  exact away _ (h.points _ hq _ hw) ⟨i, j, by omega, by omega, he⟩

end BoxFrame
end Diagram

open Diagram Diagram.Seam

/-- The labeled stencil needs only the original wall and point supports and the two
prefix ends. Its reference term marks the first prospective step at each end. -/
theorem TorusStencil.initial_axisSupport (t : TorusStencil) (lam : ℝ) (G : ℝ → ℝ)
    (T F : Flag t.M → ℝ) {r : ℕ} {f g : Flag t.M} {a : Bool} {W P X : Set ℤ}
    (reg : t.D.Regular r) (source : ∀ h, t.D.source h = none)
    (left : t.D.Leaves r t.v t.l (t.a 0) f) (right : t.D.Leaves r t.v t.m t.b g)
    (wall : ∀ h, t.D.wall h → ∃ u, LevelLift a W u ∧ Near 1 u h.1)
    (point : ∀ v, t.D.Point v → LevelLift a P v)
    (x : LevelLift a X (pathEnd t.v t.l)) (y : LevelLift a X (pathEnd t.v t.m)) :
    (t.initial lam G T F).AxisSupport a W P ∅ X := by
  have ref : (t.initial lam G T F).boxes.diagram 0 =
      (t.labeled G T F).D.term lam t.v t.l (t.a 0) t.m t.b := by
    change (t.labeled G T F).D.term lam t.v (t.l ++ []) (t.a 0) (t.m ++ []) t.b = _
    rw [List.append_nil, List.append_nil]
  refine ⟨wall, fun v hv ↦ point v ?_, ?_, ?_⟩
  · rw [ref] at hv
    exact (left.term_point (lam := lam) reg source right v).1.mp hv
  · intro h hh
    rw [ref] at hh
    change (t.D.term lam t.v t.l (t.a 0) t.m t.b).source h ≠ none at hh
    have near (v : Tile t.M) (d : Fin 4) (e : h = sideAt v d ∨ h = opp (sideAt v d)) :
        Near 2 v h.1 := by
      rcases e with rfl | rfl
      · exact near_sideAt (by decide) v d
      have hd : ∀ j, |(dir j).1| ≤ 1 ∧ |(dir j).2| ≤ 1 := by decide
      exact near_add (near_sideAt le_rfl v d)
        ⟨_, _, (hd (sideAt v d).2).1, (hd (sideAt v d).2).2, rfl⟩
    right
    simp only [term, mark, source] at hh
    split at hh
    next he => exact ⟨false, near _ _ he⟩
    split at hh
    next he => exact ⟨true, near _ _ he⟩
    exact (hh rfl).elim
  · intro i
    cases i
    · exact y
    · exact x

end StatMech.Tiles
