module

public import StatMech.FK.Tiles.PhysicalTree

/-!
# Counts of local factors on the physical tree

A box product has fixed marked banks. The distant points are indexed by the
point occurrences of its common record. Both counts grow by at most a factor
two at each cut. The slit census counts tips separately, with two per slit.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles
open Diagram

namespace Diagram

variable {M r n d : ℕ} [NeZero M] {E D : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ}
  {xs ys : List (FeatureLog M)}

/-- Count points by their occurrences, including when different prices coincide. -/
theorem CopyRecord.point_slots (z : CopyRecord E D G T F xs) :
    #{v | D.Point v} + z.tips.length + z.fragments.length = xs.length := by
  have hp : z.points.length = #{v | D.Point v} := by simpa using z.sites.length_eq
  rw [z.labels.length_eq]
  simp only [List.length_append, List.length_map, hp]

/-- Each slit accounts for three entries of the log and exactly two physical tips. -/
theorem CopyRecord.Census.site_slots {z : CopyRecord E D G T F xs}
    {R : Finset (WallInterval M)} {A : WallInterval M → SlitCopy M} (c : z.Census r R A) :
    D.sites.card + 3 * R.card = #{f | D.Mark f} + xs.length ∧ D.tipEnds.card = 2 * R.card := by
  obtain ⟨ht, hf⟩ := c.separated.counts c.wall
  refine ⟨?_, ht⟩
  rw [Diagram.sites, card_disjSum, ← z.point_slots, c.counts.1, c.counts.2, ht, hf]
  change #{f | D.Mark f} + #{v | D.Point v} + 3 * R.card = _
  omega

namespace BoxFrame

variable {p q : BoxFrame M} {a : AxisInventory M} {s : Seam M} {ds : List (Seam M × Bool)}

/-- The number of marked banks at the default assignment of the product. -/
def bankCount (p : BoxFrame M) : ℕ := #{f | (p.boxes.diagram 0).Mark f}

/-- Every term has the same marked banks, including terms with zero coefficient. -/
theorem bankCount_eq {b : ℂ × Diagram M} (hb : b ∈ p.terms) :
    #{f | b.2.Mark f} = p.bankCount := by
  obtain ⟨hw, _, hh⟩ := p.fixed_of_mem hb
  unfold bankCount Mark
  rw [hw, hh]

private theorem axis_banks {L R : Comb M} (step : Axis r p.terms L R)
    (reg : ∀ b ∈ p.terms, b.2.Regular r) {x y : ℂ × Diagram M} (hx : x ∈ L) (hy : y ∈ R) :
    #{f | x.2.Mark f} + #{f | y.2.Mark f} = 2 * p.bankCount := by
  have u : Uniform 0 r (fun _ ↦ 1) (fun _ ↦ 0) p.terms p.bankCount p.bankCount := by
    intro b hb
    refine ⟨⟨reg b hb, p.norm_le_one b hb⟩, ?_, ?_⟩ <;> simp [total, bankCount_eq hb]
  cases step with
  | cut axis k perm clear left right =>
    obtain ⟨v, w, sum, hl, hr⟩ := u.cut perm p.terms_ne_nil clear left right
    rw [← (hl x hx).2.1, ← (hr y hy).2.1, ← two_mul] at sum
    simp only [total, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero] at sum
    exact_mod_cast sum

/-- The mean bank count is unchanged by a clear cut. -/
theorem Clear.bankCount_add (hc : p.Clear r s) (reg : ∀ b ∈ p.terms, b.2.Regular r) :
    (p.child s false).bankCount + (p.child s true).bankCount = 2 * p.bankCount := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (p.child s false).terms_ne_nil
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (p.child s true).terms_ne_nil
  rw [← bankCount_eq hx, ← bankCount_eq hy]
  exact axis_banks hc.axis reg hx hy

/-- The point slots and marked banks of either axis child grow at most twofold. -/
theorem AxisInventory.Realized.child_sites (root : a.Realized E G T F r p)
    (hc : p.Clear r s) (b : Bool) :
    (p.child s b).bankCount + (a.child (s, b)).points.length ≤
      (p.bankCount + a.points.length) * 2 := by
  have marks : (p.child s b).bankCount ≤ p.bankCount * 2 := by
    have both := hc.bankCount_add root.regular
    cases b <;> omega
  rw [add_mul]
  refine Nat.add_le_add marks ?_
  simp only [AxisInventory.child, FeatureCopy.doubled, List.length_append, List.length_map, mul_two]
  exact Nat.add_le_add List.filter_sublist.length_le List.filter_sublist.length_le

/-- The same estimate at the end of any clear axis path. -/
theorem AxisInventory.Realized.follow_sites (root : a.Realized E G T F r p)
    (hc : p.ClearAlong r ds) :
    (p.follow ds).bankCount + (a.follow ds).points.length ≤
      (p.bankCount + a.points.length) * 2 ^ ds.length := by
  induction ds using List.reverseRecOn with
  | nil => simp [BoxFrame.follow, AxisInventory.follow]
  | append_singleton ds c ih =>
    have pre := List.prefix_append ds [c]
    have prior := root.follow_prefix hc pre
    have step := prior.child_sites (hc (List.prefix_refl _)) c.2
    rw [BoxFrame.follow_append, AxisInventory.follow_append, List.length_append,
      List.length_singleton, pow_succ, ← mul_assoc]
    exact step.trans (Nat.mul_le_mul_right _ (ih fun _ _ h ↦ hc (h.trans pre)))

end BoxFrame

/-- The two norm children together contain twice as many sites as their parent,
counting opposite banks separately. -/
theorem Mirrored.sites_add {lam : ℝ} {L R : Diagram M} (h : Mirrored lam D L R) :
    L.sites.card + R.sites.card = 2 * D.sites.card := by
  obtain ⟨u, v, d, l, r⟩ := h.banks
  obtain ⟨a, b, d', l', r'⟩ := h.points
  have points (P : Diagram M) : #{v | P.Point v} = P.charges.card :=
    (Multiset.card_map _ _).symm
  simp only [sites, card_disjSum, ← card_marks (lam := lam), points, d, l, r, d', l', r',
    Multiset.card_add, Multiset.card_map]
  omega

namespace BoxFrame

variable {p q : BoxFrame M} {a : AxisInventory M} {ds : List (Seam M × Bool)}

/-- Transport the site bound through all physical diagonal products. -/
theorem BandPath.sites_le (path : BandPath n r p xs d q ys) {K : ℕ}
    (root : ∀ b ∈ p.terms, b.2.sites.card ≤ K) :
    ∀ b ∈ q.terms, b.2.sites.card ≤ K * 2 ^ d := by
  induction path with
  | refl => simpa using root
  | @step d p xs P t lo hi prev m h side ih =>
    have step := (m.placedBand h).wallBand 0
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ p.terms_ne_nil
    have bound := ih x hx
    rw [pow_succ, ← mul_assoc]
    cases side
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ step.left
      intro b hb
      have both := (step.mirror x hx y hy b hb).sites_add
      omega
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ step.right
    intro b hb
    have both := (step.mirror x hx b hb y hy).sites_add
    omega

/-- All the sites after axis folds and diagonal products are bounded by the original
bank and point counts times two to the total depth. -/
theorem AxisInventory.Realized.sites_le (root : a.Realized E G T F r p)
    (hc : p.ClearAlong r ds) (path : BandPath n r (p.follow ds) (a.follow ds).logs d q ys)
    {k : ℕ} (depth : ds.length + d ≤ k) :
    ∀ b ∈ q.terms, b.2.sites.card ≤ (p.bankCount + a.points.length) * 2 ^ k := by
  have start : ∀ b ∈ (p.follow ds).terms,
      b.2.sites.card ≤ (p.bankCount + a.points.length) * 2 ^ ds.length := by
    intro b hb
    rw [sites, card_disjSum, bankCount_eq hb, ← ((root.follow hc).counts hb).1]
    exact root.follow_sites hc
  intro b hb
  refine (path.sites_le start b hb).trans ?_
  rw [mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) depth)

end BoxFrame
end Diagram

namespace AngularFamily.Schedule
open Diagram.BoxFrame Diagram.Inventory

variable {J α : Type} {h d M n r e : ℕ} {S : Schedule J α h d} {p : Address J α h d}
  {x : J → ℤ} {U : Projected}

/-- The same census that carries the prices gives exact counts for the live frame.
The site bound uses the number of original points, even when most labels are wall costs. -/
theorem Entries.site_census [NeZero M] {B : BoxFrame M} {a : AxisInventory M}
    (z : S.Entries B x a n r) (fine : S.Fine n r)
    {E : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ} (root : a.Realized E G T F r B)
    (clear : ∀ b, S.family.AxisReach (entry b) → B.ClearAlong r (route x b))
    (live : S.family.Live p e U) :
    ∃ (R : Finset (WallInterval M)) (A : WallInterval M → SlitCopy M)
      (w : SharedCopies E G T F (S.frame B x a n p).terms (S.labels x a n p)),
      R.card ≤ a.slits.card * 2 ^ (h + d) ∧
      ∀ q, ∀ hq : q ∈ (S.frame B x a n p).terms,
        q.2.Regular r ∧ (w.record q hq).Census r R A ∧
        q.2.sites.card + 3 * R.card = (S.frame B x a n p).bankCount + (S.labels x a n p).length ∧
        q.2.tipEnds.card = 2 * R.card ∧
        q.2.sites.card ≤ (B.bankCount + a.points.length) * 2 ^ (h + d) := by
  obtain ⟨reach, path⟩ := z.path fine live
  obtain ⟨R, A, w, size, census⟩ := z.census fine root clear live
  have len : (route (M := M) x p.1).length ≤ h := by
    simpa only [route, axisCuts, List.length_map, List.length_reverse] using p.1.1.property
  refine ⟨R, A, w, size, ?_⟩
  intro q hq
  obtain ⟨reg, c⟩ := census q hq
  obtain ⟨slots, tips⟩ := c.site_slots
  rw [bankCount_eq hq] at slots
  exact ⟨reg, c, slots, tips, root.sites_le (clear _ reach) path
    (Nat.add_le_add len p.2.property) q hq⟩

open TorusStencil

/-- One bound for the sites plus one and for the tips, fixed before mesh and volume.
`j` bounds the original distant points and `k` the number of original slits. -/
def siteBound (j k h d : ℕ) : ℕ := max ((8 + j) * 2 ^ (h + d) + 1) (2 * k * 2 ^ (h + d))

/-- The two cardinality tests for every live summand, with one bound across all
stencils of the given point and slit budgets and both prescribed depth limits. -/
theorem Entries.site_counts {t : TorusStencil} {lam : ℝ} {j k : ℕ} {f g : Flag t.M}
    {G : ℝ → ℝ} {T F : Flag t.M → ℝ} {R : Finset (WallInterval t.M)}
    (hg : Geometry lam j r t.D t.v t.l t.m t.a t.b f g)
    (hs : WallInterval.Separated r R) (hw : t.D.wall = WallInterval.wall R) (hk : R.card ≤ k)
    (z : S.Entries (t.initial lam G T F) x (initialInventory G T F hg R) n r)
    (fine : S.Fine n r)
    (clear : ∀ b, S.family.AxisReach (entry b) →
      (t.initial lam G T F).ClearAlong r (route x b))
    (live : S.family.Live p e U) :
    ∀ q ∈ (S.frame (t.initial lam G T F) x (initialInventory G T F hg R) n p).terms,
      q.2.sites.card + 1 ≤ siteBound j k h d ∧ q.2.tipEnds.card ≤ siteBound j k h d := by
  have root := initial_realized hg G T F hs hw
  obtain ⟨Q, _, _, size, count⟩ := z.site_census fine root clear live
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (t.initial lam G T F).terms_ne_nil
  obtain ⟨_, wall, high, _⟩ := initial_preserves hg G T F b hb
  have banks : (t.initial lam G T F).bankCount = 8 := by
    rw [← bankCount_eq hb]
    unfold Mark
    rw [wall, high]
    exact hg.marks
  have points : (initialInventory G T F hg R).points.length ≤ j := by
    simpa only [initialInventory, initialCopies, CopyRecord.initial, List.length_map,
      length_toList] using hg.points
  intro q hq
  obtain ⟨_, _, _, tips, sites⟩ := count q hq
  rw [banks] at sites
  rw [tips, siteBound, mul_assoc 2 k]
  refine ⟨le_max_of_le_left (Nat.succ_le_succ (sites.trans ?_)), le_max_of_le_right ?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_left points _)
  exact Nat.mul_le_mul_left 2 (size.trans (Nat.mul_le_mul_right _ hk))

end AngularFamily.Schedule

end StatMech.Tiles
