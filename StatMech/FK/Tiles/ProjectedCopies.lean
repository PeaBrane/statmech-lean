module

public import StatMech.FK.Tiles.Extraction

/-!
# Projection order after diagonal extraction

In §9.1 of *Square-lattice FK interfaces and nested loops*, the two norm diagrams
are obtained by reflecting the exterior halves about the edges of a vacant band.
On the real intercept line, the same spacing and slab radius work at every step.
The relation of the projected data to actual diagrams and the norm estimate are
separate inputs.
-/

@[expose] public section
noncomputable section
open Real
namespace StatMech.Tiles.Diagram.Inventory

/-- Copies carry their intercept `y - x` and insertion type. The protected set can
include solid levels, endpoints, and the intercepts of unselected copies. -/
structure Projected where
  copies : List (ℝ × Bool)
  solid : Set ℝ

namespace Projected

/-- A common gap in projection order and a clear closed slab around every copy. -/
structure Safe (P : Projected) (g : ℝ) : Prop where
  pos : 0 < g
  gap : P.copies.Pairwise fun x y ↦ x.1 + g ≤ y.1
  clear : ∀ x ∈ P.copies, ∀ s ∈ P.solid, g / 4 < |x.1 - s|

variable {P : Projected} {g w q : ℝ} {xs ys : List (ℝ × Bool)} {c : ℝ × Bool}

/-- Order the successful copies without losing multiplicities. The spacing can be
chosen before sorting, for instance from separation of distinct histories. -/
theorem exists_ordered (zs : List (ℝ × Bool)) (S : Set ℝ) (hg : 0 < g)
    (sep : zs.Pairwise fun x y ↦ g ≤ |x.1 - y.1|)
    (clear : ∀ x ∈ zs, ∀ s ∈ S, g / 4 < |x.1 - s|) :
    ∃ P : Projected, P.copies.Perm zs ∧ P.solid = S ∧ P.Safe g := by
  let cmp (x y : ℝ × Bool) := decide (x.1 ≤ y.1)
  have perm := List.mergeSort_perm zs cmp
  have ord : (zs.mergeSort cmp).Pairwise fun x y ↦ x.1 ≤ y.1 := by
    have ht : ∀ a b c, cmp a b → cmp b c → cmp a c := by
      simp only [cmp, decide_eq_true_eq]
      exact fun _ _ _ ↦ le_trans
    have htot : ∀ a b, cmp a b || cmp b a := by
      intro a b
      simpa [cmp] using le_total a.1 b.1
    simpa [cmp] using List.pairwise_mergeSort ht htot zs
  refine ⟨⟨_, S⟩, perm, rfl, hg, ?_, fun x hx ↦ clear x (perm.mem_iff.mp hx)⟩
  apply ord.imp₂ _ (sep.perm perm.symm (by
    intro x y h
    rwa [abs_sub_comm]))
  intro x y hxy h
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  linarith

/-- Copies on the retained side of a mirror at `q`. The lower half uses `true`. -/
def retained (P : Projected) (lo : Bool) (q : ℝ) : List (ℝ × Bool) :=
  P.copies.filter fun x ↦ decide (if lo then x.1 < q else q < x.1)

/-- Reflection reverses the intercept order and preserves the type of insertion. -/
def reflected (q : ℝ) (xs : List (ℝ × Bool)) : List (ℝ × Bool) :=
  xs.reverse.map fun x ↦ (2 * q - x.1, x.2)

/-- The two halves of a norm diagram project to the same exterior part of the parent. -/
def project (lo : Bool) (q s : ℝ) : ℝ :=
  if lo then min s (2 * q - s) else max s (2 * q - s)

/-- Projected norm diagram at one edge of the removed band. -/
def child (P : Projected) (lo : Bool) (q : ℝ) : Projected where
  copies := if lo then P.retained lo q ++ reflected q (P.retained lo q)
    else reflected q (P.retained lo q) ++ P.retained lo q
  solid := {s | project lo q s ∈ P.solid}

private theorem project_dist (lo : Bool) (q x y : ℝ) :
    |project lo q x - project lo q y| ≤ |x - y| := by
  have h : max |x - y| |(2 * q - x) - (2 * q - y)| ≤ |x - y| := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm y x, max_self]
  unfold project
  split
  · exact (abs_min_sub_min_le_max _ _ _ _).trans h
  · exact (abs_max_sub_max_le_max _ _ _ _).trans h

private theorem child_mem {lo : Bool} {x : ℝ × Bool} (h : x ∈ (P.child lo q).copies) :
    (project lo q x.1, x.2) ∈ P.copies := by
  have ret : ∀ y ∈ P.retained lo q, (project lo q y.1, y.2) ∈ P.copies := by
    intro y hy
    obtain ⟨hmem, hq⟩ := List.mem_filter.mp hy
    have he : project lo q y.1 = y.1 := by
      cases lo <;> simp [project] at hq ⊢ <;> linarith
    rwa [he, Prod.mk.eta]
  have mir : ∀ y ∈ reflected q (P.retained lo q), (project lo q y.1, y.2) ∈ P.copies := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have he : project lo q (2 * q - z.1) = project lo q z.1 := by
      simp [project, min_comm, max_comm]
    change (project lo q (2 * q - z.1), z.2) ∈ P.copies
    rw [he]
    exact ret _ (List.mem_reverse.mp hz)
  simp only [child] at h
  split at h
  · exact (List.mem_append.mp h).elim (ret x) (mir x)
  · exact (List.mem_append.mp h).elim (mir x) (ret x)

private theorem gap_reflected
    (h : xs.Pairwise fun x y ↦ x.1 + g ≤ y.1) :
    (reflected q xs).Pairwise fun x y ↦ x.1 + g ≤ y.1 := by
  rw [reflected, List.pairwise_map, List.pairwise_reverse]
  apply h.imp
  intro a b hab
  dsimp
  linarith

private theorem Safe.child (h : P.Safe g) (lo : Bool)
    (away : ∀ x ∈ P.retained lo q, if lo then x.1 + g / 2 ≤ q else q + g / 2 ≤ x.1) :
    (P.child lo q).Safe g := by
  refine ⟨h.pos, ?_, fun x hx s hs ↦ ?_⟩
  · have gap : (P.retained lo q).Pairwise fun x y ↦ x.1 + g ≤ y.1 := h.gap.filter _
    cases lo
    · simp only [Bool.false_eq_true, ite_false] at away
      refine List.pairwise_append.mpr ⟨gap_reflected gap, gap, ?_⟩
      intro x hx y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      dsimp
      linarith only [away z (List.mem_reverse.mp hz), away y hy]
    · simp only [ite_true] at away
      refine List.pairwise_append.mpr ⟨gap, gap_reflected gap, ?_⟩
      intro x hx y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      dsimp
      linarith only [away x hx, away z (List.mem_reverse.mp hz)]
  · exact (h.clear _ (child_mem hx) _ hs).trans_le (project_dist lo q x.1 s)

private theorem Safe.sides (h : P.Safe g) (hs : P.copies = xs ++ c :: ys) :
    (∀ x ∈ xs, x.1 + g ≤ c.1) ∧ ∀ y ∈ ys, c.1 + g ≤ y.1 := by
  have hh := h.gap
  rw [hs, List.pairwise_append, List.pairwise_cons] at hh
  exact ⟨fun x hx ↦ hh.2.2 x hx c List.mem_cons_self, hh.2.1.1⟩

/-- The closed band is vacant of protected levels. -/
theorem Safe.band (h : P.Safe g) (hc : c ∈ P.copies) (hw : w ≤ g / 4) :
    ∀ s ∈ P.solid, s < c.1 - w ∨ c.1 + w < s := by
  intro s hs
  rcases lt_abs.mp (hw.trans_lt (h.clear c hc s hs)) with h | h
  · left
    linarith
  · right
    linarith

/-- Filtering at the two edges of the band omits exactly the pivot. -/
theorem Safe.retained_eq (h : P.Safe g) (hs : P.copies = xs ++ c :: ys)
    (hw : 0 < w) (hw' : w ≤ g / 4) :
    P.retained true (c.1 - w) = xs ∧ P.retained false (c.1 + w) = ys := by
  obtain ⟨hl, hr⟩ := h.sides hs
  simp only [retained, hs, List.filter_append, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rw [List.filter_eq_self.mpr ?_, List.filter_eq_nil_iff.mpr ?_, List.append_nil]
    · intro y hy
      simp only [decide_eq_true_eq, not_lt]
      rcases List.mem_cons.mp hy with rfl | hy
      · linarith
      · linarith [hr _ hy]
    · intro x hx
      simp only [decide_eq_true_eq]
      linarith [hl _ hx]
  · rw [List.filter_eq_nil_iff.mpr ?_, List.nil_append, List.filter_cons_of_neg ?_,
      List.filter_eq_self.mpr ?_]
    · intro y hy
      simp only [decide_eq_true_eq]
      linarith [hr _ hy]
    · simp only [decide_eq_true_eq, not_lt]
      linarith
    · intro x hx
      simp only [decide_eq_true_eq, not_lt]
      linarith [hl _ hx]

/-- **Repeatability of diagonal extraction.** For any pivot, the projected norm diagrams
have the same gap and protected radius. The type lists are in projection order, including
the reversed halves. The same half-width can therefore be used again in either child. -/
theorem Safe.children (h : P.Safe g) (hs : P.copies = xs ++ c :: ys)
    (hw : 0 < w) (hw' : w ≤ g / 4) :
    (P.child true (c.1 - w)).Safe g ∧ (P.child false (c.1 + w)).Safe g ∧
    (P.child true (c.1 - w)).copies.map Prod.snd = xs.map Prod.snd ++ (xs.map Prod.snd).reverse ∧
    (P.child false (c.1 + w)).copies.map Prod.snd =
      (ys.map Prod.snd).reverse ++ ys.map Prod.snd := by
  obtain ⟨hl, hr⟩ := h.sides hs
  obtain ⟨el, er⟩ := h.retained_eq hs hw hw'
  refine ⟨h.child true ?_, h.child false ?_, ?_, ?_⟩
  · rw [el]
    intro x hx
    simp only [ite_true]
    linarith [hl _ hx]
  · rw [er]
    intro y hy
    simp only [Bool.false_eq_true, ite_false]
    linarith [hr _ hy]
  · simp [Projected.child, el, reflected, Function.comp_def]
  · simp [Projected.child, er, reflected, Function.comp_def]

variable {M n : ℕ} {C ρ : ℝ} {realizes : ℕ → Comb M → Projected → Prop}
  {op : Bool → Comb M → ℝ → Comb M → Comb M → Prop}
  {Ext : Comb M → ℝ → Comb M → Comb M → Prop}

/-- The type inventory of a diagram realizing protected projected data. -/
def live (realizes : ℕ → Comb M → Projected → Prop) (g : ℝ) (d : ℕ) (N : Comb M)
    (s : List Bool) : Prop :=
  ∃ P, realizes d N P ∧ P.Safe g ∧ P.copies.map Prod.snd = s

/-- A geometric extraction rule at the upper median. The diagram relation must
realize the two exterior halves and their mirrors at the indicated intercepts. -/
def Rule (realizes : ℕ → Comb M → Projected → Prop) (g w : ℝ)
    (op : Bool → Comb M → ℝ → Comb M → Comb M → Prop) : Prop :=
  ∀ {d N P xs c ys}, realizes (d + 1) N P → P.Safe g → P.copies = xs ++ c :: ys →
    xs.length = P.copies.length / 2 →
    ∃ e L R, op c.2 N e L R ∧ realizes d L (P.child true (c.1 - w)) ∧
      realizes d R (P.child false (c.1 + w))

/-- Pass from geometric reflections to the two type lists needed for counting. -/
theorem Rule.go (rule : Rule realizes g w op) (hw : 0 < w) (hw' : w ≤ g / 4)
    {d N xs c ys} (h : live realizes g (d + 1) N (xs ++ c :: ys))
    (hm : xs.length = (xs ++ c :: ys).length / 2) :
    ∃ e L R, op c N e L R ∧ live realizes g d L (xs ++ xs.reverse) ∧
      live realizes g d R (ys.reverse ++ ys) := by
  obtain ⟨P, hz, hp, he⟩ := h
  obtain ⟨a, b, hs, rfl, hb⟩ := List.map_eq_append_iff.mp he
  obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hb
  have hm' : a.length = P.copies.length / 2 := by
    simpa [hs] using hm
  obtain ⟨e, L, R, hop, hl, hr⟩ := rule hz hp hs hm'
  obtain ⟨pl, pr, el, er⟩ := hp.children hs hw hw'
  exact ⟨e, L, R, hop, ⟨_, hl, pl, el⟩, ⟨_, hr, pr, er⟩⟩

/-- The local step of `Inventory.median` and `Design.extraction`, with only the actual
projected children and the logarithmic cost required of the geometric rule. -/
theorem Rule.step
    (rule : Rule realizes g w fun c N e L R ↦ Ext N e L R ∧ e ≤ C - insertion ρ c * log n)
    (hw : 0 < w) (hw' : w ≤ g / 4)
    {d N xs c ys} (h : live realizes g (d + 1) N (xs ++ c :: ys))
    (hm : xs.length = (xs ++ c :: ys).length / 2) :
    ∃ e L R, Ext N e L R ∧ live realizes g d L (xs ++ xs.reverse) ∧
      live realizes g d R (ys.reverse ++ ys) ∧ e ≤ C - insertion ρ c * log n := by
  obtain ⟨e, L, R, ⟨he, hc⟩, hl, hr⟩ := rule.go hw hw' h hm
  exact ⟨e, L, R, he, hl, hr, hc⟩

end Projected
end StatMech.Tiles.Diagram.Inventory
