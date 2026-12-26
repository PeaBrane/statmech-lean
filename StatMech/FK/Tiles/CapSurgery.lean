module

public import StatMech.FK.Tiles.LoopNetwork

/-!
# Local change in loop count under capping

For a fixed switching, changing the matching on a set of flags preserves every loop
avoiding those flags. The signed change only counts loops meeting them. Tracing those
loops in the empty diagram suffices to localize the change in a box of tiles.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D E : Diagram M} {cap c : Flag M → Flag M}
  {σ τ : Tile M → Bool} {F : Finset (Flag M)} {f : Flag M}

/-- To preserve an entire loop, agreement of outgoing steps on that loop suffices. -/
theorem loopOf_eq_of_links (h : ∀ x ∈ D.loopOf cap σ f, ∀ y,
    D.CapLink cap σ x y ↔ E.CapLink c τ x y) :
    D.loopOf cap σ f = E.loopOf c τ f := by
  ext g
  rw [mem_loopOf, mem_loopOf]
  constructor
  · intro hg
    induction hg with
    | refl => exact .refl
    | tail hx hxy ih => exact ih.tail ((h _ (mem_loopOf.mpr hx) _).mp hxy)
  · intro hg
    induction hg with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.tail ((h _ (mem_loopOf.mpr ih) _).mpr hxy)

/-- Components meeting the specified flags, each counted once. -/
def loopsThrough (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (F : Finset (Flag M)) : Finset (Finset (Flag M)) :=
  F.image (D.loopOf cap σ)

/-- Components avoiding all the specified flags. -/
def loopsAway (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (F : Finset (Flag M)) : Finset (Finset (Flag M)) :=
  (univ.image (D.loopOf cap σ)).filter fun S ↦ Disjoint S F

private theorem loopsAway_subset (h : ∀ x ∉ F, ∀ y,
    D.CapLink cap σ x y ↔ E.CapLink c τ x y) :
    D.loopsAway cap σ F ⊆ E.loopsAway c τ F := by
  intro S hS
  obtain ⟨hS, ha⟩ := mem_filter.mp hS
  obtain ⟨f, _, rfl⟩ := mem_image.mp hS
  refine mem_filter.mpr ⟨mem_image.mpr ⟨f, mem_univ _, ?_⟩, ha⟩
  exact (loopOf_eq_of_links fun x hx ↦ h x (disjoint_left.mp ha hx)).symm

omit [NeZero M] in
private theorem caps_empty : (empty M).Caps id := by
  constructor <;> simp [empty]

omit [NeZero M] in
private theorem link_away (hF : ∀ x, D.wall x → cap x ≠ opp x → x ∈ F)
    (x : Flag M) (hx : x ∉ F) (y : Flag M) :
    D.CapLink cap σ x y ↔ (empty M).CapLink id σ x y := by
  cases hw : D.wall x with
  | false => simp [CapLink, Link, empty, hw]
  | true =>
    have e : cap x = opp x := Classical.byContradiction fun h ↦ hx (hF x hw h)
    simp [CapLink, Link, empty, hw, e]

/-- The untouched loops agree as sets of flags, including their full trajectories.
The set `F` may contain extra flags besides the endpoints whose pairing changed. -/
theorem loopsAway_eq_empty (hF : ∀ x, D.wall x → cap x ≠ opp x → x ∈ F)
    (σ : Tile M → Bool) :
    D.loopsAway cap σ F = (empty M).loopsAway id σ F :=
  Subset.antisymm (loopsAway_subset (link_away hF))
    (loopsAway_subset fun x hx y ↦ (link_away hF x hx y).symm)

private theorem loops_partition (hw : ∀ x, D.wall (opp x) = D.wall x) (hc : D.Caps cap)
    (σ : Tile M → Bool) (F : Finset (Flag M)) :
    #(D.loopsAway cap σ F) + #(D.loopsThrough cap σ F) = D.loops cap σ := by
  have eq : D.loopsThrough cap σ F =
      (univ.image (D.loopOf cap σ)).filter fun S ↦ ¬Disjoint S F := by
    ext S
    rw [loopsThrough, mem_image, mem_filter, not_disjoint_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ (mem_univ _), x, mem_loopOf_self, hx⟩
    · rintro ⟨hS, x, hx, hxF⟩
      obtain ⟨y, _, rfl⟩ := mem_image.mp hS
      exact ⟨x, hxF, congrArg Subtype.val ((port_eq_iff hw hc).mpr hx).symm⟩
  rw [eq, loopsAway, card_filter_add_card_filter_not, loops_eq]

/-- Cancel all untouched components in the signed change of loop count. -/
theorem loops_sub_eq_through (hw : ∀ x, D.wall (opp x) = D.wall x) (hc : D.Caps cap)
    (hF : ∀ x, D.wall x → cap x ≠ opp x → x ∈ F) (σ : Tile M → Bool) :
    (D.loops cap σ : ℤ) - (empty M).loops id σ =
      (#(D.loopsThrough cap σ F) : ℤ) - #((empty M).loopsThrough id σ F) := by
  have h := loops_partition hw hc σ F
  rw [loopsAway_eq_empty hF] at h
  have h' := loops_partition (fun _ ↦ rfl) caps_empty σ F
  omega

/-- Modifying at most `#F` flags changes the number of loops by at most `#F`. -/
theorem abs_loops_sub_le (hw : ∀ x, D.wall (opp x) = D.wall x) (hc : D.Caps cap)
    (hF : ∀ x, D.wall x → cap x ≠ opp x → x ∈ F) (σ : Tile M → Bool) :
    |(D.loops cap σ : ℤ) - (empty M).loops id σ| ≤ #F := by
  rw [loops_sub_eq_through hw hc hF, abs_le]
  have h : #(D.loopsThrough cap σ F) ≤ #F := card_image_le
  have h' : #((empty M).loopsThrough id σ F) ≤ #F := card_image_le
  omega

private theorem twice_loopsThrough_le (hw : ∀ x, D.wall (opp x) = D.wall x) (hc : D.Caps cap)
    (hp : ∀ x ∈ F, ∃ y ∈ F, x ≠ y ∧ D.CapLink cap σ x y) :
    2 * #(D.loopsThrough cap σ F) ≤ #F := by
  calc
    _ = ∑ _ ∈ F.image (D.loopOf cap σ), 2 := by simp [loopsThrough, mul_comm]
    _ ≤ ∑ S ∈ F.image (D.loopOf cap σ), #{x ∈ F | D.loopOf cap σ x = S} := by
      apply sum_le_sum
      intro S hS
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
      obtain ⟨y, hy, hne, hxy⟩ := hp x hx
      exact one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩, y,
        mem_filter.mpr ⟨hy, congrArg Subtype.val (port_eq hw hc hxy).symm⟩, hne⟩
    _ = #F := (card_eq_sum_card_image _ _).symm

/-- Each affected loop meets at least two wall flags, both before and after capping.
Thus the count changes by at most the number of cut edges. -/
theorem abs_loops_sub_le_edges (hw : ∀ x, D.wall (opp x) = D.wall x) (hc : D.Caps cap)
    (σ : Tile M → Bool) :
    |(D.loops cap σ : ℤ) - (empty M).loops id σ| ≤ (#{x | D.wall x} : ℤ) / 2 := by
  let W := univ.filter fun x ↦ D.wall x
  have mem (x) : x ∈ W ↔ D.wall x := by simp [W]
  have h : 2 * #(D.loopsThrough cap σ W) ≤ #W := by
    apply twice_loopsThrough_le hw hc
    intro x hx
    have w := (mem x).mp hx
    exact ⟨cap x, (mem _).mpr (hc.wall x w).1, (hc.wall x w).2.2.symm, .inr ⟨w, rfl⟩⟩
  have h' : 2 * #((empty M).loopsThrough id σ W) ≤ #W := by
    apply twice_loopsThrough_le (fun _ ↦ rfl) caps_empty
    intro x hx
    have ne : ∀ d : Fin 4, d ≠ d + 2 := by decide
    exact ⟨opp x, (mem _).mpr ((hw x).trans ((mem _).mp hx)),
      fun e ↦ ne x.2 (congrArg Prod.snd e), .inl (.inr ⟨rfl, rfl⟩)⟩
  change |(D.loops cap σ : ℤ) - (empty M).loops id σ| ≤ (#W : ℤ) / 2
  rw [loops_sub_eq_through hw hc (fun x w _ ↦ (mem x).mpr w), abs_le]
  omega

/-- All flags visited while tracing the loops from `F`. -/
def traceFlags (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (F : Finset (Flag M)) : Finset (Flag M) :=
  F.biUnion (D.loopOf cap σ)

private theorem traceFlags_subset (h : ∀ x y, y ∉ F →
    D.CapLink cap σ x y → E.CapLink c τ x y) :
    D.traceFlags cap σ F ⊆ E.traceFlags c τ F := by
  intro g hg
  obtain ⟨f, hf, hfg⟩ := mem_biUnion.mp hg
  clear hg
  rw [mem_loopOf] at hfg
  induction hfg with
  | refl => exact mem_biUnion.mpr ⟨f, hf, mem_loopOf_self⟩
  | @tail x y _ hxy ih =>
    by_cases hy : y ∈ F
    · exact mem_biUnion.mpr ⟨y, hy, mem_loopOf_self⟩
    obtain ⟨z, hz, hzx⟩ := mem_biUnion.mp ih
    exact mem_biUnion.mpr ⟨z, hz, mem_loopOf.mpr ((mem_loopOf.mp hzx).tail (h x y hy hxy))⟩

/-- Rewiring may split or join touched loops but preserves their union. -/
theorem traceFlags_eq_empty (hw : ∀ x, D.wall (opp x) = D.wall x) (hc : D.Caps cap)
    (hF : ∀ x, D.wall x → cap x ≠ opp x → x ∈ F) (σ : Tile M → Bool) :
    D.traceFlags cap σ F = (empty M).traceFlags id σ F := by
  apply Subset.antisymm
  · apply traceFlags_subset
    intro x y hy hxy
    exact capLink_symm (fun _ ↦ rfl) caps_empty
      ((link_away hF y hy x).mp (capLink_symm hw hc hxy))
  · apply traceFlags_subset
    intro x y hy hxy
    exact capLink_symm hw hc
      ((link_away hF y hy x).mpr (capLink_symm (fun _ ↦ rfl) caps_empty hxy))

variable {B : Set (Tile M)}

/-- A successful trace from `F` stays in the box of tiles `B` until every loop closes. -/
def TracedIn (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (F : Finset (Flag M)) (B : Set (Tile M)) : Prop :=
  ∀ g ∈ D.traceFlags cap σ F, g.1 ∈ B

/-- On success, even the individual loops are determined by the switches in the box. -/
theorem TracedIn.loopOf_eq (h : D.TracedIn cap σ F B) (he : Set.EqOn σ τ B) (hf : f ∈ F) :
    D.loopOf cap σ f = D.loopOf cap τ f := by
  apply loopOf_eq_of_links
  intro x hx y
  have e := he (h x (mem_biUnion.mpr ⟨f, hf, hx⟩))
  simp only [CapLink, Link, e]

theorem TracedIn.loopsThrough_eq (h : D.TracedIn cap σ F B) (he : Set.EqOn σ τ B) :
    D.loopsThrough cap σ F = D.loopsThrough cap τ F :=
  image_congr fun _ hf ↦ h.loopOf_eq he hf

private theorem TracedIn.transfer (h : D.TracedIn cap σ F B) (he : Set.EqOn σ τ B) :
    D.TracedIn cap τ F B := by
  intro g hg
  obtain ⟨f, hf, hfg⟩ := mem_biUnion.mp hg
  rw [← h.loopOf_eq he hf] at hfg
  exact h g (mem_biUnion.mpr ⟨f, hf, hfg⟩)

/-- The event that all the traced loops stay in the box is itself local. -/
theorem tracedIn_iff (he : Set.EqOn σ τ B) :
    D.TracedIn cap σ F B ↔ D.TracedIn cap τ F B :=
  ⟨fun h ↦ h.transfer he, fun h ↦ h.transfer he.symm⟩

/-- Only the empty loops have to be traced. If they close in the box, the signed
change in loop count is independent of all switches outside that box. -/
theorem loops_sub_local (hw : ∀ x, D.wall (opp x) = D.wall x) (hc : D.Caps cap)
    (hF : ∀ x, D.wall x → cap x ≠ opp x → x ∈ F) (he : Set.EqOn σ τ B)
    (h : (empty M).TracedIn id σ F B) :
    (D.loops cap σ : ℤ) - (empty M).loops id σ =
      (D.loops cap τ : ℤ) - (empty M).loops id τ := by
  have h' : D.TracedIn cap σ F B := by
    rw [TracedIn, traceFlags_eq_empty hw hc hF]
    exact h
  rw [loops_sub_eq_through hw hc hF σ, loops_sub_eq_through hw hc hF τ,
    h.loopsThrough_eq he, h'.loopsThrough_eq he]

end StatMech.Tiles.Diagram
