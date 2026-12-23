module

public import StatMech.Percolation.CutCount.CutSum
public import StatMech.Percolation.InfiniteCuts.FoldMap
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Gluing sides of cuts from the cells of a large cube

For each cell of side `n` in the cube of side `k n` take a set `A` in the cube of side `n`, all with
the same part `B` in the outer layer. Their images under the inverse foldings form a set in the
large cube. It splits no edge between two cells. The edges that it does not split and the split
edges in the outer layers of the cells form a connected graph.
-/

@[expose] public section
noncomputable section
open Finset hiding fold
open SimpleGraph Real
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount.FoldGraph
open CutTrees CutGlue CutPlace CutSum FoldMap

variable {d n k m : ℕ} {B : Set (Fin d → ℤ)} {a : (Fin d → ℤ) → Set (Fin d → ℤ)}
  {x y c : Fin d → ℤ}

theorem finite_cube (d n : ℕ) : (cube d n).Finite := cube_eq_tile d n ▸ finite_tile _ _

theorem ncard_cube (d n : ℕ) : (cube d n).ncard = n ^ d := by rw [cube_eq_tile, ncard_tile]

theorem cube_connected (d : ℕ) (hn : 0 < n) : ((grid d).induce (cube d n)).Connected := by
  rw [cube_eq_tile]
  exact tile_connected _ hn

theorem finite_split (hB : B ⊆ cube d n) (A : Set (Fin d → ℤ)) : (split B A).Finite := by
  refine (finite_inner (grid d) ((finite_cube d n).subset hB)).subset ?_
  rintro _ ⟨x, hx, y, hy, h, rfl⟩
  refine ⟨h, ?_⟩
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  exact ⟨hx.1, hy.1⟩

/-- An edge between points on different sides is split. -/
theorem mem_split {K A : Set (Fin d → ℤ)} (h : (grid d).Adj x y) (hx : x ∈ K) (hy : y ∈ K)
    (hA : ¬(x ∈ A ↔ y ∈ A)) : s(x, y) ∈ split K A := by
  by_cases hxA : x ∈ A
  · exact ⟨x, ⟨hx, hxA⟩, y, ⟨hy, by tauto⟩, h, rfl⟩
  · exact ⟨y, ⟨hy, by tauto⟩, x, ⟨hx, hxA⟩, h.symm, Sym2.eq_swap⟩

/-- The images in the cells of the cube of side `k n` of a set of edges for each cell. -/
def spread (n k : ℕ) (E : (Fin d → ℤ) → Set (Sym2 (Fin d → ℤ))) : Set (Sym2 (Fin d → ℤ)) :=
  ⋃ c : cube d k, Sym2.map (unfold n c) '' E c

theorem finite_spread {E : (Fin d → ℤ) → Set (Sym2 (Fin d → ℤ))}
    (hE : ∀ c ∈ cube d k, (E c).Finite) : (spread n k E).Finite := by
  have := (finite_cube d k).to_subtype
  exact Set.finite_iUnion fun c ↦ (hE c c.2).image _

theorem ncard_spread_le {E : (Fin d → ℤ) → Set (Sym2 (Fin d → ℤ))} {s : ℕ}
    (hE : ∀ c ∈ cube d k, (E c).Finite) (hs : ∀ c ∈ cube d k, (E c).ncard ≤ s) :
    (spread n k E).ncard ≤ k ^ d * s := by
  have := (finite_cube d k).fintype
  refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
  refine (sum_le_card_nsmul _ _ s fun c _ ↦ ?_).trans_eq ?_
  · exact (Set.ncard_image_le (hE c c.2)).trans (hs c c.2)
  · rw [card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_cube, smul_eq_mul]

theorem mem_spread {E : (Fin d → ℤ) → Set (Sym2 (Fin d → ℤ))} (hc : c ∈ cube d k)
    (h : s(x, y) ∈ E c) : s(unfold n c x, unfold n c y) ∈ spread n k E :=
  Set.mem_iUnion.mpr ⟨⟨c, hc⟩, s(x, y), h, rfl⟩

/-- The set that has the image of `a c` in the cell `c`. -/
def glue (n : ℕ) (a : (Fin d → ℤ) → Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x | fold n x ∈ a (cell n x)}

theorem unfold_mem_glue (hy : y ∈ cube d n) : unfold n c y ∈ glue n a ↔ y ∈ a c := by
  rw [glue, Set.mem_ofPred_eq, fold_unfold hy, cell_unfold hy]

/-- The edges in the outer layers of the cells that the glued set splits. They depend only on the
common part `B` of the sets in the outer layer. -/
def rim (n k : ℕ) (B : Set (Fin d → ℤ)) : Set (Sym2 (Fin d → ℤ)) :=
  spread n k fun _ ↦ split (shell d n) B

/-- The edges that the glued set does not split and those in the outer layers of the cells. -/
def graph (n k : ℕ) (B : Set (Fin d → ℤ)) (a : (Fin d → ℤ) → Set (Fin d → ℤ)) :
    SimpleGraph (Fin d → ℤ) where
  Adj x y := (grid d).Adj x y ∧ ((x ∈ glue n a ↔ y ∈ glue n a) ∨ s(x, y) ∈ rim n k B)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Iff.symm fun h' ↦ Sym2.eq_swap ▸ h'⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

theorem graph_le (n k : ℕ) (B : Set (Fin d → ℤ)) (a : (Fin d → ℤ) → Set (Fin d → ℤ)) :
    graph n k B a ≤ grid d := fun _ _ h ↦ h.1

theorem mem_iff_of_shell (ha : ∀ c ∈ cube d k, a c ∈ sides d n B m) (hc : c ∈ cube d k)
    (hx : x ∈ shell d n) : x ∈ a c ↔ x ∈ B := by
  rw [← (ha c hc).2.1]
  exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩

/-- The glued set splits no edge between different cells. -/
theorem cell_eq_of_split (hn : 0 < n) (ha : ∀ c ∈ cube d k, a c ∈ sides d n B m)
    (hx : x ∈ cube d (k * n)) (hy : y ∈ cube d (k * n)) (h : (grid d).Adj x y)
    (hxy : ¬(x ∈ glue n a ↔ y ∈ glue n a)) : cell n x = cell n y := by
  by_contra hc
  obtain ⟨h1, h2⟩ := fold_eq_of_cell_ne hn h hc
  refine hxy ?_
  change fold n x ∈ a _ ↔ fold n y ∈ a _
  rw [← h1, mem_iff_of_shell ha ((mem_cube_mul hn).mp hx) h2,
    mem_iff_of_shell ha ((mem_cube_mul hn).mp hy) h2]

/-- Each edge that the glued set splits is the image of an edge split in its cell. -/
theorem split_mem_spread (hn : 0 < n) (ha : ∀ c ∈ cube d k, a c ∈ sides d n B m)
    (hx : x ∈ cube d (k * n)) (hy : y ∈ cube d (k * n)) (h : (grid d).Adj x y)
    (hxy : ¬(x ∈ glue n a ↔ y ∈ glue n a)) :
    s(x, y) ∈ spread n k fun c ↦ split (cube d n) (a c) := by
  have hc := cell_eq_of_split hn ha hx hy h hxy
  have hx' := unfold_fold n x
  have hy' := unfold_fold n y
  rw [← hc] at hy'
  rw [← hx', ← hy'] at h hxy ⊢
  rw [unfold_mem_glue (fold_mem hn x), unfold_mem_glue (fold_mem hn y)] at hxy
  exact mem_spread ((mem_cube_mul hn).mp hx)
    (mem_split (unfold_adj.mp h) (fold_mem hn x) (fold_mem hn y) hxy)

/-! ### The number of cycles -/

theorem cycles_le (hn : 0 < n) (ha : ∀ c ∈ cube d k, a c ∈ sides d n B m) :
    cycles (grid d) (cube d (k * n)) - k ^ d * m ≤ cycles (graph n k B a) (cube d (k * n)) := by
  have hE : ∀ c ∈ cube d k, (split (cube d n) (a c)).Finite := fun c _ ↦ finite_split subset_rfl _
  have h1 : inner (grid d) (cube d (k * n)) ⊆ inner (graph n k B a) (cube d (k * n)) ∪
      spread n k fun c ↦ split (cube d n) (a c) := by
    intro e
    induction e with | _ x y
    rintro ⟨h, h'⟩
    by_cases hxy : x ∈ glue n a ↔ y ∈ glue n a
    · exact Or.inl ⟨⟨h, Or.inl hxy⟩, h'⟩
    · exact Or.inr (split_mem_spread hn ha (h' x (by simp)) (h' y (by simp)) h hxy)
  have h2 := (Set.ncard_le_ncard h1 ((finite_inner _ (finite_cube d _)).union
    (finite_spread hE))).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (ncard_spread_le hE fun c hc ↦ (ha c hc).2.2.1.le) _))
  have h3 : ((inner (grid d) (cube d (k * n))).ncard : ℝ) ≤
      (inner (graph n k B a) (cube d (k * n))).ncard + k ^ d * m := by exact_mod_cast h2
  rw [cycles, cycles]
  linarith

/-! ### Connectedness -/

theorem unfold_mem_cube (hn : 0 < n) (hc : c ∈ cube d k) (hy : y ∈ cube d n) :
    unfold n c y ∈ cube d (k * n) := by
  rwa [mem_cube_mul hn, cell_unfold hy]

/-- A connection in the outer layer gives one in each cell. -/
theorem reachable_shell (hd : 2 ≤ d) (hn : 0 < n) (ha : ∀ c ∈ cube d k, a c ∈ sides d n B m)
    (hc : c ∈ cube d k) (hx : x ∈ shell d n) (hy : y ∈ shell d n) :
    ((graph n k B a).induce (cube d (k * n))).Reachable
      ⟨_, unfold_mem_cube hn hc hx.1⟩ ⟨_, unfold_mem_cube hn hc hy.1⟩ := by
  let f : (grid d).induce (shell d n) →g (graph n k B a).induce (cube d (k * n)) :=
    ⟨fun z ↦ ⟨_, unfold_mem_cube hn hc z.2.1⟩, by
      rintro ⟨z, hz⟩ ⟨w, hw⟩ h
      refine ⟨unfold_adj.mpr h, ?_⟩
      by_cases hzw : z ∈ B ↔ w ∈ B
      · exact Or.inl ((unfold_mem_glue hz.1).trans ((mem_iff_of_shell ha hc hz).trans
          (hzw.trans ((unfold_mem_glue hw.1).trans (mem_iff_of_shell ha hc hw)).symm)))
      · exact Or.inr (mem_spread hc (mem_split h hz hw hzw))⟩
  exact ((shell_connected hd hn).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map f

/-- Each point of a cell is joined to the outer layer of the cell. -/
theorem exists_reachable (hn : 0 < n) (ha : ∀ c ∈ cube d k, a c ∈ sides d n B m)
    (hc : c ∈ cube d k) (hx : x ∈ cube d n) : ∃ (y : Fin d → ℤ) (hy : y ∈ shell d n),
      ((graph n k B a).induce (cube d (k * n))).Reachable
        ⟨_, unfold_mem_cube hn hc hx⟩ ⟨_, unfold_mem_cube hn hc hy.1⟩ := by
  obtain ⟨hx', y, hy', hy, hr⟩ := (ha c hc).2.2.2 x hx
  let f : (grid d).induce (side (cube d n) (a c) x) →g
      (graph n k B a).induce (cube d (k * n)) :=
    ⟨fun z ↦ ⟨_, unfold_mem_cube hn hc z.2.1⟩, by
      rintro ⟨z, hz⟩ ⟨w, hw⟩ h
      exact ⟨unfold_adj.mpr h, Or.inl ((unfold_mem_glue hz.1).trans
        (hz.2.trans ((unfold_mem_glue hw.1).trans hw.2).symm))⟩⟩
  exact ⟨y, hy, hr.map f⟩

theorem graph_connected (hd : 2 ≤ d) (hn : 0 < n) (hk : 0 < k)
    (ha : ∀ c ∈ cube d k, a c ∈ sides d n B m) :
    ((graph n k B a).induce (cube d (k * n))).Connected := by
  have hQ := cube_connected d (Nat.mul_pos hk hn)
  have hcell {x y : Fin d → ℤ} (hx : x ∈ cube d (k * n)) (hy : y ∈ cube d (k * n))
      (h : cell n x = cell n y) :
      ((graph n k B a).induce (cube d (k * n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    have hc := (mem_cube_mul hn).mp hx
    obtain ⟨x', hx', h1⟩ := exists_reachable hn ha hc (fold_mem hn x)
    obtain ⟨y', hy', h2⟩ := exists_reachable hn ha hc (fold_mem hn y)
    have h3 := (h1.trans (reachable_shell hd hn ha hc hx' hy')).trans h2.symm
    have hy'' := unfold_fold n y
    rw [← h] at hy''
    simpa only [unfold_fold, hy''] using h3
  have key : ∀ {x y : cube d (k * n)} (_ : ((grid d).induce (cube d (k * n))).Walk x y),
      ((graph n k B a).induce (cube d (k * n))).Reachable x y := by
    intro x y w
    induction w with
    | nil => rfl
    | @cons x z y h w ih =>
      refine Reachable.trans ?_ ih
      by_cases hxz : (x : Fin d → ℤ) ∈ glue n a ↔ (z : Fin d → ℤ) ∈ glue n a
      · exact Adj.reachable ⟨h, Or.inl hxz⟩
      · exact hcell x.2 z.2 (cell_eq_of_split hn ha x.2 z.2 h hxz)
  have := hQ.nonempty
  exact ⟨fun x y ↦ (hQ.preconnected x y).elim key⟩

/-! ### Spanning trees -/

/-- The spanning tree inequality for the part of a subgraph of `ℤ^d` on a finite set. -/
theorem exp_cycles_le {κ : ℝ} (h : TreeBound d κ) {G : SimpleGraph (Fin d → ℤ)} (hG : G ≤ grid d)
    {Q : Set (Fin d → ℤ)} (hQ : Q.Finite) (hc : (G.induce Q).Connected) :
    exp (κ * cycles G Q) ≤ (trees G Q).ncard := by
  let H : (grid d).Subgraph :=
    { verts := Q
      Adj := fun x y ↦ G.Adj x y ∧ x ∈ Q ∧ y ∈ Q
      adj_sub := fun h ↦ hG h.1
      edge_vert := fun h ↦ h.2.1
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩ }
  have hH : H.coe = G.induce Q := by
    ext x y
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.2, y.2⟩⟩
  have he : H.edgeSet = CutGlue.inner G Q := by
    ext e
    induction e with | _ x y
    simp only [Subgraph.mem_edgeSet, CutGlue.inner, Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq, H]
  have h' := h H hQ (Subgraph.connected_iff'.mpr (hH ▸ hc))
  rw [he] at h'
  rw [ncard_trees, ← hH]
  exact h'

end StatMech.CutCount.FoldGraph
