module

public import StatMech.FK.Tiles.SharedReadout
public import StatMech.FK.Tiles.RowRoom

/-!
# From shifted cuts and exterior states to the joint placement

The input tests concern chart size, clearance at each prefix, the empty
branches, and the interpretation of the sorted exterior states. There is
no assumed bijection with the grid or separation of lattice copies. These
follow from the slab histories and the common real perturbation.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.TorusStencil.Pattern
open Fold Diagram Diagram.BoxFrame Diagram.Seam Inventory SecondaryGaps

variable {M n B K b r s : ℕ} {lam c₀ base X ε τ δ γ gap : ℝ} {T : Pattern lam c₀}
  {D : CellChart ℕ} {a p : ProbePair} {solid : ℝ → ℝ → Prop} {v : T.CutVector}
  {frame : BoxFrame M} {realizes : ℕ → Comb M → Projected → Prop}

private theorem near_schedule {h u} (job : (h, u, none) ∈ T.plan.jobs)
    {cs : List (BoxFrame.Seam M × Bool)} (f : Follows n ε (T.sharedPath v h u) cs)
    (hd : dist v (T.nominalCuts D base p X) + ε ≤ τ) :
    Follows n τ (T.terminal D base p X h u) cs := by
  rw [← T.sharedPath_nominal D base p X job]
  unfold sharedPath Follows at *
  rw [List.forall₂_map_left_iff] at f ⊢
  apply f.imp
  intro i z hz
  obtain ⟨k, hk, rfl⟩ := hz
  refine ⟨k, ?_, rfl⟩
  let j := T.plan.cutId h (i + 1)
  have le := dist_le_pi_dist v (T.nominalCuts D base p X) j
  rw [Real.dist_eq] at le
  exact (abs_sub_le _ (v j) _).trans ((add_le_add hk le).trans (by rwa [add_comm]))

private theorem near_rows {c : List Bool → ℤ}
    (hc : CloseRows (T.rows D base) (T.sharedRow D base v) n ε c)
    (hd : dist v (T.nominalCuts D base p X) + ε ≤ τ) :
    CloseRows (T.rows D base) (T.rows D base).seam n τ c := by
  intro z hz
  have near := hc z hz
  rw [sharedRow] at near
  split at near
  next req =>
    obtain ⟨u, k, hk⟩ := req
    rw [← T.nominalCuts_row D base p X hk]
    have le := dist_le_pi_dist v (T.nominalCuts D base p X) (T.plan.cutId z.1 0)
    rw [Real.dist_eq] at le
    exact (abs_sub_le _ _ _).trans ((add_le_add near le).trans (by rwa [add_comm]))
  exact near.trans ((le_add_of_nonneg_left dist_nonneg).trans hd)

/-- Chart size and displacement conditions on one branch, checked before
rounding. The same radius bounds both representatives of every cut. -/
structure BranchRoom (T : Pattern lam c₀) (D : CellChart ℕ) (base : ℝ) (p : ProbePair)
    (X : ℝ) (q : List Bool) (u : List ℕ) (v : T.CutVector) (n B K M r : ℕ) (τ δ γ ε gap : ℝ) :
    Prop where
  row : ∀ x ∈ T.markerRows D base q, |x.2| + τ ≤ (n : ℝ)⁻¹ * K
  col : ∀ x ∈ T.markerCuts p X u, |x| + τ ≤ (n : ℝ)⁻¹ * K
  moves : ∀ x ∈ T.shifted D base v q u, |x| + ε ≤ (n : ℝ)⁻¹ * K
  vertical : (1 + 2 * ((T.markerRows D base q).length : ℝ)) * τ ≤ δ
  horizontal : (1 + 2 * ((T.markerCuts p X u).length : ℝ)) * τ ≤ γ
  room : B + ((T.markerRows D base q).length + (T.markerCuts p X u).length) *
    (2 * K + 1) < M / 8
  diagonal : rowThreshold r (Projected.bandRows n gap).natAbs T.plan.fixed.d
    (2 * (B + ((T.markerRows D base q).length + (T.markerCuts p X u).length) *
      (2 * K + 1))) < M

/-- At the final frame it suffices to recognize the physical states for
the indicated reflection words in the given neighborhoods. The sorting
step protects every unselected copy in addition to the supplied guards.
All surviving copies use the unique lift in the central chart. -/
def Exterior {q u} (H : T.GridHistories D base a p X (T.plan.menuTolerance T.plan.fixed.s)
    solid q u δ γ) (frame : BoxFrame M) (tag : frame.ι → Bool)
    (ds : List (BoxFrame.Seam M × Bool)) (n r : ℕ) (τ gap : ℝ)
    (realizes : ℕ → Comb M → Projected → Prop) : Prop :=
  let E := (2 + 2 * (((T.markerRows D base q).length : ℝ) + (T.markerCuts p X u).length)) * τ
  ∀ (L : frame.Copies ds → ℤ × ℤ) (e : ↥(T.grid p X u) ↪ frame.Copies ds),
    (∀ i, destination i = Diagram.Seam.lift M (L i)) →
    (∀ i v, 8 * |normal v (L i)| < (M : ℤ)) →
    RowRoom M r (Projected.bandRows n gap).natAbs T.plan.fixed.d (fun i ↦ (L i).2 - (L i).1) →
    (∀ z, tag (e z).val.1 = z.val.2) →
    (∀ z, List.ofFn (e z).val.2 = List.ofFn (H.history z).row ++ List.ofFn (H.history z).column) →
    (∀ i j, i ≠ j → 2 * gap < |intercept n (L i) - intercept n (L j)|) →
    (∀ z, |intercept n (L (e z)) - ((H.history z).center.2 - (H.history z).center.1)| ≤ E) →
    ∃ guards, (∀ z, ∀ y ∈ guards, 2 * gap < |intercept n (L (e z)) - y|) ∧
      Readout.Physical tag e L guards (frame.follow ds) n T.plan.fixed.d gap realizes

/-- Reduce a local rounding reserve to the common reserve of a finite cover. -/
def Targets.shrink {σ : ℝ} (t : T.Targets D base p X ε) (h : σ ≤ ε) :
    T.Targets D base p X σ where
  row := t.row
  path := t.path
  rows_near z hz := (add_le_add_right h _).trans (t.rows_near z hz)
  path_near j := (t.path_near j).imp fun _ _ e ↦ ⟨e.1, (add_le_add_right h _).trans e.2⟩

private theorem follows_mono {σ : ℝ} {xs : List (Bool × ℝ)} {cs : List (BoxFrame.Seam M × Bool)}
    (h : σ ≤ ε) (f : Follows n σ xs cs) : Follows n ε xs cs := by
  apply f.imp
  rintro _ _ ⟨k, hk, e⟩
  exact ⟨k, hk.trans h, e⟩

/-- Produce the robust placement hypothesis from the shared vector.
The integer rounding tolerance may be smaller than the probe radius. -/
theorem TargetPatch.robust [NeZero M] {σ : ℝ} {J : Type*} {R : Finset Run} {A : Bool → Finset ℝ}
    {g : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card} {U : Set (ProbePair × T.CutVector)}
    (patch : T.TargetPatch R A g U τ (p, T.nominalCuts D base p X) v ε)
    (hσ : σ ≤ ε) (ht : (T.rows D base).Realizes s) (orig : Bool ≃ frame.ι) (he : Even M)
    (x : frame.ι → ℤ × ℤ) (center : ∀ i, frame.boxes.center i = Diagram.Seam.lift M (x i))
    (hB : ∀ i w, |normal w (x i)| ≤ B) (hn : 0 < n) (hm : 2 * K < M)
    (hp : dist (fun i ↦ scaledCenter (n : ℝ)⁻¹ (x (orig i))) p ≤ ε)
    (hg : 0 < gap) (small : 2 * gap ≤ ε)
    (room : ∀ {q u}, (q, u, none) ∈ T.plan.jobs →
      T.BranchRoom D base p X q u v n B K M r τ δ γ ε gap)
    (clear : ∀ c, CloseRows (T.rows D base) (T.sharedRow D base v) n σ c → ∀ {h u j},
      (h, u, some j) ∈ T.plan.jobs → (frame.node (rowSeams M c) h).Clearance r b true (c h))
    (ends : ∀ c, CloseRows (T.rows D base) (T.sharedRow D base v) n σ c →
      (∀ {h u j}, (h, u, some j) ∈ T.plan.jobs →
        (frame.node (rowSeams M c) h).Clear r (rowSeams M c h)) →
      ∀ {q u}, (q, u, none) ∈ T.plan.jobs →
      T.plan.TerminalSlabs D base a p X (T.plan.menuTolerance T.plan.fixed.s) solid q u →
      let y := frame.node (rowSeams M c) q
      let stop := fun N ↦ Projected.live realizes gap T.plan.fixed.d N []
      Margins r b n σ stop (fun _ ↦ True) y (T.sharedPath v q u) ∧
      ∀ cs, Follows n σ (T.sharedPath v q u) cs → y.Free r stop cs →
        ∃ H : T.GridHistories D base a p X (T.plan.menuTolerance T.plan.fixed.s) solid q u δ γ,
          Exterior H frame orig.symm (branchCuts (rowSeams M c) q ++ cs) n r τ gap realizes) :
    T.Robust frame orig.symm r b n gap σ realizes D base a p X solid
      ((T.readTargets D base p X v ε (lt_min_iff.mp patch.near).2.le).shrink hσ) := by
  have hd := (lt_min_iff.mp patch.near).1.le
  have hε : ε ≤ τ := (le_add_of_nonneg_left dist_nonneg).trans hd
  have close (i : Bool) := ((dist_le_pi_dist _ _ i).trans hp).trans hε
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff] at close
  refine ⟨clear, ?_⟩
  intro c hc _ hclear q u job slab
  obtain ⟨margins, last⟩ := ends c hc hclear job slab
  refine ⟨margins, ?_⟩
  intro cs follows _ free
  obtain ⟨H, exterior⟩ := last cs follows free
  have z := room job
  have row : CloseRows (T.rows D base) (T.sharedRow D base v) n ε c :=
    fun z hz ↦ (hc z hz).trans hσ
  have col := follows_mono hσ follows
  have tests := patch.pathTests ht job row col hp small hn hm z.row z.col z.moves
  obtain ⟨L, e, dest, bounded, tag, bits, apart, error, read⟩ :=
    H.readout ht job (near_rows row hd) (near_schedule job col hd)
      orig he x center hB hn hg (fun i ↦ (close i).1) (fun i ↦ (close i).2)
      z.vertical z.horizontal z.room tests
  have central (i v) : 8 * |normal v (L i)| < (M : ℤ) := by
    have := bounded i v
    have := z.room
    omega
  have diag : RowRoom M r (Projected.bandRows n gap).natAbs T.plan.fixed.d
      (fun i ↦ (L i).2 - (L i).1) := by
    refine ⟨_, ?_, z.diagonal⟩
    intro i
    have hx := bounded i false
    have hy := bounded i true
    simp only [normal, Bool.false_eq_true, ↓reduceIte, abs_le] at hx hy ⊢
    omega
  obtain ⟨guards, vacant, physical⟩ := exterior L e dest central diag tag bits apart error
  simpa only [node_follow] using read guards realizes vacant physical

end StatMech.Tiles.TorusStencil.Pattern
