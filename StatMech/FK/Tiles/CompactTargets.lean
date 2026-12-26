module

public import StatMech.FK.Tiles.SharedTargets
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-!
# A finite menu of shared targets

Use joint neighborhoods of the probes and the nominal cut vector. The schedules
need not vary continuously. A fixed target vector works throughout each neighborhood,
with one reserve for the menu, the guarded cuts and the copy separations. The
secondary gap radius can be fixed after taking the union over this finite menu.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.TorusStencil.Pattern
open Fold Filter Metric Topology SecondaryGaps

variable {lam c₀ : ℝ} (T : Pattern lam c₀) {J : Type*}
  (R : Finset Run) (A : Bool → Finset ℝ) (g : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card)
  (U : Set (ProbePair × T.CutVector)) (τ : ℝ)

/-- One vector, including a common allowance for subsequent rounding. -/
structure TargetPatch (z : ProbePair × T.CutVector) (c : T.CutVector) (ε : ℝ) : Prop where
  near : dist c z.2 + ε < min τ (T.plan.menuTolerance T.plan.fixed.s)
  stable : ∀ q d, dist q z.1 ≤ ε → dist d c ≤ ε →
    (q, d) ∈ U ∧ Guarded R A T.plan.branchCuts d ∧
    (∀ j, ε < |(g j).gap (q, d)|) ∧ T.Separated q d ε

/-- The choice of vector is made before moving either coordinate of the joint parameter.
Every vector in the menu can be used in the union of projected secondary gaps. -/
structure TargetAtlas (S : Set (ProbePair × T.CutVector)) where
  cuts : Finset T.CutVector
  reserve : ℝ
  pos : 0 < reserve
  guarded : ∀ c ∈ cuts, Guarded R A T.plan.branchCuts c
  cover : ∀ z ∈ S, ∃ c ∈ cuts, ∀ y, dist y z ≤ reserve →
    T.TargetPatch R A g U τ y c reserve

variable {T R A g U τ} {S : Set (ProbePair × T.CutVector)}
  {z y : ProbePair × T.CutVector} {c : T.CutVector} {ε δ : ℝ}

theorem TargetPatch.shrink (h : T.TargetPatch R A g U τ z c ε)
    (hd : dist y z + δ ≤ ε) : T.TargetPatch R A g U τ y c δ := by
  have hδ : δ ≤ ε := (le_add_of_nonneg_left dist_nonneg).trans hd
  rw [Prod.dist_eq] at hd
  obtain ⟨hp, hc⟩ := max_le_iff.mp (le_sub_iff_add_le.mpr hd)
  refine ⟨?_, fun q d hq hd' ↦ ?_⟩
  · refine lt_of_le_of_lt ?_ h.near
    linarith only [dist_triangle c z.2 y.2, dist_comm z.2 y.2, hc]
  have hq' : dist q z.1 ≤ ε := by linarith only [dist_triangle q y.1 z.1, hp, hq]
  obtain ⟨hu, hg, hj, hs⟩ := h.stable q d hq' (hd'.trans hδ)
  exact ⟨hu, hg, fun j ↦ hδ.trans_lt (hj j), fun l i j hij ↦ hδ.trans_lt (hs l i j hij)⟩

/-- On any actual chart in the patch, recover the row and terminal targets with the
same reserve. The unused row entries are filled in from that chart. -/
theorem TargetPatch.targets {D : CellChart ℕ} {base X : ℝ} {p : ProbePair}
    (h : T.TargetPatch R A g U τ (p, T.nominalCuts D base p X) c ε) :
    ∃ t : T.Targets D base p X ε,
      t.row = T.sharedRow D base c ∧ t.path = T.sharedPath c :=
  ⟨T.readTargets D base p X c ε (lt_min_iff.mp h.near).2.le, rfl, rfl⟩

private theorem finite_atlas (hS : IsCompact S)
    (h : ∀ z ∈ S, ∃ c ε, 0 < ε ∧ T.TargetPatch R A g U τ z c ε) :
    Nonempty (T.TargetAtlas R A g U τ S) := by
  classical
  choose v r hr hv using fun a : S ↦ h a a.property
  obtain ⟨F, hF⟩ := hS.elim_nhds_subcover' (fun z hz ↦ ball z (r ⟨z, hz⟩ / 3))
    (fun z hz ↦ ball_mem_nhds _ (div_pos (hr ⟨z, hz⟩) (by norm_num)))
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ F, ε < r a / 3 :=
    F.eventually_all.mpr fun a _ ↦
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos (hr a) (by norm_num)))
  obtain ⟨ε, hε, he⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨⟨F.image v, ε, hε, ?_, ?_⟩⟩
  · intro c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    have hl (x : ProbePair) : dist x x ≤ r a := (dist_self _).trans_le (hr a).le
    exact ((hv a).stable _ _ (hl a.val.1) ((dist_self _).trans_le (hr a).le)).2.1
  intro z hz
  obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp (hF hz)
  refine ⟨v a, Finset.mem_image_of_mem v ha, fun y hy ↦ (hv a).shrink ?_⟩
  rw [mem_ball] at hza
  linarith only [hy, hza, he a ha, dist_triangle y z a.val]

section
variable (T R A g) [Finite J]

/-- A compact family can be covered if at each parameter there is an admissible actual
menu at the same probe strictly inside the requested tolerance. In particular the reference
vector can itself be the nominal menu. No continuity of the choices is required. -/
theorem exists_targetAtlas (hS : IsCompact S)
    (ha : ∀ z ∈ S, ∀ i j, i ≠ j → AxisHistory.Apart (z.1 i) (z.1 j))
    (ho : IsOpen U) (h : ∀ z ∈ S, ∃ D base X, (z.1, T.nominalCuts D base z.1 X) ∈ U ∧
      dist (T.nominalCuts D base z.1 X) z.2 < min τ (T.plan.menuTolerance T.plan.fixed.s)) :
    Nonempty (T.TargetAtlas R A g U τ S) := by
  apply finite_atlas hS
  intro z hz
  obtain ⟨D, base, X, hu, hm⟩ := h z hz
  obtain ⟨c, hd, ε, hε, _, _, _, hs⟩ :=
    T.exists_sharedTargets D base z.1 X R A g (ha z hz) ho hu (sub_pos.mpr hm)
  have hc := (dist_triangle c (T.nominalCuts D base z.1 X) z.2).trans_lt
    (lt_sub_iff_add_lt.mp hd)
  let r := min ε ((min τ (T.plan.menuTolerance T.plan.fixed.s) - dist c z.2) / 2)
  have hr : 0 < r := lt_min hε (half_pos (sub_pos.mpr hc))
  have hr' : r ≤ ε := min_le_left ..
  refine ⟨c, r, hr, ?_, ?_⟩
  · exact lt_sub_iff_add_lt'.mp ((min_le_right ..).trans_lt (half_lt_self (sub_pos.mpr hc)))
  intro q d hq hd'
  obtain ⟨hu', hg, hj, hsep⟩ := hs q d (hq.trans hr') (hd'.trans hr')
  exact ⟨hu', hg, fun j ↦ hr'.trans_lt (hj j), fun l i j hij ↦ hr'.trans_lt (hsep l i j hij)⟩

/-- Uniformity for an arbitrary bounded family of nominal vectors over compact probes.
Limit points need not come from any actual menu. The open constraints must hold even
there. For the unconstrained problem take `U = Set.univ`. -/
theorem exists_boundedTargetAtlas {K : Set ProbePair} {B : ℝ} (hK : IsCompact K)
    (ha : ∀ p ∈ K, ∀ i j, i ≠ j → AxisHistory.Apart (p i) (p j))
    (hb : ∀ z ∈ S, z.1 ∈ K ∧ dist z.2 0 ≤ B)
    (ho : IsOpen U) (hu : closure S ⊆ U) (hτ : 0 < τ) :
    Nonempty (T.TargetAtlas R A g U τ (closure S)) := by
  have hB := hK.prod (isCompact_closedBall (0 : T.CutVector) B)
  have hsub : closure S ⊆ K ×ˢ closedBall 0 B :=
    closure_minimal (fun z hz ↦ hb z hz) hB.isClosed
  apply finite_atlas (hB.of_isClosed_subset isClosed_closure hsub)
  intro z hz
  have ht := lt_min hτ (T.plan.menuTolerance_pos T.plan.fixed.s)
  obtain ⟨c, hd, hg, δ, hδ, hs⟩ := exists_guarded_perturbation R A T.plan.branchCuts
    (fun _ a t ↦ t a.1) (fun _ a ↦ continuous_apply a.1) g
    (SlabPlan.branchCuts_apart (p := T.plan) z.1 (ha _ (hsub hz).1)) ho (hu hz) (half_pos ht)
  have hg' : ∀ᶠ y in 𝓝 (z.1, c), Guarded R A T.plan.branchCuts y.2 := by
    refine eventually_all.mpr fun l ↦ eventually_all.mpr fun i ↦ ?_
    have hc := (BranchCuts.continuous_project i (T.plan.branchCuts.ancestors l i)).comp
      (continuous_snd (X := ProbePair))
    exact ((forbidden R A _).finite_toSet.isClosed.isOpen_compl.preimage hc).mem_nhds (hg l i)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hg')
  let ε := min (min τ (T.plan.menuTolerance T.plan.fixed.s) / 2) (min δ (r / 2))
  have hδ' : ε ≤ δ := (min_le_right ..).trans (min_le_left ..)
  have hr' : ε < r := ((min_le_right ..).trans (min_le_right ..)).trans_lt (half_lt_self hr)
  refine ⟨c, ε, lt_min (half_pos ht) (lt_min hδ (half_pos hr)), ?_, ?_⟩
  · exact (add_lt_add_of_lt_of_le hd (min_le_left ..)).trans_eq (add_halves _)
  intro q d hq hd'
  have hm : (q, d) ∈ ball (z.1, c) r := by
    rw [mem_ball, Prod.dist_eq]
    exact (max_le hq hd').trans_lt hr'
  obtain ⟨⟨hu', hj, hsep⟩, hguard⟩ := hball hm
  exact ⟨hu', hguard, fun j ↦ hδ'.trans_lt (hj j), fun l i j hij ↦ hδ'.trans_lt (hsep l i j hij)⟩

end

/-- All projected levels of the atlas, on both axes and every leaf. -/
def TargetAtlas.levels (M : T.TargetAtlas R A g U τ S) : Bool → Finset ℝ := by
  classical
  exact SecondaryGaps.levels (fun _ : Unit ↦ T.plan.branchCuts)
    (M.cuts.image fun c ↦ ⟨(), c⟩)

/-- Open gaps once for the entire menu. The cut vectors and their neighborhoods stay
fixed as the gap radius decreases. Only the final rounding allowance needs to shrink. -/
theorem TargetAtlas.exists_gaps (M : T.TargetAtlas R A g U τ S) :
    ∃ σ₀ > 0, ∀ σ, 0 < σ → σ ≤ σ₀ → Margins R A M.levels σ ∧
      ∃ ε > 0, ε ≤ M.reserve ∧ ∀ c ∈ M.cuts, Vacant R A M.levels σ ε T.plan.branchCuts c := by
  classical
  let v : T.CutVector → CutTemplate (fun _ : Unit ↦ T.plan.cutKeys.card) := fun c ↦ ⟨(), c⟩
  have hg : ∀ a ∈ M.cuts.image v, Guarded R A T.plan.branchCuts a.cuts := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    exact M.guarded c hc
  obtain ⟨σ₀, h₀, hs⟩ := exists_uniform_gaps (P := fun _ : Unit ↦ T.plan.branchCuts) hg
  refine ⟨σ₀, h₀, fun σ hσ hle ↦ ?_⟩
  obtain ⟨hm, ε, hε, hv⟩ := hs σ hσ hle
  refine ⟨hm, min ε M.reserve, lt_min hε M.pos, min_le_right .., ?_⟩
  intro c hc d hd l i s hi p hp
  have he := min_le_left ε M.reserve
  exact he.trans_lt (hv _ (Finset.mem_image_of_mem v hc) d (hd.trans he) l i s (hi.trans he) p hp)

private theorem span_append (D : CellChart ℕ) (v w : List (ℕ × Bool)) :
    D.span (v ++ w) = D.span v + D.span w := by simp [CellChart.span]

private theorem span_split (D : CellChart ℕ) (v : List (ℕ × Bool)) (i : ℕ) :
    D.span (v.take i) + D.span (v.drop i) = D.span v := by
  rw [← span_append, List.take_append_drop]

private theorem seam_bound (D : CellChart ℕ) (a : ℝ) (v : List (ℕ × Bool)) (i : ℕ) :
    |D.seam a v i| ≤ |a| + D.span v := by
  refine (abs_add_le a (D.span (v.take i))).trans ?_
  rw [abs_of_nonneg (D.span_nonneg _)]
  linarith only [span_split D v i, D.span_nonneg (v.drop i)]

private theorem row_bound (Q : RowPlan ℕ) (h : List Bool) :
    |Q.base h| + Q.chart.span (Q.cells h) ≤
      3 ^ h.length * (|Q.origin| + Q.chart.span (Q.initial.map fun j ↦ (j, true))) := by
  induction h with
  | nil => simp [RowPlan.cells, RowPlan.cuts, RowPlan.steps, RowPlan.base]
  | cons b h ih =>
    rw [Q.base_cons, Q.cells_cons, List.length_cons, pow_succ]
    have h₀ := abs_nonneg (Q.base h)
    have ht := Q.chart.span_nonneg ((Q.cells h).take (Q.index h))
    have hd := Q.chart.span_nonneg ((Q.cells h).drop (Q.index h))
    have hs := span_split Q.chart (Q.cells h) (Q.index h)
    cases b <;> simp only [CellChart.start, orientedFold, Bool.false_eq_true, ↓reduceIte,
      span_append, CellChart.span_reflect]
    · linarith
    have hu := abs_sub (Q.chart.seam (Q.base h) (Q.cells h) (Q.index h))
      (Q.chart.span ((Q.cells h).drop (Q.index h)))
    rw [abs_of_nonneg hd] at hu
    have hv := abs_add_le (Q.base h) (Q.chart.span ((Q.cells h).take (Q.index h)))
    rw [abs_of_nonneg ht] at hv
    unfold CellChart.seam at hu ⊢
    linarith

private theorem end_bound (D : CellChart ℕ) (a : ℝ) (v : List (ℕ × Bool)) (d : ℕ) :
    ∀ e ∈ D.endRows a d v, |e.2| ≤ 2 ^ d * (|a| + D.span v) := by
  induction d generalizing v with
  | zero => simp [CellChart.endRows]
  | succ d ih =>
    intro e he
    rw [CellChart.endRows, List.mem_cons] at he
    rcases he with rfl | he
    · exact (seam_bound D a v _).trans (le_mul_of_one_le_left
        (add_nonneg (abs_nonneg _) (D.span_nonneg _)) (one_le_pow₀ one_le_two))
    have hi := ih _ e he
    rw [span_append, CellChart.span_reflect] at hi
    rw [pow_succ]
    linarith only [hi, mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ d) (abs_nonneg a)]

private theorem column_bound {x H ρ m : ℝ} {cs : List ℝ} (hH : 0 < H)
    (h : RightCuts x H ρ cs m) : ∀ t ∈ cs, |t| ≤ |x| + 2 ^ cs.length * (2 * H) := by
  have haux : m - x + 2 * H ≤ 2 ^ cs.length * (2 * H) ∧ ∀ t ∈ cs, x ≤ t ∧ t ≤ m := by
    induction h with
    | nil => simp
    | @step cs m c h hr hn _ ih =>
      have hxm : x ≤ m := h.extrema.1.2 h.extrema.2.1
      rw [List.length_append, List.length_singleton, pow_succ]
      refine ⟨by linarith only [ih.1, hn], fun t ht ↦ ?_⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact ⟨(ih.2 t ht).1, by linarith only [(ih.2 t ht).2, hr, hxm]⟩
      obtain rfl := List.mem_singleton.mp ht
      constructor <;> linarith
  intro t ht
  obtain ⟨hl, hu⟩ := haux.2 t ht
  rw [abs_le]
  constructor <;> linarith only [hl, hu, haux.1, hH, neg_le_abs x, le_abs_self x]

variable (T)

/-- Joint parameters from partitions with the specified lower and upper endpoints.
Allow every choice of the residue, and even charts varying with the probe. -/
def windowMenus (K : Set ProbePair) (L : ℝ) : Set (ProbePair × T.CutVector) :=
  {z | z.1 ∈ K ∧ ∃ D : CellChart ℕ, ∃ X,
    -L + D.span (T.word.map fun j ↦ (j, true)) = L ∧ z.2 = T.nominalCuts D (-L) z.1 X}

/-- The window endpoint controls every row and end fold. The bounded number of right
folds controls the columns independently of which admissible schedule was chosen. -/
theorem windowMenus_bounded {K : Set ProbePair} (hK : IsCompact K) (L : ℝ) :
    ∃ B, ∀ z ∈ T.windowMenus K L, z.1 ∈ K ∧ dist z.2 0 ≤ B := by
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall 0
  have hr : ∀ᶠ B : ℝ in atTop, ∀ a ∈ T.plan.jobs.toFinset,
      2 ^ T.plan.d * (3 ^ a.1.length * (|-L| + (L + L))) ≤ B :=
    T.plan.jobs.toFinset.eventually_all.mpr fun _ _ ↦ eventually_ge_atTop _
  have hc : ∀ᶠ B : ℝ in atTop, ∀ i,
      C + 2 ^ (T.plan.schedule i).n * (2 * (T.cells i).H) ≤ B :=
    eventually_all.mpr fun _ ↦ eventually_ge_atTop _
  obtain ⟨B, hB, hr', hc'⟩ := ((eventually_ge_atTop 0).and (hr.and hc)).exists
  refine ⟨B, ?_⟩
  rintro ⟨p, v⟩ ⟨hp, D, X, he, hv⟩
  change v = T.nominalCuts D (-L) p X at hv
  subst v
  let Q := T.rows D (-L)
  have row {h u k} (hk : (h, u, k) ∈ T.plan.jobs) :
      2 ^ T.plan.d * (|Q.base h| + D.span (Q.cells h)) ≤ B := by
    have hrh : |Q.base h| + D.span (Q.cells h) ≤ 3 ^ h.length * (|-L| + (L + L)) := by
      have e : Q.chart.span (Q.initial.map fun j ↦ (j, true)) = L + L := by
        change D.span (T.word.map fun j ↦ (j, true)) = L + L
        linarith only [he]
      have hq := row_bound Q h
      rw [e] at hq
      exact hq
    exact (mul_le_mul_of_nonneg_left hrh (by positivity : 0 ≤ (2 : ℝ) ^ T.plan.d)).trans
      (hr' _ (List.mem_toFinset.mpr hk))
  refine ⟨hp, (dist_pi_le_iff hB).mpr fun i ↦ ?_⟩
  change dist (T.nominalCuts D (-L) p X i) (0 : ℝ) ≤ B
  rw [Real.dist_eq, sub_zero]
  obtain ⟨h, k, hk, rfl⟩ : ∃ h k, T.plan.RequestsCut h k ∧ T.plan.cutId h k = i :=
    ⟨_, _, T.plan.originOfCut_spec i⟩
  cases k with
  | zero =>
    obtain ⟨u, j, hj⟩ := hk
    rw [T.nominalCuts_row D (-L) p X hj]
    exact (seam_bound D (Q.base h) (Q.cells h) (Q.index h)).trans
      ((le_mul_of_one_le_left (add_nonneg (abs_nonneg _) (D.span_nonneg _))
        (one_le_pow₀ one_le_two)).trans (row hj))
  | succ j =>
    obtain ⟨u, hu, hj⟩ := hk
    have hlen : j < (T.terminal D (-L) p X h u).length := hj.trans_eq (T.terminal_length ..).symm
    rw [T.nominalCuts_terminal D (-L) p X hu hlen]
    have hm := List.getElem_mem hlen
    unfold terminal at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (end_bound D (Q.base h) (Q.cells h) T.plan.d _ hm).trans (row hu)
    let b := T.winner u
    obtain ⟨t, ht, heq⟩ := List.mem_map.mp hm
    change (false, t) = (T.terminal D (-L) p X h u)[j] at heq
    rw [← heq]
    obtain ⟨m, hs, _⟩ := (T.plan.schedule b).tail (p b).1 X
    have hcol := column_bound (T.cells b).height_pos hs t ht
    rw [(T.plan.schedule b).length] at hcol
    have hd := (dist_le_pi_dist p (0 : ProbePair) b).trans (mem_closedBall.mp (hC hp))
    have hx : |(p b).1| ≤ C := by
      rw [Prod.dist_eq] at hd
      simpa [Real.dist_eq] using (max_le_iff.mp hd).1
    exact hcol.trans ((add_le_add_left hx _).trans (hc' b))

/-- One atlas works for every chart with the given endpoints, including both the row
and abscissa choices on the moving marker cells. No bound on the residue is needed. -/
theorem exists_windowTargetAtlas (R : Finset Run) (A : Bool → Finset ℝ)
    (g : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card) [Finite J]
    {K : Set ProbePair} (hK : IsCompact K)
    (ha : ∀ p ∈ K, ∀ i j, i ≠ j → AxisHistory.Apart (p i) (p j)) (L : ℝ) (hτ : 0 < τ) :
    Nonempty (T.TargetAtlas R A g Set.univ τ (T.windowMenus K L)) := by
  obtain ⟨B, hb⟩ := T.windowMenus_bounded hK L
  obtain ⟨M⟩ := T.exists_boundedTargetAtlas R A g hK ha hb isOpen_univ (Set.subset_univ _) hτ
  exact ⟨⟨M.cuts, M.reserve, M.pos, M.guarded, fun z hz ↦ M.cover z (subset_closure hz)⟩⟩

end StatMech.Tiles.TorusStencil.Pattern
