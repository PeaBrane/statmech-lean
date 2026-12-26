module

public import StatMech.FK.Tiles.LatticeReadout
public import StatMech.FK.Tiles.LocalCuts
public import StatMech.FK.Tiles.CompactTargets

/-!
# The same integer cuts realize both sets of tolerances

The nominal menu controls survival. A small shift of its cuts separates
diagonal times. On the torus the seam records only a residue class, so two
witnesses for closeness must first be identified in the integer chart.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.TorusStencil.Pattern
open Fold Diagram Diagram.BoxFrame Diagram.Seam SecondaryGaps

variable {M n K s : ℕ} {lam c₀ base X ε η gap τ : ℝ} {T : Pattern lam c₀}
  {D : CellChart ℕ} {p probe : ProbePair} {q : List Bool} {u : List ℕ}
  {c : List Bool → ℤ} {cs : List (BoxFrame.Seam M × Bool)} {v : T.CutVector}

private def reads (n : ℕ) (ε : ℝ) (x : ℝ) (z : ZMod M) : Prop :=
  ∃ k : ℤ, |(n : ℝ)⁻¹ * k - x| ≤ ε ∧ z = key M true k

private theorem reads_rows {a : List Bool → ℝ}
    (h : ∀ e ∈ RowPlan.steps q, |(c e.2 : ℝ) / n - a e.2| ≤ ε) :
    List.Forall₂ (reads n ε) ((RowPlan.steps q).map fun e ↦ a e.2)
      ((branchCuts (rowSeams M c) q).map fun z ↦ z.1.2) := by
  induction q with
  | nil => exact .nil
  | cons b q ih =>
    rw [RowPlan.steps, branchCuts, List.map_append, List.map_append]
    refine List.rel_append (ih fun e he ↦ h e (by simp [RowPlan.steps, he])) ?_
    refine .cons ⟨c q, ?_, rfl⟩ .nil
    rw [mul_comm, ← div_eq_mul_inv]
    exact h (b, q) (by simp [RowPlan.steps])

private theorem reads_ends {xs : List (Bool × ℝ)} (h : Follows n ε xs cs) :
    List.Forall₂ (reads n ε) (xs.map Prod.snd) (cs.map fun z ↦ z.1.2) := by
  induction h with
  | nil => exact .nil
  | cons hz _ ih =>
    obtain ⟨k, hk, rfl⟩ := hz
    exact .cons ⟨k, by rwa [mul_comm, ← div_eq_mul_inv], rfl⟩ ih

private theorem inside_chart (hn : 0 < n) {w : ℤ} {x : ℝ}
    (near : |(n : ℝ)⁻¹ * w - x| ≤ ε) (size : |x| + ε ≤ (n : ℝ)⁻¹ * K) :
    |w| ≤ K := by
  have h : |(n : ℝ)⁻¹ * w| ≤ (n : ℝ)⁻¹ * K := by
    linarith only [abs_sub_abs_le_abs_sub ((n : ℝ)⁻¹ * w) x, near, size]
  rw [abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ)⁻¹)] at h
  exact_mod_cast (mul_le_mul_iff_right₀ (by positivity : 0 < (n : ℝ)⁻¹)).mp h

private theorem same_cuts {xs : List ℝ} {ks : List ℤ}
    (hn : 0 < n) (hm : 2 * K < M) (hk : ∀ k ∈ ks, |k| ≤ (K : ℤ))
    (hx : ∀ x ∈ xs, |x| + ε ≤ (n : ℝ)⁻¹ * K)
    (h : List.Forall₂ (reads n ε) xs (ks.map (key M true))) :
    List.Forall₂ (fun x k ↦ |(n : ℝ)⁻¹ * (k : ℤ) - (x : ℝ)| ≤ ε) xs ks := by
  induction ks generalizing xs with
  | nil => cases h; exact .nil
  | cons k ks ih =>
    cases h with
    | @cons x _ _ _ hz tail =>
      obtain ⟨w, hw, e⟩ := hz
      have h₁ := inside_chart hn hw (hx _ List.mem_cons_self)
      have h₂ := hk k List.mem_cons_self
      have eq : (k : ZMod M) = (w : ZMod M) := by simpa [key] using e
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub k w M).mp eq
      rw [abs_le] at h₁ h₂
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      have : w = k := by omega
      subst w
      exact .cons hw (ih (fun i hi ↦ hk i (List.mem_cons_of_mem _ hi))
        (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)) tail)

/-- The shifted cuts on this path, in the order in which they are used. -/
def shifted (T : Pattern lam c₀) (D : CellChart ℕ) (base : ℝ) (v : T.CutVector)
    (q : List Bool) (u : List ℕ) : List ℝ :=
  ((RowPlan.steps q).map fun z ↦ T.sharedRow D base v z.2) ++
    (T.sharedPath v q u).map Prod.snd

/-- Once a common chart fits in half a period, the actual rounded cuts
supply the shared vector needed by the lattice readout. -/
theorem TargetPatch.pathTests {J : Type*} {R : Finset Run} {A : Bool → Finset ℝ}
    {g : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card} {U : Set (ProbePair × T.CutVector)}
    (patch : T.TargetPatch R A g U τ (p, T.nominalCuts D base p X) v ε)
    (ht : (T.rows D base).Realizes s) (job : (q, u, none) ∈ T.plan.jobs)
    (hr : CloseRows (T.rows D base) (T.sharedRow D base v) n ε c)
    (hf : Follows n ε (T.sharedPath v q u) cs)
    (hp : dist probe p ≤ ε) (hg : 2 * gap ≤ ε) (hn : 0 < n) (hm : 2 * K < M)
    (row : ∀ x ∈ T.markerRows D base q, |x.2| + η ≤ (n : ℝ)⁻¹ * K)
    (col : ∀ x ∈ T.markerCuts p X u, |x| + η ≤ (n : ℝ)⁻¹ * K)
    (moves : ∀ x ∈ T.shifted D base v q u, |x| + ε ≤ (n : ℝ)⁻¹ * K) :
    T.PathTests D base p X q u job n K η gap probe (branchCuts (rowSeams M c) q ++ cs) := by
  intro right a b _ ha hb path
  have hA i := inside_chart hn (ha i) (row _ (List.get_mem _ _))
  have hB i := inside_chart hn (hb i) (col _ (List.get_mem _ _))
  have hk : ∀ k ∈ List.ofFn a ++ List.ofFn b, |k| ≤ (K : ℤ) := by
    intro k h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact hA i
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact hB i
  have hs : List.Forall₂ (reads n ε) (T.shifted D base v q u)
      ((branchCuts (rowSeams M c) q ++ cs).map fun z ↦ z.1.2) := by
    rw [List.map_append]
    refine List.rel_append (reads_rows ?_) (reads_ends hf)
    intro e he
    obtain ⟨w, j, hw⟩ := ht.ancestors (q, u, none) job e he
    exact hr (e.2, w, some j) hw
  have eq : (branchCuts (rowSeams M c) q ++ cs).map (fun z ↦ z.1.2) =
      (List.ofFn a ++ List.ofFn b).map (key M true) := by
    rw [path, ← List.ofFn_fin_append, List.map_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    cases i using Fin.addCases <;> simp [Function.comp, latticeCuts]
  rw [eq] at hs
  obtain ⟨e, he, coords⟩ := T.extendRoundedCuts D base p X job (dist_nonneg.trans hp) a b
    (same_cuts hn hm hk moves hs)
  have sep := (patch.stable probe e hp he).2.2.2
  exact ⟨hA, hB, e, fun l i j hij ↦ hg.trans_lt (sep l i j hij), coords⟩

end StatMech.Tiles.TorusStencil.Pattern
