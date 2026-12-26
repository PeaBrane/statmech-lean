module

public import StatMech.FK.Tiles.CenterTrace
public import StatMech.FK.Tiles.MenuSlabs
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reflection histories of the terminal columns

At each vertical cut the first block of indices keeps the old columns and the second
block reflects them in the same order. This identifies the indices with reflection
bits independently of the coordinates. For a rightward schedule all these histories
pass the incoming side tests, with room for a common perturbation of the seams.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles

open Diagram.Seam Diagram.BoxFrame

variable {d : ℕ} {x x' H ρ m ε δ g : ℝ} {cuts : List ℝ}

/-- Bits in chronological order. The last cut distinguishes the two blocks. -/
def columnBits : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, j =>
    if j < 2 ^ n then Fin.snoc (columnBits n j) false
    else Fin.snoc (columnBits n (j - 2 ^ n)) true

private theorem bits_onto (r : Fin d → Bool) : ∃ j < 2 ^ d, columnBits d j = r := by
  induction d with
  | zero => exact ⟨0, by decide, funext fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨j, hj, he⟩ := ih (Fin.init r)
    rw [pow_succ]
    have h := Fin.snoc_init_self r
    cases hr : r (Fin.last n) <;> rw [hr] at h
    · exact ⟨j, by omega, by rw [columnBits, ite_eq_left hj, he, h]⟩
    refine ⟨j + 2 ^ n, by omega, ?_⟩
    rw [columnBits, ite_eq_right (by omega), Nat.add_sub_cancel, he, h]

/-- Every column index gives one history, even if coordinates happen to coincide. -/
def columnEquiv (x : ℝ) (cuts : List ℝ) :
    Fin (abscissas x cuts).length ≃ (Fin cuts.length → Bool) :=
  Equiv.ofBijective (fun j ↦ columnBits cuts.length j.val) (by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
    · intro r
      obtain ⟨j, hj, he⟩ := bits_onto r
      exact ⟨⟨j, by rwa [length_abscissas]⟩, he⟩
    simp [length_abscissas])

/-- Abscissa obtained by reflecting exactly at the indicated cuts. -/
def columnPos (r : Fin d → Bool) (c : Fin d → ℝ) (x : ℝ) : ℝ :=
  applyMirrors r (fun i a ↦ 2 * c i - a) x

private theorem columnPos_succ (r : Fin (d + 1) → Bool) (c : Fin (d + 1) → ℝ) (x : ℝ) :
    columnPos r c x =
      let a := columnPos (Fin.init r) (Fin.init c) x
      if r (Fin.last d) then 2 * c (Fin.last d) - a else a := by
  rw [columnPos, applyMirrors]
  rfl

/-- The one-coordinate calculation is exactly the all-vertical axis history. -/
theorem position_vertical (r : Fin d → Bool) (c : Fin d → ℝ) (p : ℝ × ℝ) :
    AxisHistory.position (fun _ ↦ true) r c p = (columnPos r c p.1, p.2) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [AxisHistory.position, columnPos_succ]
    change AxisHistory.step true _ _ (AxisHistory.position (fun _ ↦ true) _ _ _) = _
    rw [ih]
    cases hr : r (Fin.last n) <;> rfl

/-- The index is the same for any values of the starting coordinate and cuts.
In particular it is unchanged when a cut is rounded. -/
theorem columnBits_get (x : ℝ) (c : Fin d → ℝ) {j : ℕ} (hj : j < 2 ^ d) :
    (abscissas x (List.ofFn c))[j]? = some (columnPos (columnBits d j) c x) := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    simp [abscissas, columnPos, applyMirrors]
  | succ n ih =>
    have hl : (abscissas x (List.ofFn (Fin.init c))).length = 2 ^ n := by
      rw [length_abscissas, List.length_ofFn]
    rw [List.ofFn_succ', List.concat_eq_append, abscissas_snoc, columnBits, columnPos_succ]
    change (abscissas x (List.ofFn (Fin.init c)) ++ _)[j]? = _
    split
    next h =>
      rw [List.getElem?_append_left (hl.symm ▸ h), ih _ h]
      simp
    next h =>
      rw [pow_succ] at hj
      rw [List.getElem?_append_right (by omega), hl, List.getElem?_map,
        ih _ (by omega)]
      simp
      rfl

/-- Recover the coordinate at the exact list index used by the candidate grid. -/
theorem columnEquiv_get (x : ℝ) (cuts : List ℝ) (j : Fin (abscissas x cuts).length) :
    columnPos (columnEquiv x cuts j) cuts.get x = (abscissas x cuts).get j := by
  have h := columnBits_get x cuts.get (j := j.val) (by rw [← length_abscissas x]; exact j.isLt)
  rw [List.ofFn_get, List.getElem?_eq_getElem j.isLt] at h
  exact (Option.some.inj h).symm

/-- Replace just the column index in the grid by its bits. Selection still uses
the ideal residue, so a perturbed copy never has to pass a new residue test. -/
def Fold.candidateHistoryEquiv {α : Type*} (f g : α → Bool) (A H width x : ℝ)
    (cuts : List ℝ) (k t : ℕ) (w : List α) :
    ↥(Fold.candidateGrid f g A H width x cuts k t w) ≃
      {z : (ℕ × (Fin cuts.length → Bool)) × Bool //
        Fold.selectedMarker f g w = some z.2 ∧
        Fold.Deep (if z.2 then f else g) k (Fold.outerFolds t w) z.1.1 ∧
        ∃ l : ℤ, |columnPos z.1.2 cuts.get x - (A + l * (2 * H))| < width} := by
  refine Equiv.subtypeEquiv
    (((Equiv.refl ℕ).prodCongr (columnEquiv x cuts)).prodCongr (Equiv.refl Bool)) ?_
  rintro ⟨⟨i, j⟩, b⟩
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, columnEquiv_get,
    Fold.mem_candidateGrid]

variable {r : Fin d → Bool} {c c' : Fin d → ℝ}

/-- At every cut, even the incoming column plus the margin is strictly to its left.
The reflection bit takes effect only after this test. -/
def ColumnSurvives (r : Fin d → Bool) (c : Fin d → ℝ) (x δ : ℝ) : Prop :=
  Survives (fun i a ↦ a + δ < c i) (fun i a ↦ 2 * c i - a) r x

private theorem survives_succ {r : Fin (d + 1) → Bool} {c : Fin (d + 1) → ℝ} :
    ColumnSurvives r c x δ ↔
      ColumnSurvives (Fin.init r) (Fin.init c) x δ ∧
      columnPos (Fin.init r) (Fin.init c) x + δ < c (Fin.last d) :=
  Iff.rfl

private theorem columnPos_mem (x : ℝ) (r : Fin d → Bool) (c : Fin d → ℝ) :
    columnPos r c x ∈ abscissas x (List.ofFn c) := by
  obtain ⟨j, hj, rfl⟩ := bits_onto r
  exact List.mem_of_getElem? (columnBits_get x c hj)

private theorem margins_ofFn (h : RightCuts x H ρ cuts m) :
    ∃ δ > 0, ∀ {d : ℕ} {c : Fin d → ℝ}, List.ofFn c = cuts →
      ∀ g ≤ δ, ∀ r, ColumnSurvives r c x g := by
  induction h with
  | nil =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro d c hc g _ r
    have hd : d = 0 := by simpa using congrArg List.length hc
    subst d
    exact True.intro
  | @step cuts m a h hr _ _ ih =>
    obtain ⟨δ, hδ, ih⟩ := ih
    refine ⟨min δ ((a - m) / 2), lt_min hδ (by linarith), ?_⟩
    intro d c hc g hg r
    cases d with
    | zero => exact True.intro
    | succ d =>
      rw [List.ofFn_succ', List.concat_eq_append] at hc
      obtain ⟨hp, ha⟩ := List.append_inj' hc rfl
      have hprev : List.ofFn (Fin.init c) = cuts := hp
      have hlast : c (Fin.last d) = a := List.singleton_inj.mp ha
      refine survives_succ.mpr ⟨ih hprev g (le_min_iff.mp hg).1 _, ?_⟩
      have hm := columnPos_mem x (Fin.init r) (Fin.init c)
      rw [hprev] at hm
      have hle : columnPos (Fin.init r) (Fin.init c) x ≤ m := h.extrema.2.2 hm
      rw [hlast]
      linarith only [hle, hr, (le_min_iff.mp hg).2]

/-- One positive clearance at every prefix for all possible histories. -/
theorem RightCuts.columnMargins (h : RightCuts x H ρ cuts m) :
    ∃ δ > 0, ∀ r, ColumnSurvives r cuts.get x δ := by
  obtain ⟨δ, hδ, hs⟩ := margins_ofFn h
  exact ⟨δ, hδ, hs (List.ofFn_get cuts) δ le_rfl⟩

/-- Each displaced cut costs at most twice its displacement in the abscissa. -/
theorem columnPos_perturb (r : Fin d → Bool) (hc : ∀ i, |c' i - c i| ≤ ε) (x' x : ℝ) :
    |columnPos r c' x' - columnPos r c x| ≤ |x' - x| + 2 * d * ε := by
  simpa only [position_vertical, AxisHistory.pointError, sub_self, abs_zero, add_zero] using
    AxisHistory.position_perturb (fun _ ↦ true) r hc (x', 0) (x, 0)

/-- Stability at every incoming side test, allowing separate initial and cut errors. -/
theorem ColumnSurvives.perturb (h : ColumnSurvives r c x δ)
    (hc : ∀ i, |c' i - c i| ≤ ε) (hg : |x' - x| + 2 * d * ε + g ≤ δ) :
    ColumnSurvives r c' x' g := by
  induction d with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨hs, hl⟩ := survives_succ.mp h
    have hc' : ∀ i, |Fin.init c' i - Fin.init c i| ≤ ε := fun i ↦ hc i.castSucc
    have hε := (abs_nonneg _).trans (hc (Fin.last n))
    rw [Nat.cast_succ] at hg
    refine survives_succ.mpr ⟨ih hs hc' (by linarith only [hε, hg]), ?_⟩
    have hpos := (abs_le.mp (columnPos_perturb (Fin.init r) hc' x' x)).2
    linarith only [hε, hg, hl, hpos, (abs_le.mp (hc (Fin.last n))).1]

/-- Every grid index keeps the same reflection bits under a common positive tolerance.
The incoming columns retain strict clearance and their final coordinates stay close to
their respective original list entries. The schedule may have any finite length. -/
theorem RightCuts.stableColumns (h : RightCuts x H ρ cuts m) :
    ∃ ε > 0, ∀ (x' : ℝ) (c' : Fin cuts.length → ℝ), |x' - x| ≤ ε →
      (∀ i, |c' i - cuts.get i| ≤ ε) → ∀ j : Fin (abscissas x cuts).length,
      let r := columnEquiv x cuts j
      ColumnSurvives r c' x' ε ∧
        |columnPos r c' x' - (abscissas x cuts).get j| ≤ |x' - x| + 2 * cuts.length * ε := by
  obtain ⟨δ, hδ, hs⟩ := h.columnMargins
  let ε := δ / (2 * cuts.length + 2)
  have he : (2 * (cuts.length : ℝ) + 2) * ε = δ := mul_div_cancel₀ _ (by positivity)
  refine ⟨ε, by unfold ε; positivity, ?_⟩
  intro x' c' hx hc j
  refine ⟨(hs _).perturb hc (by linarith only [he, hx]), ?_⟩
  rw [← columnEquiv_get]
  exact columnPos_perturb _ hc _ _

/-- On the integer chart use the scaled center to include the half-mesh offset. -/
theorem scaledCenter_vertical (μ : ℝ) (r : Fin d → Bool) (k : Fin d → ℤ) (p : ℤ × ℤ) :
    (scaledCenter μ (axisTiles (fun _ ↦ true) r k p)).1 =
      columnPos r (fun i ↦ μ * k i) (scaledCenter μ p).1 := by
  rw [scaledCenter_axisTiles, position_vertical]

/-- The strict incoming inequalities imply the integer side tests for the left child
at each vertical seam. -/
theorem ColumnSurvives.integer {μ : ℝ} {k : Fin d → ℤ} {p : ℤ × ℤ}
    (h : ColumnSurvives r (fun i ↦ μ * k i) (scaledCenter μ p).1 δ)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) :
    Survives (orderedSide (fun _ ↦ true) (fun _ ↦ true) (fun _ ↦ false) k)
      (fun i ↦ reflectTile false (k i)) r p := by
  induction d with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨hs, hl⟩ := survives_succ.mp h
    rw [Survives]
    refine ⟨ih (k := Fin.init k) hs, ?_⟩
    let q := axisTiles (fun _ ↦ true) (Fin.init r) (Fin.init k) p
    change q.1 < k (Fin.last n)
    have hq : (scaledCenter μ q).1 + δ < μ * k (Fin.last n) := by
      unfold q
      rw [scaledCenter_vertical]
      exact hl
    have hx : (q.1 : ℝ) + 1 / 2 < k (Fin.last n) :=
      (mul_lt_mul_iff_right₀ hμ).mp ((le_add_of_nonneg_right hδ).trans_lt hq)
    exact_mod_cast (show (q.1 : ℝ) < k (Fin.last n) by linarith)

/-- For any prescribed slab allowance, choose the tolerance before the mesh.
Every sufficiently close integer realization keeps all grid indices on the left
branch and moves their scaled centers by less than this allowance. -/
theorem RightCuts.stableIntegerColumns (h : RightCuts x H ρ cuts m) {R : ℝ} (hR : 0 < R) :
    ∃ ε > 0, ∀ μ > 0, ∀ (p : ℤ × ℤ) (k : Fin cuts.length → ℤ),
      |(scaledCenter μ p).1 - x| ≤ ε → (∀ i, |μ * k i - cuts.get i| ≤ ε) →
      ∀ j : Fin (abscissas x cuts).length,
      let r := columnEquiv x cuts j
      Survives (orderedSide (fun _ ↦ true) (fun _ ↦ true) (fun _ ↦ false) k)
        (fun i ↦ reflectTile false (k i)) r p ∧
      |(scaledCenter μ (axisTiles (fun _ ↦ true) r k p)).1 - (abscissas x cuts).get j| < R := by
  obtain ⟨δ, hδ, hs⟩ := h.columnMargins
  let ε := min δ R / (2 * cuts.length + 2)
  have hε : 0 < ε := by unfold ε; positivity
  have he : (2 * (cuts.length : ℝ) + 2) * ε = min δ R := mul_div_cancel₀ _ (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro μ hμ p k hx hk j
  have hc : ∀ i, |(fun i ↦ μ * k i) i - cuts.get i| ≤ ε := hk
  have hsmall : |(scaledCenter μ p).1 - x| + 2 * cuts.length * ε + ε ≤ min δ R := by
    linarith only [he, hx]
  obtain ⟨hm, hr⟩ := le_min_iff.mp hsmall
  refine ⟨((hs _).perturb hc hm).integer hμ hε.le, ?_⟩
  rw [scaledCenter_vertical, ← columnEquiv_get]
  exact (columnPos_perturb _ hc _ _).trans_lt (by linarith only [hr, hε])

end StatMech.Tiles
