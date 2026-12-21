module

public import StatMech.CMR.PinShift
public import Mathlib.Data.List.Basic

/-!
# Finite walk bounds for sequential pinning

Walks move only among the unexposed sites and stop on reaching a future pin. Assigning
the full cap to walks still in progress at the cutoff gives a decreasing sequence of
supersolutions. Assigning zero to those walks gives an explicit error estimate.
-/
@[expose] public section
noncomputable section
open Finset Real

namespace StatMech.CMR.SequentialForcing

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : Network V E) (K : E → ℝ)
  {F P : Finset V} {ρ c : ℝ}

/-- Full non-loop row sums, counting parallel edges with multiplicity. -/
def WalkRows (ρ : ℝ) : Prop :=
  ∀ x, (∑ e ∈ futureEdges G ∅ x, tanh (K e)) ≤ ρ

/-- Only unexposed, unpinned rows are needed by the walk recursion. -/
def FreeWalkRows (F P : Finset V) (ρ : ℝ) : Prop :=
  ∀ x ∉ F, x ∉ P → (∑ e ∈ futureEdges G F x, tanh (K e)) ≤ ρ

omit [Fintype E] in
private theorem weight_nonneg (hK : ∀ e, 0 ≤ K e) (e : E) : 0 ≤ tanh (K e) := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr (hK e)) (cosh_pos _).le

theorem WalkRows.free (hK : ∀ e, 0 ≤ K e) (hrow : WalkRows G K ρ) (F P : Finset V) :
    FreeWalkRows G K F P ρ := by
  intro x _ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ ↦ weight_nonneg K hK e))
    (hrow x)
  exact fun e he ↦ mem_filter.mpr ⟨(mem_filter.mp he).1, notMem_empty _⟩

/-- A first hit pays `c`. At depth zero an unpinned endpoint pays the terminal value `b`.
Taking `b = c` starts the recursion at the constant function `c`. -/
def walkIter (F P : Finset V) (c b : ℝ) : ℕ → V → ℝ
  | 0, x => if x ∈ P then c else b
  | n + 1, x =>
    if x ∈ P then c
    else ∑ e ∈ futureEdges G F x, tanh (K e) * walkIter F P c b n (otherSite G x e)

@[simp] theorem walkIter_pin (F : Finset V) (c b : ℝ) (n : ℕ) {x : V} (hx : x ∈ P) :
    walkIter G K F P c b n x = c := by
  cases n <;> simp [walkIter, hx]

@[simp] theorem walkIter_cap_zero (F P : Finset V) (c : ℝ) (x : V) :
    walkIter G K F P c c 0 x = c := by
  simp [walkIter]

/-- Extending the cutoff replaces the terminal cap by at most a row sum times the cap.
The inequality propagates through the nonnegative weights. -/
theorem walkIter_cap_succ_le (hK : ∀ e, 0 ≤ K e) (hrow : FreeWalkRows G K F P ρ)
    (hρ : ρ ≤ 1) (hc : 0 ≤ c) (n : ℕ) :
    ∀ x ∉ F, walkIter G K F P c c (n + 1) x ≤ walkIter G K F P c c n x := by
  induction n with
  | zero =>
    intro x hx
    rw [walkIter_cap_zero, walkIter]
    split
    · exact le_rfl
    next hp =>
      simp only [walkIter_cap_zero, ← sum_mul]
      exact mul_le_of_le_one_left hc ((hrow x hx hp).trans hρ)
  | succ n ih =>
    intro x _
    by_cases hp : x ∈ P
    · simp [hp]
    rw [walkIter, ite_eq_right hp]
    conv_rhs => rw [walkIter, ite_eq_right hp]
    exact sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left
      (ih _ (mem_filter.mp he).2) (weight_nonneg K hK e)

/-- Every finite cutoff already gives a supersolution. -/
theorem walkIter_supersolution (hK : ∀ e, 0 ≤ K e) (hrow : FreeWalkRows G K F P ρ)
    (hρ : ρ < 1) (hc : 0 ≤ c) (n : ℕ) :
    FreeSiteSupersolution G K F P (walkIter G K F P c c n) := by
  intro x hx hp
  refine ⟨(hrow x hx hp).trans_lt hρ, ?_⟩
  have hu := walkIter_cap_succ_le G K hK hrow hρ.le hc n x hx
  rwa [walkIter, ite_eq_right hp] at hu

/-- Changing the terminal payoff from zero to the full cap costs at most `c * ρ ^ n`.
The two iterations agree at pins, so the bound charges only unfinished walks. -/
theorem walkIter_tail (hK : ∀ e, 0 ≤ K e) (hrow : FreeWalkRows G K F P ρ)
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (n : ℕ) :
    ∀ x ∉ F, walkIter G K F P c c n x - walkIter G K F P c 0 n x ∈
      Set.Icc (0 : ℝ) (c * ρ ^ n) := by
  induction n with
  | zero =>
    intro x _
    by_cases hp : x ∈ P <;> simp [walkIter, hp, hc]
  | succ n ih =>
    intro x hx
    by_cases hp : x ∈ P
    · simp [hp, mul_nonneg hc (pow_nonneg hρ (n + 1))]
    rw [walkIter, walkIter, ite_eq_right hp, ite_eq_right hp, ← sum_sub_distrib]
    constructor
    · refine sum_nonneg fun e he ↦ ?_
      rw [← mul_sub]
      exact mul_nonneg (weight_nonneg K hK e) (ih _ (mem_filter.mp he).2).1
    calc
      _ ≤ ∑ e ∈ futureEdges G F x, tanh (K e) * (c * ρ ^ n) := by
        refine sum_le_sum fun e he ↦ ?_
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (ih _ (mem_filter.mp he).2).2 (weight_nonneg K hK e)
      _ ≤ c * ρ ^ (n + 1) := by
        rw [← sum_mul, pow_succ, ← mul_assoc c, mul_comm (c * ρ ^ n)]
        exact mul_le_mul_of_nonneg_right (hrow x hx hp) (mul_nonneg hc (pow_nonneg hρ n))

/-- The first step out of `i` has weight `K e`, subsequent steps have weight `tanh (K e)`.
After that first step a return to `i` is forbidden. -/
def walkSplitBound (A : Finset V) (c b : ℝ) (n : ℕ) (p : List V) (i : V) (l : List V) : ℝ :=
  ∑ e ∈ futureEdges G p.toFinset i, K e *
    walkIter G K (insert i p.toFinset) (l.toFinset ∩ A) c b n (otherSite G i e)

/-- The cutoff bound extracted from the first occurrence of `i` in the order.
Pins and absent sites incur no charge. -/
def walkBound (A : Finset V) (L : List V) (c : ℝ) (n : ℕ) (i : V) : ℝ :=
  if i ∈ A ∨ i ∉ L then 0
  else walkSplitBound G K A c c n (L.take (L.idxOf i)) i (L.drop (L.idxOf i)).tail

theorem walkBound_split (A : Finset V) {L : List V} (hl : L.Nodup) (c : ℝ) (n : ℕ)
    {p l : List V} {i : V} (he : L = p ++ i :: l) (ha : i ∉ A) :
    walkBound G K A L c n i = walkSplitBound G K A c c n p i l := by
  subst L
  have hi : i ∉ p := fun h ↦ List.disjoint_left.mp hl.disjoint h (by simp)
  simp [walkBound, ha, List.idxOf_append_of_notMem hi]

private theorem endpoint_free {D : Finset V} {i : V} {e : E} (he : e ∈ futureEdges G D i) :
    otherSite G i e ∉ insert i D := by
  obtain ⟨he', hf⟩ := mem_filter.mp he
  exact fun hx ↦ (mem_insert.mp hx).elim (otherSite_ne G i he') hf

/-- The explicit site bound decreases with the walk cutoff. -/
theorem walkBound_succ_le (hK : ∀ e, 0 ≤ K e) (A : Finset V) (L : List V)
    (hrow : WalkRows G K ρ) (hρ : ρ ≤ 1) (hc : 0 ≤ c) (n : ℕ) :
    walkBound G K A L c (n + 1) ≤ walkBound G K A L c n := by
  intro i
  unfold walkBound
  split
  · exact le_rfl
  exact sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left
    (walkIter_cap_succ_le G K hK (hrow.free G K hK _ _) hρ hc n _ (endpoint_free G he))
    (hK e)

/-- At a nonpin query the error over counting just the first hits within `n + 1` steps
is at most the sum of the first-step couplings times the remaining geometric tail. -/
theorem walkBound_tail (hK : ∀ e, 0 ≤ K e) (A : Finset V) {L : List V} (hl : L.Nodup)
    (n : ℕ) {p l : List V} {i : V} (he : L = p ++ i :: l) (ha : i ∉ A)
    (hrow : FreeWalkRows G K (insert i p.toFinset) (l.toFinset ∩ A) ρ)
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c) :
    walkBound G K A L c n i - walkSplitBound G K A c 0 n p i l ∈
      Set.Icc (0 : ℝ) ((∑ e ∈ futureEdges G p.toFinset i, K e) * (c * ρ ^ n)) := by
  have ht := walkIter_tail G K hK hrow hρ hc n
  rw [walkBound_split G K A hl c n he ha, walkSplitBound, walkSplitBound,
    ← sum_sub_distrib, sum_mul]
  constructor
  · refine sum_nonneg fun e he' ↦ ?_
    rw [← mul_sub]
    exact mul_nonneg (hK e) (ht _ (endpoint_free G he')).1
  refine sum_le_sum fun e he' ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (ht _ (endpoint_free G he')).2 (hK e)

/-- Split-specific row bounds suffice. The prescribed site caps only have to be
dominated at the future pins, and `B` need only dominate the explicit walk costs. -/
theorem pinSupersolutionWith_of_walkSplitBound (hK : ∀ e, 0 ≤ K e) (A : Finset V)
    (B C : V → ℝ) (L : List V) (hρ : ρ < 1) (hc : 0 ≤ c) (n : ℕ)
    (hs : ∀ (p : List V) (i : V) (l : List V), L = p ++ i :: l → i ∉ A →
      FreeWalkRows G K (insert i p.toFinset) (l.toFinset ∩ A) ρ ∧
      (∀ x ∈ l.toFinset ∩ A, C x ≤ c) ∧ walkSplitBound G K A c c n p i l ≤ B i) :
    PinSupersolutionWith G K A B C L := by
  intro p i l he ha
  obtain ⟨hrow, hC, hB⟩ := hs p i l he ha
  refine ⟨_, ?_, walkIter_supersolution G K hK hrow hρ hc n, hB⟩
  intro x hx
  rw [walkIter_pin G K _ _ _ _ hx]
  exact hC x hx

/-- Explicit supersolution for every cutoff, using one full-graph row sum bound. -/
theorem pinSupersolutionWith_walkBound (hK : ∀ e, 0 ≤ K e) (A : Finset V) (L : List V)
    (hl : L.Nodup) {ρ c : ℝ} (hrow : WalkRows G K ρ) (hρ : ρ < 1) (hc : 0 ≤ c) (n : ℕ) :
    PinSupersolutionWith G K A (walkBound G K A L c n) (fun _ ↦ c) L := by
  apply pinSupersolutionWith_of_walkSplitBound G K hK A _ _ L hρ hc n
  intro p i l he ha
  exact ⟨hrow.free G K hK _ _, fun _ _ ↦ le_rfl, (walkBound_split G K A hl c n he ha).ge⟩

end StatMech.CMR.SequentialForcing
