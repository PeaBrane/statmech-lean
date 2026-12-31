module

public import StatMech.SpinGlass.PowerLaw.MetricData
import Mathlib.Tactic.Choose

/-!
# Nested partitions from metric covers

Cover step in the proof of Theorem 1 of Pei, *Power-law spin-glass order on positive-density
sets without moment assumptions*. We retain one representative per child instead of carrying
centers across scales. A factor of four between consecutive radii pays for this choice.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.SpinGlass.PowerLaw.Metric

variable {V : Type*} [Fintype V] [DecidableEq V] {P C : Blocks V}

private theorem block_at (hp : Partition P) (i : V) : ∃ A ∈ P, i ∈ A := by
  have hi : i ∈ P.biUnion id := by rw [hp.full]; exact mem_univ i
  exact mem_biUnion.mp hi

omit [Fintype V] in
private theorem mem_below_iff {A I : Finset V} :
    A ∈ below C I ↔ A ∈ C ∧ A ⊆ I := mem_filter

private theorem refines_of_saturated (hc : Partition C) (hp : Partition P)
    (hs : ∀ I ∈ P, ∀ A ∈ C, ∀ i ∈ I, i ∈ A → A ⊆ I) : Refines C P := by
  refine ⟨hc, hp, ?_, ?_, ?_⟩
  · intro I hI
    ext i
    constructor
    · intro hi
      obtain ⟨A, hA, hiA⟩ := mem_biUnion.mp hi
      exact (mem_below_iff.mp hA).2 hiA
    · intro hi
      obtain ⟨A, hA, hiA⟩ := block_at hc i
      exact mem_biUnion.mpr ⟨A, mem_below_iff.mpr ⟨hA, hs I hI A hA i hi hiA⟩, hiA⟩
  · ext A
    constructor
    · intro hA
      obtain ⟨I, -, hAI⟩ := mem_biUnion.mp hA
      exact (mem_below_iff.mp hAI).1
    · intro hA
      obtain ⟨i, hiA⟩ := hc.inhabited A hA
      obtain ⟨I, hI, hi⟩ := block_at hp i
      exact mem_biUnion.mpr ⟨I, hI, mem_below_iff.mpr ⟨hA, hs I hI A hA i hi hiA⟩⟩
  · intro I hI J hJ hne
    refine disjoint_left.mpr ?_
    intro A hAI hAJ
    obtain ⟨hA, hi⟩ := mem_below_iff.mp hAI
    obtain ⟨i, hiA⟩ := hc.inhabited A hA
    exact disjoint_left.mp (hp.separate hI hJ hne) (hi hiA) ((mem_below_iff.mp hAJ).2 hiA)

private theorem fiber_partition (c : V → V) (S : Finset V) (hc : ∀ i, c i ∈ S) :
    ∃ P : Blocks V, Partition P ∧ P.card ≤ S.card ∧ ∀ I ∈ P, ∃ k, ∀ i, i ∈ I ↔ c i = k := by
  let B : V → Finset V := fun k ↦ univ.filter (fun i ↦ c i = k)
  have hB : ∀ i k, i ∈ B k ↔ c i = k := by simp [B]
  have hsub : univ.image c ⊆ S := by
    intro k hk
    obtain ⟨i, -, rfl⟩ := mem_image.mp hk
    exact hc i
  refine ⟨(univ.image c).image B, ⟨?_, ?_, ?_⟩, card_image_le.trans (card_le_card hsub), ?_⟩
  · intro I hI
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hI
    obtain ⟨i, -, rfl⟩ := mem_image.mp hk
    exact ⟨i, (hB _ _).mpr rfl⟩
  · intro I hI J hJ hne
    obtain ⟨k, -, rfl⟩ := mem_image.mp (mem_coe.mp hI)
    obtain ⟨l, -, rfl⟩ := mem_image.mp (mem_coe.mp hJ)
    refine disjoint_left.mpr ?_
    intro i hi hj
    exact hne (congrArg B (((hB i k).mp hi).symm.trans ((hB i l).mp hj)))
  · apply eq_univ_of_forall
    intro i
    exact mem_biUnion.mpr ⟨B (c i), mem_image_of_mem B (mem_image_of_mem c (mem_univ i)),
      (hB _ _).mpr rfl⟩
  · intro I hI
    obtain ⟨k, -, rfl⟩ := mem_image.mp hI
    exact ⟨k, fun i ↦ hB i k⟩

variable {d H t : ℝ} [MetricSpace V]

private theorem frame_of_representatives [Nonempty V] (h : Geometry V d H) (hH : 1 ≤ H)
    (ht : 0 ≤ t) (htn : t ≤ log (pop V)) (f : V → V) {w : ℝ}
    (hd : ∀ i, dist i (f i) ≤ w) (hw : 2 * (w + exp (t / d)) ≤ (H + 4) * exp (t / d)) :
    ∃ P : Blocks V, Frame P d H t ∧ (t = log (pop V) → P = {univ}) ∧
      ∀ I ∈ P, ∀ i ∈ I, ∀ j, f i = f j → j ∈ I := by
  by_cases hroot : t = log (pop V)
  · subst t
    have hn : 0 < pop V := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨{univ}, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun _ ↦ rfl, ?_⟩
    · simp
    · simp
    · exact singleton_biUnion
    · rw [card_singleton, Nat.cast_one, exp_log hn, mul_div_cancel_right₀ _ hn.ne']
      exact hH
    · intro I hI
      obtain rfl := mem_singleton.mp hI
      intro i hi j hj
      exact (h.diam i hi j hj).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
    · simp
  obtain ⟨S, hS, hcover⟩ := h.cover t ht htn
  choose g hg hgdist using hcover
  let c : V → V := fun i ↦ g (f i)
  obtain ⟨P, hp, hcard, hfiber⟩ := fiber_partition c S (fun i ↦ hg (f i))
  have hdist (i : V) : dist i (c i) ≤ w + exp (t / d) :=
    (dist_triangle i (f i) (c i)).trans (add_le_add (hd i) (hgdist (f i)))
  refine ⟨P, ⟨hp, (Nat.cast_le.mpr hcard).trans hS, ?_⟩, fun he ↦ (hroot he).elim, ?_⟩
  · intro I hI i hi j hj
    obtain ⟨k, hk⟩ := hfiber I hI
    have hi' := hdist i
    have hj' := hdist j
    rw [(hk i).mp hi] at hi'
    rw [(hk j).mp hj] at hj'
    rw [two_mul] at hw
    exact (dist_triangle_right i j k).trans ((add_le_add hi' hj').trans hw)
  · intro I hI i hi j he
    obtain ⟨k, hk⟩ := hfiber I hI
    exact (hk j).mpr ((congrArg g he.symm).trans ((hk i).mp hi))

/-- At the last scale each site is its own representative. -/
theorem last_frame [Nonempty V] (h : Geometry V d H) (hH : 1 ≤ H)
    (ht : 0 ≤ t) (htn : t ≤ log (pop V)) :
    ∃ P : Blocks V, Frame P d H t ∧ (t = log (pop V) → P = {univ}) := by
  have hw : 2 * (0 + exp (t / d)) ≤ (H + 4) * exp (t / d) := by
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  obtain ⟨P, hp, hroot, -⟩ := frame_of_representatives h hH ht htn id (by simp) hw
  exact ⟨P, hp, hroot⟩

/-- Assign every child as a whole to the covering center of a point in that child. -/
theorem lift_frame [Nonempty V] (h : Geometry V d H) (hH : 1 ≤ H)
    (ht : 0 ≤ t) (htn : t ≤ log (pop V)) {x : ℝ} (hc : Frame C d H x)
    (hx : 4 * exp (x / d) ≤ exp (t / d)) :
    ∃ P : Blocks V, Frame P d H t ∧ (t = log (pop V) → P = {univ}) ∧ Refines C P := by
  choose A hA hi using block_at hc.toPartition
  choose! r hr using (show ∀ B ∈ C, ∃ j, j ∈ B from hc.inhabited)
  have heq (B : Finset V) (hB : B ∈ C) (i : V) (hiB : i ∈ B) : A i = B := by
    by_contra hne
    exact disjoint_left.mp (hc.separate (hA i) hB hne) (hi i) hiB
  let f : V → V := fun i ↦ r (A i)
  have hd (i : V) : dist i (f i) ≤ (H + 4) * exp (x / d) :=
    hc.width _ (hA i) i (hi i) _ (hr _ (hA i))
  have hw : 2 * ((H + 4) * exp (x / d) + exp (t / d)) ≤ (H + 4) * exp (t / d) := by
    have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ H + 4 by linarith)
    have h₂ := mul_nonneg (show 0 ≤ H by linarith) (exp_pos (t / d)).le
    linarith
  obtain ⟨P, hp, hroot, hs⟩ := frame_of_representatives h hH ht htn f hd hw
  refine ⟨P, hp, hroot, refines_of_saturated hc.toPartition hp.toPartition ?_⟩
  intro I hI B hB i hiI hiB j hjB
  exact hs I hI i hiI j (congrArg r ((heq B hB i hiB).trans (heq B hB j hjB).symm))

end StatMech.SpinGlass.PowerLaw.Metric
