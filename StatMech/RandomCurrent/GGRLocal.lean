module

public import StatMech.RandomCurrent.GGRFK
public import StatMech.RandomCurrent.Box
import Mathlib.Tactic.NormNum

/-! Shrinking two-arm events and averaging over translates in §4. The window
used to test each edge may be different. The observation law is always that
of the entire ambient graph. -/
@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open StatMech.RandomCurrent.Mixing
namespace StatMech.RandomCurrent.GGR

variable {V E : Type*} (G : Network V E) (M : Finset E) (S D : Finset V)

/-- Every exit from the inner window passes through its designated boundary,
as does every outer boundary vertex that is already in the inner window. -/
structure Surrounds (N : Finset E) (U : Finset V) : Prop where
  subset : M ⊆ N
  exit : ∀ e ∈ N, e ∉ M → (G.src e ∈ S → G.src e ∈ D) ∧ (G.dst e ∈ S → G.dst e ∈ D)
  overlap : ∀ x ∈ U, x ∈ S → x ∈ D

variable [Fintype E] [DecidableEq E] {M S D} {N A : Finset E} {U : Finset V}
    (hS : ∀ e ∈ M, G.src e ∈ S ∧ G.dst e ∈ S)

omit [Fintype E] in
include hS in
private theorem shrink_hit (h : Surrounds G M S D N U) {x : V} (hx : x ∈ S)
    (hy : ∃ y ∈ U, G.Linked (N ∩ A) y x) : ∃ d ∈ D, G.Linked (M ∩ A) d x := by
  obtain ⟨y, hy, hlink⟩ := hy
  by_contra hnone
  let f (v : V) := v ∈ S ∧ G.Linked (M ∩ A) v x
  have hf : G.Compatible (N ∩ A) f := by
    intro e he
    obtain ⟨heN, heA⟩ := mem_inter.mp he
    by_cases heM : e ∈ M
    · have heq : G.block (M ∩ A) (G.src e) = G.block (M ∩ A) (G.dst e) :=
        G.edge_linked _ (mem_inter.mpr ⟨heM, heA⟩)
      simp only [f, (hS e heM).1, (hS e heM).2, Network.Linked, heq]
    have heD := h.exit _ heN heM
    exact propext (iff_of_false (fun z ↦ hnone ⟨_, heD.1 z.1, z.2⟩)
      (fun z ↦ hnone ⟨_, heD.2 z.1, z.2⟩))
  have fy : f y := (G.eq_of_compatible _ hf hlink).mpr ⟨hx, rfl⟩
  exact hnone ⟨y, h.overlap y hy fy.1, fy.2⟩

omit [Fintype E] in
include hS in
/-- Shrink any two-arm event to a common observation window. -/
theorem twoArm_shrink {e : E} (he : e ∈ M) (h : Surrounds G M S D N U)
    (ha : e ∈ twoArm G N U (N ∩ A)) : e ∈ twoArm G M D (M ∩ A) := by
  obtain ⟨_, hc, hx, hy, hn⟩ := (mem_twoArm _ _ _ _).mp ha
  have hle : M ∩ A ⊆ N ∩ A := inter_subset_inter h.subset (Subset.refl _)
  exact (mem_twoArm _ _ _ _).mpr ⟨he, fun ht ↦ hc (hle ht),
    shrink_hit G hS h (hS e he).1 hx, shrink_hit G hS h (hS e he).2 hy,
    fun hxy ↦ hn (G.linked_mono _ hle hxy)⟩

include hS in
/-- No translation invariance is needed before taking a limit. -/
theorem translated_sum_le (μ : Weight (Finset E)) {Q : Finset E} (hQ : Q ⊆ M)
    (F : E → Finset E) (B : E → Finset V) (h : ∀ e ∈ Q, Surrounds G M S D (F e) (B e)) :
    (∑ e ∈ Q, event μ (fun A ↦ e ∈ twoArm G (F e) (B e) (F e ∩ A))) ≤
      μ.expect (fun A ↦ ((twoArm G M D (M ∩ A)).card : ℝ)) := by
  simp only [event, Weight.expect_prob]
  rw [sum_comm]
  refine sum_le_sum fun A _ ↦ ?_
  let P (e : E) := e ∈ twoArm G (F e) (B e) (F e ∩ A)
  let _ : DecidablePred P := fun _ ↦ Classical.propDecidable _
  rw [← mul_sum]
  change μ.prob A * (∑ e ∈ Q, if P e then (1 : ℝ) else 0) ≤ _
  rw [sum_boole P]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (μ.prob_nonneg A)
  intro e he
  obtain ⟨he, ha⟩ := mem_filter.mp he
  exact twoArm_shrink G hS (hQ he) (h e he) ha

variable [Fintype V]

/-- Directional sum from §4, still at finite volume. -/
theorem isingFK_translated_sum_le {β L : ℝ} {d : ℕ} {J : E → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hS : ∀ e ∈ M, G.src e ∈ S ∧ G.dst e ∈ S)
    (hβ : 0 < β) (hu : ∀ e ∈ M, J e = β) (hd : 0 < d) (hL : 1 ≤ L)
    (hm : (M.card : ℝ) ≤ d * L ^ d) (hv : (S.card : ℝ) ≤ L ^ d)
    (hn : (D.card : ℝ) ≤ 2 * d * L ^ (d - 1))
    {Q : Finset E} (hQ : Q ⊆ M) (F : E → Finset E) (B : E → Finset V)
    (h : ∀ e ∈ Q, Surrounds G M S D (F e) (B e)) :
    (∑ e ∈ Q, event (isingFK G J hJ) (fun A ↦ e ∈ twoArm G (F e) (B e) (F e ∩ A))) ≤
      2 * (1 / Mixing.openProb β * edgeBound d L) :=
  (translated_sum_le G hS _ hQ F B h).trans (isingFK_twoArm_le_box G hJ hS hβ hu hd hL hm hv hn)

/-- Local convergence to the same probability on each translated event gives
the directional bound. The edge labels may be independent of the ambient graph. -/
theorem directional_limit_le {ι T : Type*} {l : Filter ι} [l.NeBot]
    (Q : Finset T) (hQ : Q.Nonempty) {P : T → ι → ℝ} {p β L : ℝ} {d : ℕ}
    (h : ∀ x ∈ Q, Tendsto (P x) l (𝓝 p))
    (hcount : ∀ᶠ i in l, ∑ x ∈ Q, P x i ≤ 2 * (1 / Mixing.openProb β * edgeBound d L)) :
    p ≤ 2 * (1 / Mixing.openProb β * edgeBound d L) / Q.card := by
  have hb := le_of_tendsto (tendsto_finsetSum Q h) hcount
  rw [le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hQ)), mul_comm]
  simpa only [sum_const, nsmul_eq_mul] using hb

end StatMech.RandomCurrent.GGR

namespace StatMech.RandomCurrent.Box

variable {β : ℝ}

/-- Expected number of two-arm edges in the whole free three-dimensional box. -/
def fkTwoArmCount (hβ : 0 < β) (n : ℕ) : ℝ :=
  (isingFK (graph n) (coupling n β) (fun _ ↦ hβ.le)).expect
    fun A ↦ ((GGR.twoArm (graph n) univ (boundary n) A).card : ℝ)

theorem fkTwoArmCount_le (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    fkTwoArmCount hβ n ≤ 2 * (1 / Mixing.openProb β * GGR.edgeBound 3 n) := by
  have hS (e : Edge n) (_ : e ∈ (univ : Finset (Edge n))) :
      (graph n).src e ∈ (univ : Finset (Vertex n)) ∧
      (graph n).dst e ∈ (univ : Finset (Vertex n)) := ⟨mem_univ _, mem_univ _⟩
  have hb : ((boundary n).card : ℝ) ≤ 2 * 3 * (n : ℝ) ^ (3 - 1 : ℕ) := by
    norm_num
    exact_mod_cast card_boundary_le n
  have h := GGR.isingFK_twoArm_le_box (graph n) (J := coupling n β) (fun _ ↦ hβ.le)
    hS hβ (fun _ _ ↦ rfl) (d := 3) (by decide) (by exact_mod_cast hn)
    (by simp) (by simp) hb
  simpa only [fkTwoArmCount, univ_inter] using h

theorem fkTwoArmCount_div_volume_tendsto (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ fkTwoArmCount hβ n / (n : ℝ) ^ 3) atTop (𝓝 0) := by
  refine GGR.edge_average_tendsto (by decide) tendsto_natCast_atTop_atTop
    (2 * (1 / Mixing.openProb β)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine ⟨?_, by rw [mul_assoc]; exact fkTwoArmCount_le hβ hn⟩
  rw [fkTwoArmCount, Weight.expect_prob]
  exact sum_nonneg fun A _ ↦ mul_nonneg (Weight.prob_nonneg _ _) (Nat.cast_nonneg _)

end StatMech.RandomCurrent.Box
