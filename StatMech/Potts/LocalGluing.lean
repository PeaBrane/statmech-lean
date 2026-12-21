module

public import StatMech.Potts.WiredAnnuli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Cancelling the last-scale arm costs

Use fixed exterior edge sets at radii 2v and 4v. At radius v the two
local tests are the arm from zero and the arm from the inner disc.
The cost of the former relative to the latter cancels between the
failed history and the inverse root bound. No positive lower bound
uniform in v on the probability of the arm from zero is needed.
-/
@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace StatMech.ThreeState.SquareBox.Increasing
open Reveal SpinExhaustion

variable {m : ℕ} {u v R S a η ε : ℝ}

/-- Edges missing the open disc. -/
def beyond (r : ℝ) (m : ℕ) : Finset (Edge m) :=
  univ.filter fun e ↦ (net m).src e ∉ disc r m ∧ (net m).dst e ∉ disc r m

theorem beyond_anti (m : ℕ) : Antitone (fun r ↦ beyond r m) := by
  intro r s hrs e he
  obtain ⟨_, hs, hd⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _, fun h ↦ hs (lt_of_lt_of_le h hrs),
    fun h ↦ hd (lt_of_lt_of_le h hrs)⟩

/-- Two local laws, with no dependence on either distant target. -/
structure Band (m : ℕ) (v : ℝ) where
  pos : 0 < v
  free : 0 < event (squareFK m) (shutEdges (beyond (4*v) m))
  wired : 0 < event (squareFK m) (openEdges (beyond (2*v) m))

namespace Band

theorem open_pos (D : Finset (Edge m)) : 0 < event (squareFK m) (openEdges D) := by
  rw [event_sum]
  apply sum_pos'
  · intro A _
    split
    · exact Weight.prob_nonneg _ _
    exact le_rfl
  refine ⟨D, mem_univ _, ?_⟩
  rw [ite_eq_left (show openEdges D D from Finset.Subset.refl _), Weight.prob]
  apply mul_pos (inv_pos.mpr (squareFK m).total_pos)
  exact mul_pos (Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by norm_num))
    (pow_pos (by norm_num) _)

theorem of_pos (m : ℕ) (hv : 0 < v) : Band m v := ⟨hv, shut_pos _, open_pos _⟩

variable (B : Band m v)

def low := condition (squareFK m) _ B.free

def high := condition (squareFK m) _ B.wired

include B in
theorem nested : beyond (4*v) m ⊆ beyond (2*v) m :=
  beyond_anti m (by have := B.pos; linarith)

/-- W(P) ≤ a F(P ∩ G), where G is a common local gluing event. -/
def Comparison (a : ℝ) (G P : Finset (Edge m) → Prop) : Prop :=
  0 < event B.low (fun A ↦ P A ∧ G A) ∧
    event B.high P ≤ a * event B.low (fun A ↦ P A ∧ G A)

theorem comparison_of_fkg {P G : Finset (Edge m) → Prop} {c δ : ℝ}
    (hp : Monotone P) (hg : Monotone G) (hc : 0 ≤ c) (hd : 0 < δ)
    (hP : 0 < event B.low P) (hG : δ ≤ event B.low G)
    (hw : event B.high P ≤ c * event B.low P) : B.Comparison (c / δ) G P := by
  let D := beyond (4*v) m
  have hl : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  have ho : OrderedHistories (shutEdges D) (shutEdges D) :=
    OrderedHistories.fixed D (Finset.Subset.refl ∅)
  have hk : LatticeLaw B.low := by
    have h := hl.under ho B.free B.free
    have hf : @Holley (Edge m) (fun _ _ ↦ Classical.propDecidable _) _ B.low B.low := by
      convert! h using 1
    exact hf
  have hfg : event B.low P * δ ≤ event B.low (fun A ↦ P A ∧ G A) :=
    (mul_le_mul_of_nonneg_left hG hP.le).trans (sub_nonneg.mp (hk.cov_nonneg hp hg))
  refine ⟨(mul_pos hP hd).trans_le hfg, hw.trans ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_assoc]
  exact mul_le_mul_of_nonneg_left hfg hc

end Band

/-- These tests only go to v, even when the two distant targets vary. -/
structure LocalGluing (m : ℕ) (u v a : ℝ) extends Band m v where
  radius : 0 < u ∧ u < v
  cost : 0 ≤ a
  glue : Finset (Edge m) → Prop
  increasing : Monotone glue
  support : ∀ A, glue A ↔ glue (A \ beyond (4*v) m)
  point_cmp : toBand.Comparison a glue ((point v).atBox m)
  disc_cmp : toBand.Comparison a glue ((cross u v).atBox m)

namespace LocalGluing
variable (L : LocalGluing m u v a)

/-- One gluing probability and two local boundary comparisons suffice. -/
def of_fkg (B : Band m v) (hu : 0 < u) (hv : u < v)
    (G : Finset (Edge m) → Prop) (hg : Monotone G)
    (hs : ∀ A, G A ↔ G (A \ beyond (4*v) m))
    {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 < δ) (hG : δ ≤ event B.low G)
    (hx : 0 < event B.low ((point v).atBox m))
    (wx : event B.high ((point v).atBox m) ≤ c * event B.low ((point v).atBox m))
    (wy : event B.high ((cross u v).atBox m) ≤ c * event B.low ((cross u v).atBox m)) :
    LocalGluing m u v (c / δ) where
  toBand := B
  radius := ⟨hu, hv⟩
  cost := div_nonneg hc hd.le
  glue := G
  increasing := hg
  support := hs
  point_cmp := B.comparison_of_fkg ((point v).mono _) hg hc hd hx hG wx
  disc_cmp := by
    apply B.comparison_of_fkg ((cross u v).mono _) hg hc hd _ hG wy
    apply hx.trans_le
    apply B.low.expect_mono
    intro A
    by_cases h : (point v).atBox m A
    · have hh : (cross u v).atBox m A := point_subset hu h
      simp [h, hh]
    simp only [ite_eq_right h]
    split <;> norm_num

def x := event L.low (fun A ↦ (point v).atBox m A ∧ L.glue A)
def y := event L.low (fun A ↦ (cross u v).atBox m A ∧ L.glue A)

theorem x_pos : 0 < L.x := L.point_cmp.1
theorem y_pos : 0 < L.y := L.disc_cmp.1

def failure : Reference (squareFK m) (a * L.x / L.y) where
  far := beyond (4*v) m
  near := beyond (2*v) m
  necessary := (point v).atBox m
  glue A := (cross u v).atBox m A ∧ L.glue A
  increasing := (point v).mono m
  gluing := fun _ _ h ha ↦ ⟨(cross u v).mono m h ha.1, L.increasing h ha.2⟩
  free := L.free
  wired := L.wired
  bound := by
    change event L.high _ ≤ a * L.x / L.y * L.y
    rw [div_mul_cancel₀ _ L.y_pos.ne']
    exact L.point_cmp.2

def root : Reference (squareFK m) (a * L.y / L.x) where
  far := beyond (4*v) m
  near := beyond (2*v) m
  necessary := (cross u v).atBox m
  glue A := (point v).atBox m A ∧ L.glue A
  increasing := (cross u v).mono m
  gluing := fun _ _ h ha ↦ ⟨(point v).mono m h ha.1, L.increasing h ha.2⟩
  free := L.free
  wired := L.wired
  bound := by
    change event L.high _ ≤ a * L.y / L.x * L.x
    rw [div_mul_cancel₀ _ L.x_pos.ne']
    exact L.disc_cmp.2

/-- Both positive roots are needed in a finite box. -/
theorem response (hR : 0 < event (squareFK m) ((cross u R).atBox m))
    (hS : 0 < event (squareFK m) ((cross u S).atBox m))
    (T : Reveal.Tree (Edge m)) (cut : CutRule m)
    (tr : Traces u v cut L.failure T (fun _ ↦ True) ((cross u R).atBox m))
    (ts : Traces u v cut L.failure T (fun _ ↦ True) ((cross u S).atBox m))
    (cover : L.root.Covers ((cross u R).atBox m) (((cross u R).both (point v)).atBox m))
    (he : η < 1) (hf : T.failureProbability (squareFK m) ≤ η)
    (cost : η * a ^ 2 ≤ ε) :
    Cuts u v R S ε m ∧ 0 < event (squareFK m) T.success ∧
      |(cross u S).response (point v) m - (cross u R).response (point v) m| ≤
        ε * (cross u R).response (point v) m := by
  have hc : η * (a * L.x / L.y) * (a * L.y / L.x) ≤ ε := by
    have hx := L.x_pos
    have hy := L.y_pos
    exact le_trans (le_of_eq (by field_simp)) cost
  obtain ⟨hcuts, hpos⟩ := cuts_of_wires L.radius.2.le hR T cut L.failure L.root
    (div_nonneg (mul_nonneg L.cost L.x_pos.le) L.y_pos.le)
    (div_nonneg (mul_nonneg L.cost L.y_pos.le) L.x_pos.le) tr ts cover he hf hc
  refine ⟨hcuts, hpos, ?_⟩
  obtain ⟨W, g, p, q, ls, lr, bound⟩ := hcuts
  refine le_trans ?_ bound
  rw [response_eq _ _ hS, response_eq _ _ hR]
  have hl : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  have hw : @Holley (Edge m) (fun _ _ ↦ Classical.propDecidable _) _ (squareFK m) (squareFK m) := by
    convert! hl using 1
  exact Reveal.Tree.arm_response_bound hw hw ((cross u S).mono _) ((cross u R).mono _)
    hS hR ls lr

end LocalGluing

/-- All tests for a fixed pair of distant targets. The local comparisons
and the failure probability may depend on the box through the stated cost. -/
def Glued (u v R S ε : ℝ) (m : ℕ) : Prop :=
  ∃ (a η : ℝ) (L : LocalGluing m u v a) (T : Reveal.Tree (Edge m)) (cut : CutRule m),
    Traces u v cut L.failure T (fun _ ↦ True) ((cross u R).atBox m) ∧
    Traces u v cut L.failure T (fun _ ↦ True) ((cross u S).atBox m) ∧
    L.root.Covers ((cross u R).atBox m) (((cross u R).both (point v)).atBox m) ∧
    η < 1 ∧ T.failureProbability (squareFK m) ≤ η ∧ η * a ^ 2 ≤ ε

theorem eventually_cuts (hu : 0 < u) (hr : 0 < R) (hs : R ≤ S)
    (h : ∀ᶠ m in atTop, Glued u v R S ε m) :
    ∀ᶠ m in atTop, Cuts u v R S ε m := by
  have hp (r : ℝ) (hpos : 0 < r) :=
    (cross u r).volume.eventually (lt_mem_nhds (cross_pos hu hpos))
  filter_upwards [h, hp R hr, hp S (hr.trans_le hs)] with m hm hR hS
  obtain ⟨_, _, L, T, cut, tr, ts, cover, he, hf, cost⟩ := hm
  exact (L.response hR hS T cut tr ts cover he hf cost).1

end StatMech.ThreeState.SquareBox.Increasing
