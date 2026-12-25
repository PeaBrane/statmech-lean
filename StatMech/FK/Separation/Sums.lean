module

public import StatMech.FK.Separation.Compare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The six partition functions

The inequality of Wu and Yang that is proved by induction compares six sums. Each is a sum over
sets of open edges, and the summand is a product over the clusters. The ghost vertex and the
colors of the original proof are summed out.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Separation
open Network

/-- The data of the inequality: the constants, the vertex weights `ν` with the threshold `n`, the
sets, the two fields, and a root in the rooted case. -/
structure Data (V : Type*) where
  q : ℝ
  t : ℝ
  n : ℝ
  ν : V → ℝ
  P : Set V
  M : Set V
  S : Set V
  H : V → ℝ
  B : V → ℝ
  root : Option V

/-- The assumptions. The last two conditions on `t` hold for `t = (2 - q) / 500`. -/
structure Data.Valid {V : Type*} (d : Data V) : Prop where
  one_le : 1 ≤ d.q
  t_pos : 0 < d.t
  t_le : 100 * d.t ≤ 2 - d.q
  t_le' : 1000 * (d.q - 1) * d.t ≤ d.q * (2 - d.q)
  n_pos : 0 < d.n
  ν_nonneg : ∀ x, 0 ≤ d.ν x
  H_nonneg : ∀ x, 0 ≤ d.H x
  B_nonneg : ∀ x, 0 ≤ d.B x

variable {V : Type*} (d : Data V)

namespace Data

/-- The exponent of the field `H` in the penalty. -/
def a : ℝ := (d.t + 5 * d.t ^ 2) / 10

def b : ℝ := (d.t - 5 * d.t ^ 2) / 10

def large (K : Finset V) : Prop := d.n ≤ ∑ x ∈ K, d.ν x

def hits (K : Finset V) : Prop := ∃ x ∈ K, x ∈ d.S

def rooted (K : Finset V) : Prop := ∃ s ∈ d.root, s ∈ K

def hSum (K : Finset V) : ℝ := ∑ x ∈ K, d.H x

def bSum (K : Finset V) : ℝ := ∑ x ∈ K, d.B x

/-- The set `K` is one of two distinct large clusters that meet `P` and `M`. -/
def witness (C : Finset (Finset V)) (K : Finset V) : Prop :=
  d.large K ∧ ∃ L ∈ C, L ≠ K ∧ d.large L ∧
    (((∃ x ∈ K, x ∈ d.P) ∧ ∃ x ∈ L, x ∈ d.M) ∨ ((∃ x ∈ K, x ∈ d.M) ∧ ∃ x ∈ L, x ∈ d.P))

/-- The event `D`. -/
def sep (C : Finset (Finset V)) : Prop := ∃ K ∈ C, d.witness C K

/-- No large cluster meets `S`. -/
def clear (C : Finset (Finset V)) : Prop := ∀ K ∈ C, d.large K → ¬ d.hits K

def penFactor (K : Finset V) : ℝ := d.q * Real.exp (if d.hits K then -(d.a * d.hSum K) else 0)

def missFactor (K : Finset V) : ℝ := if d.hits K then d.q else d.q - 1 + Real.exp (d.hSum K)

def plusFactor (K : Finset V) : ℝ :=
  if d.rooted K then d.q * Real.exp (d.hSum K + d.bSum K)
  else d.q - 1 + Real.exp (d.hSum K + d.bSum K)

def minusFactor (K : Finset V) : ℝ :=
  if d.rooted K then d.q * Real.exp (-d.bSum K)
  else Real.exp (d.hSum K) + (d.q - 2) + Real.exp (-d.bSum K)

/-- The factor of a cluster with a free color, for the field `r B`. -/
def freeFactor (r : ℝ) (K : Finset V) : ℝ :=
  if d.rooted K then d.q * Real.exp (r * d.bSum K) else d.q - 1 + Real.exp (r * d.bSum K)

/-- The same if all large clusters are inactive. -/
def smallFactor (K : Finset V) : ℝ :=
  if d.large K then if d.rooted K then 0 else d.q else d.freeFactor (-d.t) K

def pen (C : Finset (Finset V)) : ℝ := if d.sep C ∧ d.clear C then ∏ K ∈ C, d.penFactor K else 0

def miss (C : Finset (Finset V)) : ℝ := if d.clear C then ∏ K ∈ C, d.missFactor K else 0

def plus (C : Finset (Finset V)) : ℝ := ∏ K ∈ C, d.plusFactor K

def minus (C : Finset (Finset V)) : ℝ := ∏ K ∈ C, d.minusFactor K

/-- The value if the cluster `K` is inactive. -/
def plusValue (C : Finset (Finset V)) (K : Finset V) : ℝ :=
  if d.rooted K then 0 else d.q * ∏ L ∈ C.erase K, d.freeFactor d.t L

/-- The best choice of one inactive cluster among those that show `D`. It is `0` outside `D`. -/
def plusT (C : Finset (Finset V)) : ℝ :=
  ⨆ K : {K : Finset V // K ∈ C ∧ d.witness C K}, d.plusValue C K

def minusT (C : Finset (Finset V)) : ℝ := if d.sep C then ∏ K ∈ C, d.smallFactor K else 0

end Data

variable {d}

namespace Data.Valid
variable (h : d.Valid)
include h

theorem q_pos : 0 < d.q := zero_lt_one.trans_le h.one_le

theorem t_le_one : 100 * d.t ≤ 1 := by linarith [h.t_le, h.one_le]

theorem a_pos : 0 < d.a := by
  have := h.t_pos
  unfold Data.a
  positivity

theorem b_pos : 0 < d.b := by
  have := h.t_pos
  have := h.t_le_one
  unfold Data.b
  nlinarith

omit h in
theorem _root_.StatMech.Separation.Data.a_eq (d : Data V) : d.a = d.b + d.t ^ 2 := by
  unfold Data.a Data.b
  ring

theorem hSum_nonneg (K : Finset V) : 0 ≤ d.hSum K := sum_nonneg fun x _ ↦ h.H_nonneg x

theorem bSum_nonneg (K : Finset V) : 0 ≤ d.bSum K := sum_nonneg fun x _ ↦ h.B_nonneg x

theorem large_mono {K L : Finset V} (hKL : K ⊆ L) (hK : d.large K) : d.large L :=
  le_trans hK (sum_le_sum_of_subset_of_nonneg hKL fun x _ _ ↦ h.ν_nonneg x)

theorem penFactor_nonneg (K : Finset V) : 0 ≤ d.penFactor K :=
  mul_nonneg h.q_pos.le (Real.exp_nonneg _)

theorem missFactor_nonneg (K : Finset V) : 0 ≤ d.missFactor K := by
  unfold missFactor
  split_ifs
  · exact h.q_pos.le
  · linarith [h.one_le, Real.exp_nonneg (d.hSum K)]

theorem plusFactor_pos (K : Finset V) : 0 < d.plusFactor K := by
  unfold plusFactor
  split_ifs
  · exact mul_pos h.q_pos (Real.exp_pos _)
  · linarith [h.one_le, Real.exp_pos (d.hSum K + d.bSum K)]

theorem minusFactor_pos (K : Finset V) : 0 < d.minusFactor K := by
  unfold minusFactor
  split_ifs
  · exact mul_pos h.q_pos (Real.exp_pos _)
  · linarith [h.one_le, Real.exp_pos (-d.bSum K), Real.one_le_exp (h.hSum_nonneg K)]

theorem freeFactor_pos (r : ℝ) (K : Finset V) : 0 < d.freeFactor r K := by
  unfold freeFactor
  split_ifs
  · exact mul_pos h.q_pos (Real.exp_pos _)
  · linarith [h.one_le, Real.exp_pos (r * d.bSum K)]

theorem smallFactor_nonneg (K : Finset V) : 0 ≤ d.smallFactor K := by
  unfold smallFactor
  split_ifs
  · exact le_rfl
  · exact h.q_pos.le
  · exact (h.freeFactor_pos _ K).le

theorem pen_nonneg (C : Finset (Finset V)) : 0 ≤ d.pen C := by
  unfold pen
  split_ifs
  · exact prod_nonneg fun K _ ↦ h.penFactor_nonneg K
  · exact le_rfl

theorem miss_nonneg (C : Finset (Finset V)) : 0 ≤ d.miss C := by
  unfold miss
  split_ifs
  · exact prod_nonneg fun K _ ↦ h.missFactor_nonneg K
  · exact le_rfl

theorem plus_pos (C : Finset (Finset V)) : 0 < d.plus C := prod_pos fun K _ ↦ h.plusFactor_pos K

theorem minus_pos (C : Finset (Finset V)) : 0 < d.minus C :=
  prod_pos fun K _ ↦ h.minusFactor_pos K

theorem minusT_nonneg (C : Finset (Finset V)) : 0 ≤ d.minusT C := by
  unfold minusT
  split_ifs
  · exact prod_nonneg fun K _ ↦ h.smallFactor_nonneg K
  · exact le_rfl

theorem plusValue_nonneg (C : Finset (Finset V)) (K : Finset V) : 0 ≤ d.plusValue C K := by
  unfold plusValue
  split_ifs
  · exact le_rfl
  · exact mul_nonneg h.q_pos.le (prod_nonneg fun L _ ↦ (h.freeFactor_pos _ L).le)

theorem plusT_nonneg (C : Finset (Finset V)) : 0 ≤ d.plusT C :=
  Real.iSup_nonneg fun K ↦ h.plusValue_nonneg C K

omit h in
theorem _root_.StatMech.Separation.Data.le_plusT {C : Finset (Finset V)} {K : Finset V}
    (hK : K ∈ C) (hw : d.witness C K) : d.plusValue C K ≤ d.plusT C := by
  have : Finite {K : Finset V // K ∈ C ∧ d.witness C K} :=
    Finite.of_injective (fun K ↦ (⟨K.val, K.property.1⟩ : C)) fun K L h ↦
      Subtype.ext (congrArg (fun x : C ↦ x.val) h)
  exact le_ciSup (f := fun K : {K : Finset V // K ∈ C ∧ d.witness C K} ↦ d.plusValue C K)
    (Set.finite_range _).bddAbove ⟨K, hK, hw⟩

end Data.Valid

end StatMech.Separation
