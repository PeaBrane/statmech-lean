module

public import StatMech.FK.Separation.Compare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The six partition functions

The inequality of Wu and Yang that is proved by induction compares six sums. Each is a sum over
sets of open edges, and the summand is a product over the clusters. The ghost vertex and the
colors of the original proof are summed out. This file defines the summands and computes the
effect of a change of the field `B` at one vertex `y`: it is a multiple of the summand after the
clusters of `y` and of the root are joined.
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

/-! ## A change of the field at one vertex -/

/-- The field `B` is increased by `x` at the vertex `y`. -/
def Data.shift (d : Data V) (y : V) (x : ℝ) : Data V :=
  { d with B := fun z ↦ d.B z + if z = y then x else 0 }

theorem bSum_shift (y : V) (x : ℝ) (K : Finset V) :
    (d.shift y x).bSum K = d.bSum K + if y ∈ K then x else 0 := by
  simp only [Data.bSum, Data.shift, sum_add_distrib, sum_ite_eq']

theorem Data.Valid.shift (h : d.Valid) (y : V) {x : ℝ} (hx : 0 ≤ x) : (d.shift y x).Valid where
  one_le := h.one_le
  t_pos := h.t_pos
  t_le := h.t_le
  t_le' := h.t_le'
  n_pos := h.n_pos
  ν_nonneg := h.ν_nonneg
  H_nonneg := h.H_nonneg
  B_nonneg z := by
    change 0 ≤ d.B z + if z = y then x else 0
    split_ifs
    · exact add_nonneg (h.B_nonneg z) hx
    · simpa using h.B_nonneg z

/-- A product changes in one factor, and the change is a multiple of the product after a merge. -/
theorem prod_shift {C : Finset (Finset V)} {K₁ K₂ : Finset V} (h₁ : K₁ ∈ C) (h₂ : K₂ ∈ C)
    (hu : K₁ ≠ K₂ → K₁ ∪ K₂ ∉ (C.erase K₁).erase K₂) {f f' : Finset V → ℝ} {r : ℝ}
    (hf : ∀ K ∈ C, K ≠ K₂ → f' K = f K) (e₁ : K₁ = K₂ → f' K₂ = f K₂ + r * f K₂)
    (e₂ : K₁ ≠ K₂ → f K₁ * f' K₂ = f K₁ * f K₂ + r * f (K₁ ∪ K₂)) :
    ∏ K ∈ C, f' K = ∏ K ∈ C, f K + r * ∏ K ∈ merge C K₁ K₂, f K := by
  by_cases h : K₁ = K₂
  · subst h
    rw [merge_self h₁, ← mul_prod_erase C f h₁, ← mul_prod_erase C f' h₁, e₁ rfl,
      prod_congr rfl fun K hK ↦ hf K (mem_erase.mp hK).2 (mem_erase.mp hK).1]
    ring
  · have hr : ∏ K ∈ (C.erase K₁).erase K₂, f' K = ∏ K ∈ (C.erase K₁).erase K₂, f K :=
      prod_congr rfl fun K hK ↦ hf K (mem_erase.mp (mem_erase.mp hK).2).2 (mem_erase.mp hK).1
    rw [prod_cells h₁ h₂ h, prod_cells h₁ h₂ h, merge, prod_insert (hu h), hr, hf K₁ h₁ h,
      ← mul_assoc, ← mul_assoc, e₂ h]
    ring

section Shift
variable {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c) {s y : V}
  (hs : d.root = some s) (h : d.Valid)
include hc

theorem union_notMem : c s ≠ c y → c s ∪ c y ∉ (C.erase (c s)).erase (c y) := fun _ hm ↦
  (mem_erase.mp (mem_erase.mp hm).2).1
    (hc.uniq _ (mem_erase.mp (mem_erase.mp hm).2).2 s (mem_union_left _ (hc.self s))).symm

theorem notMem_of_ne {K : Finset V} (hK : K ∈ C) (hne : K ≠ c y) : y ∉ K := fun hy ↦
  hne (hc.uniq K hK y hy).symm

theorem bSum_shift_of_ne {x : ℝ} {K : Finset V} (hK : K ∈ C) (hne : K ≠ c y) :
    (d.shift y x).bSum K = d.bSum K := by
  rw [bSum_shift, ite_eq_right (notMem_of_ne hc hK hne), add_zero]

theorem bSum_shift_self {x : ℝ} : (d.shift y x).bSum (c y) = d.bSum (c y) + x := by
  rw [bSum_shift, ite_eq_left (hc.self y)]

theorem sum_union_cells (hne : c s ≠ c y) (f : V → ℝ) :
    ∑ z ∈ c s ∪ c y, f z = ∑ z ∈ c s, f z + ∑ z ∈ c y, f z :=
  sum_union (hc.disjoint (hc.mem s) (hc.mem y) hne)

include hs

omit hc in
theorem rooted_iff (K : Finset V) : d.rooted K ↔ s ∈ K := by
  simp [Data.rooted, hs]

theorem rooted_self : d.rooted (c s) := (rooted_iff hs _).mpr (hc.self s)

theorem rooted_union : d.rooted (c s ∪ c y) :=
  (rooted_iff hs _).mpr (mem_union_left _ (hc.self s))

theorem not_rooted (hne : c s ≠ c y) : ¬ d.rooted (c y) := fun hr ↦
  hne (hc.uniq _ (hc.mem y) s ((rooted_iff hs _).mp hr))

theorem plus_shift (x : ℝ) : (d.shift y x).plus C =
    d.plus C + (Real.exp x - 1) * d.plus (merge C (c s) (c y)) := by
  refine prod_shift (hc.mem s) (hc.mem y) (union_notMem hc) (fun K hK hne ↦ ?_) (fun he ↦ ?_)
    fun hne ↦ ?_
  · unfold Data.plusFactor
    rw [bSum_shift_of_ne hc hK hne]
    rfl
  · have hr : d.rooted (c y) := he ▸ rooted_self hc hs
    unfold Data.plusFactor
    rw [bSum_shift_self hc]
    change (if d.rooted (c y) then d.q * Real.exp (d.hSum (c y) + (d.bSum (c y) + x)) else _) = _
    rw [ite_eq_left hr, ite_eq_left hr, ← add_assoc, Real.exp_add _ x]
    ring
  · have hr := not_rooted hc hs hne
    have hH : d.hSum (c s ∪ c y) = d.hSum (c s) + d.hSum (c y) := sum_union_cells hc hne _
    have hB : d.bSum (c s ∪ c y) = d.bSum (c s) + d.bSum (c y) := sum_union_cells hc hne _
    unfold Data.plusFactor
    rw [bSum_shift_self hc]
    change (if d.rooted (c s) then _ else _) * (if d.rooted (c y) then _ else
      d.q - 1 + Real.exp (d.hSum (c y) + (d.bSum (c y) + x))) = _
    rw [ite_eq_left (rooted_self hc hs), ite_eq_right hr, ite_eq_right hr,
      ite_eq_left (rooted_union hc hs), hH, hB]
    simp only [Real.exp_add]
    ring

theorem minus_shift (x : ℝ) : (d.shift y x).minus C =
    d.minus C + (Real.exp (-x) - 1) * d.minus (merge C (c s) (c y)) := by
  refine prod_shift (hc.mem s) (hc.mem y) (union_notMem hc) (fun K hK hne ↦ ?_) (fun he ↦ ?_)
    fun hne ↦ ?_
  · unfold Data.minusFactor
    rw [bSum_shift_of_ne hc hK hne]
    rfl
  · have hr : d.rooted (c y) := he ▸ rooted_self hc hs
    unfold Data.minusFactor
    rw [bSum_shift_self hc]
    change (if d.rooted (c y) then d.q * Real.exp (-(d.bSum (c y) + x)) else _) = _
    rw [ite_eq_left hr, ite_eq_left hr, neg_add, Real.exp_add]
    ring
  · have hr := not_rooted hc hs hne
    have hB : d.bSum (c s ∪ c y) = d.bSum (c s) + d.bSum (c y) := sum_union_cells hc hne _
    unfold Data.minusFactor
    rw [bSum_shift_self hc]
    change (if d.rooted (c s) then _ else _) * (if d.rooted (c y) then _ else
      Real.exp (d.hSum (c y)) + (d.q - 2) + Real.exp (-(d.bSum (c y) + x))) = _
    rw [ite_eq_left (rooted_self hc hs), ite_eq_right hr, ite_eq_right hr,
      ite_eq_left (rooted_union hc hs), hB]
    simp only [neg_add, Real.exp_add]
    ring

/-- The factors with a free color, on a part of the partition that contains the two cells. -/
theorem prod_freeFactor_shift (r x : ℝ) {C' : Finset (Finset V)} (hC' : C' ⊆ C)
    (h₁ : c s ∈ C') (h₂ : c y ∈ C') : ∏ K ∈ C', (d.shift y x).freeFactor r K =
      ∏ K ∈ C', d.freeFactor r K +
        (Real.exp (r * x) - 1) * ∏ K ∈ merge C' (c s) (c y), d.freeFactor r K := by
  refine prod_shift h₁ h₂ (fun hne hm ↦ union_notMem hc hne
    (erase_subset_erase _ (erase_subset_erase _ hC') hm)) (fun K hK hne ↦ ?_) (fun he ↦ ?_)
    fun hne ↦ ?_
  · unfold Data.freeFactor
    rw [bSum_shift_of_ne hc (hC' hK) hne]
    rfl
  · have hr : d.rooted (c y) := he ▸ rooted_self hc hs
    unfold Data.freeFactor
    rw [bSum_shift_self hc]
    change (if d.rooted (c y) then d.q * Real.exp (r * (d.bSum (c y) + x)) else _) = _
    rw [ite_eq_left hr, ite_eq_left hr, mul_add, Real.exp_add]
    ring
  · have hr := not_rooted hc hs hne
    have hB : d.bSum (c s ∪ c y) = d.bSum (c s) + d.bSum (c y) := sum_union_cells hc hne _
    unfold Data.freeFactor
    rw [bSum_shift_self hc]
    change (if d.rooted (c s) then _ else _) * (if d.rooted (c y) then _ else
      d.q - 1 + Real.exp (r * (d.bSum (c y) + x))) = _
    rw [ite_eq_left (rooted_self hc hs), ite_eq_right hr, ite_eq_right hr,
      ite_eq_left (rooted_union hc hs), hB]
    simp only [mul_add, Real.exp_add]
    ring

include h

omit hs in
/-- A cluster that shows `D` still does so after two others are joined. -/
theorem witness_merge {K : Finset V} (h₁ : K ≠ c s) (h₂ : K ≠ c y)
    (hw : d.witness C K) (hK : K ∈ C) :
    K ∈ merge C (c s) (c y) ∧ d.witness (merge C (c s) (c y)) K := by
  obtain ⟨hl, L, hL, hne, hL', hPM⟩ := hw
  refine ⟨mem_insert_of_mem (mem_erase.mpr ⟨h₂, mem_erase.mpr ⟨h₁, hK⟩⟩), hl, ?_⟩
  have key : ∀ L', L ⊆ L' → L' ∈ merge C (c s) (c y) → L' ≠ K →
      ∃ L ∈ merge C (c s) (c y), L ≠ K ∧ d.large L ∧
        (((∃ x ∈ K, x ∈ d.P) ∧ ∃ x ∈ L, x ∈ d.M) ∨
          ((∃ x ∈ K, x ∈ d.M) ∧ ∃ x ∈ L, x ∈ d.P)) := by
    intro L' hsub hmem hne'
    refine ⟨L', hmem, hne', h.large_mono hsub hL', hPM.imp ?_ ?_⟩ <;>
    · rintro ⟨h, x, hx, hx'⟩
      exact ⟨h, x, hsub hx, hx'⟩
  have hu : c s ∪ c y ≠ K := fun he ↦
    h₁ (hc.uniq K hK s (he ▸ mem_union_left _ (hc.self s))).symm
  by_cases hLs : L = c s
  · exact key _ (hLs ▸ subset_union_left) (mem_insert_self _ _) hu
  by_cases hLy : L = c y
  · exact key _ (hLy ▸ subset_union_right) (mem_insert_self _ _) hu
  exact key L subset_rfl (mem_insert_of_mem (mem_erase.mpr ⟨hLy, mem_erase.mpr ⟨hLs, hL⟩⟩)) hne

theorem plusT_shift {x : ℝ} (hx : 0 ≤ x) : (d.shift y x).plusT C ≤
    d.plusT C + (Real.exp (d.t * x) - 1) * d.plusT (merge C (c s) (c y)) := by
  have hr : 0 ≤ Real.exp (d.t * x) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg h.t_pos.le hx))
  refine Real.iSup_le (fun K ↦ ?_) (add_nonneg (h.plusT_nonneg _)
    (mul_nonneg hr (h.plusT_nonneg _)))
  obtain ⟨K, hK, hw⟩ := K
  change d.witness C K at hw
  change (d.shift y x).plusValue C K ≤ _
  have h₀ := Data.le_plusT hK hw
  have h₁ := mul_nonneg hr (h.plusT_nonneg (merge C (c s) (c y)))
  by_cases hKs : K = c s
  · have : (d.shift y x).plusValue C K = 0 := ite_eq_left (hKs ▸ rooted_self hc hs)
    rw [this]
    exact add_nonneg (h.plusT_nonneg _) h₁
  have hKr : ¬ d.rooted K := fun hr ↦ hKs (hc.uniq K hK s ((rooted_iff hs K).mp hr)).symm
  by_cases hKy : K = c y
  · have : (d.shift y x).plusValue C K = d.plusValue C K := by
      unfold Data.plusValue
      change (if d.rooted K then 0 else d.q * _) = _
      rw [ite_eq_right hKr, ite_eq_right hKr]
      congr 1
      refine prod_congr rfl fun L hL ↦ ?_
      obtain ⟨hne, hL⟩ := mem_erase.mp hL
      unfold Data.freeFactor
      rw [bSum_shift_of_ne hc hL (hKy ▸ hne)]
      rfl
    rw [this]
    linarith
  obtain ⟨hK', hw'⟩ := witness_merge hc h hKs hKy hw hK
  have h₂ := Data.le_plusT hK' hw'
  have hval : (d.shift y x).plusValue C K =
      d.plusValue C K + (Real.exp (d.t * x) - 1) * d.plusValue (merge C (c s) (c y)) K := by
    have hm : (merge C (c s) (c y)).erase K = merge (C.erase K) (c s) (c y) := by
      have hu : c s ∪ c y ≠ K := fun he ↦
        hKs (hc.uniq K hK s (he ▸ mem_union_left _ (hc.self s))).symm
      rw [merge, erase_insert_of_ne hu, merge, erase_right_comm, erase_right_comm (a := c s)]
    unfold Data.plusValue
    change (if d.rooted K then 0 else d.q * ∏ L ∈ C.erase K, (d.shift y x).freeFactor d.t L) = _
    rw [ite_eq_right hKr, ite_eq_right hKr, ite_eq_right hKr, hm,
      prod_freeFactor_shift hc hs d.t x (erase_subset K C)
        (mem_erase.mpr ⟨Ne.symm hKs, hc.mem s⟩) (mem_erase.mpr ⟨Ne.symm hKy, hc.mem y⟩)]
    ring
  rw [hval]
  exact add_le_add h₀ (mul_le_mul_of_nonneg_left h₂ hr)

theorem minusT_shift {x : ℝ} (hx : 0 ≤ x) : (d.shift y x).minusT C ≤
    d.minusT C + (Real.exp (-(d.t * x)) - 1) * d.minusT (merge C (c s) (c y)) := by
  by_cases hl : d.large (c s ∪ c y)
  · -- The root cluster is large after the merge, so the last sum vanishes.
    have hz : d.minusT (merge C (c s) (c y)) = 0 := by
      unfold Data.minusT
      split_ifs
      · refine prod_eq_zero (mem_insert_self _ _) ?_
        unfold Data.smallFactor
        rw [ite_eq_left hl, ite_eq_left (rooted_union hc hs)]
      · rfl
    rw [hz, mul_zero, add_zero]
    unfold Data.minusT
    change (if d.sep C then _ else _) ≤ _
    split_ifs
    · refine prod_le_prod₀ (fun K _ ↦ (h.shift y hx).smallFactor_nonneg K) fun K _ ↦ ?_
      have hb : (d.shift y x).bSum K = d.bSum K + if y ∈ K then x else 0 := bSum_shift y x K
      have hb' : Real.exp (-d.t * (d.shift y x).bSum K) ≤ Real.exp (-d.t * d.bSum K) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr h.t_pos.le))
        rw [hb]
        split_ifs <;> linarith
      unfold Data.smallFactor Data.freeFactor
      change (if d.large K then if d.rooted K then 0 else d.q else
        if d.rooted K then d.q * Real.exp (-d.t * (d.shift y x).bSum K) else
          d.q - 1 + Real.exp (-d.t * (d.shift y x).bSum K)) ≤ _
      split_ifs
      · exact le_rfl
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left hb' h.q_pos.le
      · linarith
    · exact le_rfl
  · -- Both clusters are small, and the event `D` is the same before and after the merge.
    have hls : ¬ d.large (c s) := fun h' ↦ hl (h.large_mono subset_union_left h')
    have hly : ¬ d.large (c y) := fun h' ↦ hl (h.large_mono subset_union_right h')
    have hsep : d.sep (merge C (c s) (c y)) ↔ d.sep C := by
      constructor
      · rintro ⟨K, hK, hKl, L, hL, hne, hLl, hPM⟩
        have key : ∀ K ∈ merge C (c s) (c y), d.large K → K ∈ C := by
          intro K hK hKl
          rcases mem_insert.mp hK with rfl | hK
          · exact absurd hKl hl
          · exact (mem_erase.mp (mem_erase.mp hK).2).2
        exact ⟨K, key K hK hKl, hKl, L, key L hL hLl, hne, hLl, hPM⟩
      · rintro ⟨K, hK, hw⟩
        exact ⟨K, witness_merge hc h (fun he ↦ hls (he ▸ hw.1)) (fun he ↦ hly (he ▸ hw.1)) hw hK⟩
    unfold Data.minusT
    change (if d.sep C then _ else _) ≤ _
    simp only [hsep]
    split_ifs
    · refine le_of_eq (prod_shift (hc.mem s) (hc.mem y) (union_notMem hc) (fun K hK hne ↦ ?_)
        (fun he ↦ ?_) fun hne ↦ ?_)
      · unfold Data.smallFactor Data.freeFactor
        rw [bSum_shift_of_ne hc hK hne]
        rfl
      · have hr : d.rooted (c y) := he ▸ rooted_self hc hs
        unfold Data.smallFactor Data.freeFactor
        rw [bSum_shift_self hc]
        change (if d.large (c y) then _ else if d.rooted (c y) then
          d.q * Real.exp (-d.t * (d.bSum (c y) + x)) else _) = _
        rw [ite_eq_right hly, ite_eq_right hly, ite_eq_left hr, ite_eq_left hr, mul_add,
          Real.exp_add, neg_mul d.t x]
        ring
      · have hr := not_rooted hc hs hne
        have hB : d.bSum (c s ∪ c y) = d.bSum (c s) + d.bSum (c y) := sum_union_cells hc hne _
        unfold Data.smallFactor Data.freeFactor
        rw [bSum_shift_self hc]
        change _ * (if d.large (c y) then _ else if d.rooted (c y) then _ else
          d.q - 1 + Real.exp (-d.t * (d.bSum (c y) + x))) = _
        rw [ite_eq_right hls, ite_eq_right hly, ite_eq_right hly, ite_eq_right hl,
          ite_eq_left (rooted_self hc hs), ite_eq_right hr, ite_eq_right hr,
          ite_eq_left (rooted_union hc hs), hB]
        simp only [mul_add, Real.exp_add, neg_mul]
        ring
    · simp

end Shift

end StatMech.Separation
