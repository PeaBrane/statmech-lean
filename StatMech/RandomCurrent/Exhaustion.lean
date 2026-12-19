module

public import StatMech.RandomCurrent.Criterion
public import StatMech.RandomCurrent.Energy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! From the finite switching inequalities to the magnetic part of ADS Theorem 1.2.
In a locally finite model we wire the exterior of a finite set to a single ghost.
All finite sums below use the two-current law. The limiting law is only tested on
finite restrictions. -/
@[expose] public section
noncomputable section
open Classical Finset Filter Topology MeasureTheory
namespace StatMech.RandomCurrent

/-- The edge windows may be larger than the edges incident to the vertex windows.
Any extra exterior edges become loops at the ghost. -/
structure Exhaustion (V E : Type*) where
  G : Network V E
  J : E → ℝ
  nonneg : ∀ e, 0 ≤ J e
  W : ℕ → Finset V
  H : ℕ → Finset E
  monoW : Monotone W
  monoH : Monotone H
  cover : ∀ x, ∀ᶠ L in atTop, x ∈ W L
  incident : ∀ n e, G.src e ∈ W n ∨ G.dst e ∈ W n → e ∈ H n
  connected : ∀ x y, ∃ S : Finset E, G.Linked S x y ∧ ∀ e ∈ S, 0 < J e

namespace Exhaustion
variable {V E : Type*} (D : Exhaustion V E)

/-- A vertex is identified with the ghost exactly when it is outside the box. -/
def project (L : ℕ) (x : V) : Option V := if x ∈ D.W L then some x else none

def box (L : ℕ) : Network (Option V) (D.H L) :=
  ⟨fun e ↦ D.project L (D.G.src e), fun e ↦ D.project L (D.G.dst e)⟩

def inner (L : ℕ) : Finset (D.H L) :=
  univ.filter fun e ↦ D.G.src e ∈ D.W L ∧ D.G.dst e ∈ D.W L

def coupling (L : ℕ) (e : D.H L) := D.J e

theorem coupling_nonneg (L : ℕ) (e : D.H L) : 0 ≤ D.coupling L e := D.nonneg e

theorem exterior (L : ℕ) (e : D.H L) (he : e ∉ D.inner L) :
    (D.box L).src e = none ∨ (D.box L).dst e = none := by
  simp only [inner, mem_filter, mem_univ, true_and] at he
  by_cases hs : D.G.src e ∈ D.W L
  · right
    exact ite_eq_right fun ht ↦ he ⟨hs, ht⟩
  · left
    exact ite_eq_right hs

def free (x y : V) (L : ℕ) :=
  corr (D.box L) (mask (D.inner L) (D.coupling L)) (pair (some x) (some y))

def plus (x y : V) (L : ℕ) :=
  corr (D.box L) (D.coupling L) (pair (some x) (some y))

def mag (x : V) (L : ℕ) :=
  corr (D.box L) (D.coupling L) (pair (some x) none)

theorem mag_mul_le (x y : V) (L : ℕ) : D.mag x L * D.mag y L ≤ D.plus x y L := by
  have h := corr_mul_le (D.box L) (D.coupling_nonneg L) univ
    (pair (some x) none) (pair (some y) none)
  rw [mask_univ, add_comm, pair_comm (some y) none, pair_add_pair,
    pair_comm none (some y)] at h
  exact h

/-- Extend a finite configuration by zeros before reading a fixed window. -/
def extend (L : ℕ) (b : D.H L → Bool) (e : E) : Bool :=
  if h : e ∈ D.H L then b ⟨e, h⟩ else false

def prob (n : ℕ) (P : Finset E → Prop) (L : ℕ) : ℝ :=
  ∑ b, if P (bonds (D.H n) (D.extend L b)) then
    law (D.box L) (D.coupling L) (D.inner L) b else 0

/-- Connectivity on a fixed finite subgraph lifts along the inclusion of its edges. -/
private theorem lift_link (L : ℕ) {S : Finset E} {x y : V}
    (hsub : S ⊆ D.H L)
    (hint : ∀ e ∈ S, D.G.src e ∈ D.W L ∧ D.G.dst e ∈ D.W L)
    {T : Finset (D.H L)} (hT : ∀ e : D.H L, e.val ∈ S → e ∈ T) (h : D.G.Linked S x y) :
    (D.box L).Linked T (some x) (some y) := by
  refine D.G.eq_of_compatible S (σ := fun v ↦ (D.box L).block T (some v)) ?_ h
  intro e he
  let f : D.H L := ⟨e, hsub he⟩
  have hf := (D.box L).edge_linked T (hT f he)
  obtain ⟨hs, ht⟩ := hint e he
  simpa only [Network.Linked, box, project, f, hs, ht, ite_true] using hf

private theorem eventually_inner (S : Finset E) :
    ∀ᶠ L in atTop, ∀ e ∈ S, D.G.src e ∈ D.W L ∧ D.G.dst e ∈ D.W L := by
  exact (eventually_all_finset S).mpr fun e _ ↦
    (D.cover (D.G.src e)).and (D.cover (D.G.dst e))

theorem link_bound (n : ℕ) (x y : V) :
    ∀ᶠ L in atTop, D.prob n (fun S ↦ D.G.Linked S x y) L ≤ D.free x y L := by
  filter_upwards [eventually_ge_atTop n, D.eventually_inner (D.H n)] with L hn hi
  refine le_trans ?_ (sum_law_linked_le (D.box L) (D.coupling_nonneg L) (D.inner L)
    (some x) (some y))
  refine sum_le_sum fun b _ ↦ ?_
  split
  · next h =>
      have hlink := D.lift_link L
        (S := bonds (D.H n) (D.extend L b)) (T := bonds (D.inner L) b)
        (fun e he ↦ D.monoH hn (mem_filter.mp he).1)
        (fun e he ↦ hi e (mem_filter.mp he).1) (by
          intro e he
          obtain ⟨he, hb⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ e, hi e he⟩,
            by simpa only [extend, dite_eq_left e.property] using hb⟩) h
      rw [ite_eq_left hlink]
  · exact ite_nonneg (law_nonneg (D.box L) (D.coupling_nonneg L) (D.inner L) b) le_rfl

/-- Escape from a vertex window can be tested using just its incident edges. -/
def Exit (n : ℕ) (x : V) (S : Finset E) := ∃ y ∉ D.W n, D.G.Linked S x y

private theorem stays {n : ℕ} {x y : V} {S : Finset E} (h : ¬ D.Exit n x S)
    (hy : D.G.Linked S x y) : y ∈ D.W n :=
  of_not_not fun hn ↦ h ⟨y, hn, hy⟩

private theorem cut {n : ℕ} {x : V} {b : E → Bool} (h : ¬ D.Exit n x (bonds (D.H n) b))
    {e : E} (he : b e = true) :
    D.G.Linked (bonds (D.H n) b) x (D.G.src e) =
      D.G.Linked (bonds (D.H n) b) x (D.G.dst e) := by
  apply propext
  constructor
  · intro hs
    have hmem := D.incident n e (.inl (D.stays h hs))
    exact Eq.trans hs (D.G.edge_linked _ (mem_filter.mpr ⟨hmem, he⟩))
  · intro ht
    have hmem := D.incident n e (.inr (D.stays h ht))
    exact Eq.trans ht (D.G.edge_linked _ (mem_filter.mpr ⟨hmem, he⟩)).symm

theorem exit_anti {n L : ℕ} (hn : n ≤ L) (x : V) (b : E → Bool) :
    D.Exit L x (bonds (D.H L) b) → D.Exit n x (bonds (D.H n) b) := by
  rintro ⟨y, hy, hxy⟩
  by_contra h
  have hc : D.G.Compatible (bonds (D.H L) b) (D.G.Linked (bonds (D.H n) b) x) :=
    fun _ he ↦ D.cut h (mem_filter.mp he).2
  have ht := D.G.eq_of_compatible _ hc hxy
  exact hy (D.monoW hn (D.stays h (ht.mp rfl)))

theorem exit_of_ghost {n L : ℕ} (hn : n ≤ L) (x : V) (b : D.H L → Bool)
    (hx : (D.box L).Linked (bonds univ b) (some x) none) :
    D.Exit n x (bonds (D.H n) (D.extend L b)) := by
  by_contra h
  let C := D.G.Linked (bonds (D.H n) (D.extend L b)) x
  let σ : Option V → Prop := fun v ↦ v.elim False C
  have hσ (v : V) : σ (D.project L v) = C v := by
    by_cases hv : v ∈ D.W L
    · rw [project, ite_eq_left hv]
      rfl
    rw [project, ite_eq_right hv]
    exact propext ⟨False.elim, fun hc ↦ hv (D.monoW hn (D.stays h hc))⟩
  have hc : (D.box L).Compatible (bonds univ b) σ := by
    intro e he
    change σ (D.project L (D.G.src e)) = σ (D.project L (D.G.dst e))
    rw [hσ, hσ]
    exact D.cut h (e := e.val) (by
      simpa only [extend, dite_eq_left e.property] using (mem_filter.mp he).2)
  exact ((D.box L).eq_of_compatible _ hc hx).mp rfl

theorem ghost_le_prob {n L : ℕ} (hn : n ≤ L) (x : V) :
    ghostProb (D.box L) (D.coupling L) (D.inner L) none (some x) ≤ D.prob n (D.Exit n x) L := by
  refine sum_le_sum fun b _ ↦ ?_
  split
  · next hx => rw [ite_eq_left (D.exit_of_ghost hn x b hx)]
  · exact ite_nonneg (law_nonneg (D.box L) (D.coupling_nonneg L) (D.inner L) b) le_rfl

private theorem tanh_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos _)

/-- A fixed path has a positive insertion cost independent of the surrounding box. -/
theorem gap_bound (x y : V) :
    ∃ K : ℝ, ∀ n, ∀ᶠ L in atTop,
      D.plus x y L - D.free x y L ≤ K * D.prob n (D.Exit n x) L := by
  obtain ⟨S, hlink, hJ⟩ := D.connected x y
  let t := ∏ e ∈ S, Real.tanh (D.J e)
  have ht : 0 < t := prod_pos fun e he ↦ tanh_pos (hJ e he)
  refine ⟨t⁻¹, fun n ↦ ?_⟩
  filter_upwards [eventually_ge_atTop n, D.eventually_inner S] with L hn hi
  have hsub : S ⊆ D.H L := fun e he ↦ D.incident L e (.inl (hi e he).1)
  let φ : S ↪ D.H L := ⟨fun e ↦ ⟨e, hsub e.property⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun q : D.H L ↦ q.val) h)⟩
  let T := S.attach.map φ
  have hT {e : D.H L} : e ∈ T ↔ e.val ∈ S := by
    constructor
    · intro he
      obtain ⟨f, _, rfl⟩ := mem_map.mp he
      exact f.property
    · intro he
      exact mem_map.mpr ⟨⟨e.val, he⟩, mem_attach _ _, rfl⟩
  have hTI : T ⊆ D.inner L := fun e he ↦
    mem_filter.mpr ⟨mem_univ e, hi e.val (hT.mp he)⟩
  have ht' : t = ∏ e ∈ T, Real.tanh (D.coupling L e) := by
    unfold T
    rw [prod_map]
    exact (prod_attach S fun e ↦ Real.tanh (D.J e)).symm
  have hbox := D.lift_link L (T := T) hsub hi (fun _ he ↦ hT.mpr he) hlink
  obtain ⟨U, hU, hp⟩ := exists_pair_sum_of_linked (D.box L) hbox
  have hcost : t ≤ ∏ e ∈ U, Real.tanh (D.coupling L e) := by
    rw [ht']
    exact prod_le_prod_of_subset_of_le_one₀ hU
      (fun e he ↦ (tanh_pos (hJ e.val (hT.mp he))).le)
      (fun e _ _ ↦ (Real.tanh_lt_one _).le)
  have hgap : 0 ≤ D.plus x y L - D.free x y L :=
    sub_nonneg.mpr (corr_mono_mask (D.box L) (D.coupling_nonneg L) (D.inner L) _)
  rw [le_inv_mul_iff₀ ht]
  exact (mul_le_mul_of_nonneg_right hcost hgap).trans
    ((path_mul_corr_gap_le (D.box L) none (D.coupling_nonneg L) (D.exterior L)
      (hU.trans hTI) hp).trans (D.ghost_le_prob hn x))

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (b : Ω → E → Bool)

/-- Only a subsequential limit, tested on finite windows, is required. -/
def CylinderLimit (L : ℕ → ℕ) : Prop :=
  ∀ n (P : Finset E → Prop), Tendsto (D.prob n P ∘ L) atTop
    (𝓝 (μ.real {ω | P (bonds (D.H n) (b ω))}))

def link (x y : V) : Set Ω :=
  ⋃ n, {ω | D.G.Linked (bonds (D.H n) (b ω)) x y}

def escape (x : V) : Set Ω :=
  ⋂ n, {ω | D.Exit n x (bonds (D.H n) (b ω))}

private theorem measurable_window (hb : ∀ e, MeasurableSet {ω | b ω e = true})
    (S : Finset E) (P : Finset E → Prop) : MeasurableSet {ω | P (bonds S (b ω))} := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    by_cases h : P ∅ <;> simp [bonds, h]
  | @insert e S _ ih =>
    have heq : {ω | P (bonds (insert e S) (b ω))} =
        ({ω | b ω e = true} ∩ {ω | P (insert e (bonds S (b ω)))}) ∪
        ({ω | b ω e = true}ᶜ ∩ {ω | P (bonds S (b ω))}) := by
      ext ω
      cases he : b ω e <;> simp [bonds, filter_insert, he]
    rw [heq]
    exact ((hb e).inter (ih (fun T ↦ P (insert e T)))).union ((hb e).compl.inter (ih P))

theorem measurable_escape (hb : ∀ e, MeasurableSet {ω | b ω e = true}) (x : V) :
    MeasurableSet (D.escape b x) :=
  MeasurableSet.iInter fun n ↦ measurable_window b hb (D.H n) (D.Exit n x)

variable {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (hlim : D.CylinderLimit μ b L)
  {C : V → V → ℝ} {m : ℝ}
  (hf : ∀ x y, Tendsto (D.free x y) atTop (𝓝 (C x y)))
  (hm : ∀ x, Tendsto (D.mag x) atTop (𝓝 m))

include hL hlim hf

/-- ADS (3.3) from finite switching and cylinder convergence. -/
theorem link_le (x y : V) : μ.real (D.link b x y) ≤ C x y := by
  refine link_le_of_cylinders μ _ (fun n ↦ D.prob n (fun S ↦ D.G.Linked S x y) ∘ L)
    (D.free x y ∘ L) ?_ (fun n ↦ hlim n _) ((hf x y).comp hL)
    (fun n ↦ hL.eventually (D.link_bound n x y))
  intro n k hnk ω h
  exact D.G.linked_mono _ (filter_subset_filter _ (D.monoH hnk)) h

include hm in
/-- Use the finite Griffiths inequality before taking limits, so convergence of
the plus two-point function is unnecessary. -/
theorem mag_gap_le (hb : ∀ e, MeasurableSet {ω | b ω e = true}) (x y : V) :
    ∃ K : ℝ, m ^ 2 - C x y ≤ K * μ.real (D.escape b x) := by
  obtain ⟨K, hK⟩ := D.gap_bound x y
  refine ⟨K, ?_⟩
  rw [sq]
  refine gap_le_of_cylinders μ _ (fun n ↦ D.prob n (D.Exit n x) ∘ L)
    (fun k ↦ D.mag x (L k) * D.mag y (L k)) (D.free x y ∘ L)
    (fun n ↦ measurable_window b hb (D.H n) (D.Exit n x)) ?_
    (fun n ↦ hlim n _) (((hm x).comp hL).mul ((hm y).comp hL)) ((hf x y).comp hL) ?_
  · exact fun n k hnk ω ↦ D.exit_anti hnk x (b ω)
  · intro n
    filter_upwards [hL.eventually (hK n)] with k hk
    exact (sub_le_sub (D.mag_mul_le x y (L k)) le_rfl).trans hk

include hm in
/-- Magnetic conclusion of ADS Theorem 1.2 for a locally finite exhaustion. The remaining
infinite-volume inputs are convergence of the correlations and magnetization, a cylinder
limit with invariant escape probability and at most one infinite cluster, and (1.12). -/
theorem magnetization_eq_zero_of_exhaustion
    (hb : ∀ e, MeasurableSet {ω | b ω e = true}) {θ : ℝ}
    (hinv : ∀ x, μ.real (D.escape b x) = θ)
    (huniq : ∀ x y, D.escape b x ∩ D.escape b y ≤ᵐ[μ] D.link b x y)
    (hv : Vanishing C) : m = 0 :=
  magnetization_eq_zero μ (D.escape b) (D.link b) (D.measurable_escape b hb) hinv huniq
    (D.link_le μ b hL hlim hf) (plus := fun _ _ ↦ m ^ 2)
    (D.mag_gap_le μ b hL hlim hf hm hb) (fun _ _ ↦ le_rfl) hv

end Exhaustion
end StatMech.RandomCurrent
