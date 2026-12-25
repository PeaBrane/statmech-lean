module

public import StatMech.FK.Continuity.Critical
public import StatMech.FK.Plane.Side
public import StatMech.FK.Plane.Start

/-!
# Cluster weight below two in two dimensions

For `1 ≤ q < 2` the wired random-cluster measure on `ℤ²` has no infinite cluster at
its critical point, for all couplings that are translation invariant, of finite range and connect
the lattice. No reflection or rotation symmetry is assumed. Source: Theorem 2 of *The critical
random-cluster model on transitive graphs with cluster weight below two* (10.5281/zenodo.25620835).
The case `d ≥ 3` is `wiredTheta_critical_eq_zero`.

If there is an infinite cluster at `β`, then `exists_arms` gives local uniqueness and the exits, and
`exists_lt_of_arms` gives an infinite cluster at some `β' < β`.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
namespace StatMech.Network

section Plane
variable {J : Sym2 (Fin 2 → ℤ) → ℝ≥0} {q : ℝ}

/-- **Percolation below.** If the wired measure on `ℤ²` has an infinite cluster at `β`, then the
free measure has one at some `β' < β`. -/
theorem exists_lt_freeTheta_pos_two (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hq₂ : q < 2) {β : ℝ≥0} {x : Fin 2 → ℤ}
    (h : 0 < wiredTheta (β • J) q (zero_lt_one.trans_le hq) x) :
    ∃ β' < β, 0 < freeTheta (β' • J) q (zero_lt_one.trans_le hq) x := by
  have hq₀ := zero_lt_one.trans_le hq
  have hβ : 0 < β := pos_iff_ne_zero.mpr fun h₀ ↦ by
    rw [h₀, wiredTheta_zero J hq₀ x] at h
    exact lt_irrefl _ h
  obtain ⟨F, hF⟩ := exists_finiteRange hinv hfin
  have h₀ : 0 < wiredTheta (β • J) q hq₀ 0 := by
    have h₁ := (hF.smul β).wiredTheta_add hq₀ x (-x)
    rw [add_neg_cancel] at h₁
    rwa [h₁]
  have hconn' (x y : Fin 2 → ℤ) :
      Relation.ReflTransGen (fun a b ↦ 0 < (β • J) s(a, b)) x y :=
    Relation.ReflTransGen.mono (fun a b hab ↦ mul_pos hβ hab) x y (hconn x y)
  exact FKDomain.exists_lt_of_arms hinv hfin hconn hq hβ (fun hJ ↦
    FKDomain.exists_arms (hF.smul β) hJ.range hconn' hJ.one_le hq₂ h₀) x

/-- **No infinite cluster at the critical point** of the wired measure on `ℤ²`. -/
theorem wiredTheta_critical_eq_zero_two (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hq₂ : q < 2) (x : Fin 2 → ℤ) :
    wiredTheta (wiredCritical J q (zero_lt_one.trans_le hq) x • J) q (zero_lt_one.trans_le hq) x =
      0 := by
  have hq₀ := zero_lt_one.trans_le hq
  obtain ⟨F, hF⟩ := exists_finiteRange hinv hfin
  by_contra hne
  obtain ⟨β', hβ', h⟩ := exists_lt_freeTheta_pos_two hinv hfin hconn hq hq₂
    ((wiredTheta_nonneg hq₀ x).lt_of_ne (Ne.symm hne))
  exact notMem_of_lt_csInf' hβ' (h.trans_le (freeTheta_le_wiredTheta (hF.smul _).summable hq x))

/-- The same for the free measure at the critical point of the wired one. -/
theorem freeTheta_critical_eq_zero_two (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hq₂ : q < 2) (x : Fin 2 → ℤ) :
    freeTheta (wiredCritical J q (zero_lt_one.trans_le hq) x • J) q (zero_lt_one.trans_le hq) x =
      0 := by
  obtain ⟨F, hF⟩ := exists_finiteRange hinv hfin
  refine ((freeTheta_le_wiredTheta (hF.smul _).summable hq x).trans_eq
    (wiredTheta_critical_eq_zero_two hinv hfin hconn hq hq₂ x)).antisymm ?_
  exact Real.iInf_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ chance_nonneg _ _

/-- **Continuity** of the wired probability of an infinite cluster at the critical point. -/
theorem continuousAt_wiredTheta_critical_two (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hq₂ : q < 2) (x : Fin 2 → ℤ) :
    ContinuousAt (fun β : ℝ≥0 ↦ wiredTheta (β • J) q (zero_lt_one.trans_le hq) x)
      (wiredCritical J q (zero_lt_one.trans_le hq) x) := by
  have hq₀ := zero_lt_one.trans_le hq
  have h₀ := wiredTheta_critical_eq_zero_two hinv hfin hconn hq hq₂ x
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · exact Eventually.of_forall fun β ↦ (hc.trans_eq h₀).trans_le (wiredTheta_nonneg hq₀ x)
  · obtain ⟨Λ, hx, hΛ⟩ := exists_wiredArm_lt hq₀ hc
    filter_upwards [(continuous_wiredArm J hq₀ x Λ).continuousAt.eventually_lt_const hΛ] with β hβ
    exact (wiredTheta_le_wiredArm hq₀ hx).trans_lt hβ

end Plane

end StatMech.Network
