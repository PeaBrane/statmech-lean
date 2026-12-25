module

public import StatMech.FK.Continuity.Leave

/-!
# No infinite cluster at the critical point for cluster weight below two

For `1 ≤ q < 2` and `d ≥ 3` the wired random-cluster measure on `ℤ^d` has no infinite cluster at
its critical point, and the probability of an infinite cluster is continuous there. For
nearest-neighbor couplings this is Theorem 1.1 of W. Wu and S. Yang, *Continuity of the phase
transition for the random-cluster model with 1 < q < 2* (arXiv:2612.37386). Here the couplings are
translation invariant, of finite range and connect the lattice, and `q = 1` is included. As in
`wiredTheta`, the probability of an infinite cluster is defined through finite volumes.

The theorem and the method are due to Wu and Yang. The formal proof differs from theirs in the
following points. They work with the free measure in infinite volume below the critical point. Here
the argument runs on finite tori, so neither the existence nor the invariance of an infinite-volume
measure is used. Their estimate for two large clusters in one tile is proved here for all tiles of a
finite graph at once, and without a conditional FKG inequality.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
namespace StatMech.Network

attribute [-instance] Fintype.decidablePiFintype

variable {V : Type*} (J : Sym2 V → ℝ≥0) (q : ℝ) in
/-- The critical inverse temperature of the wired measure. It is `0` if there is no infinite cluster
at any inverse temperature. -/
def wiredCritical (hq : 0 < q) (x : V) : ℝ≥0 := sInf {β : ℝ≥0 | 0 < wiredTheta (β • J) q hq x}

variable {d : ℕ} {J : Sym2 (Fin d → ℤ) → ℝ≥0} {q : ℝ}

/-- Couplings that are invariant under translations and have finite range. -/
theorem exists_finiteRange (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite) : ∃ F, FiniteRange J F := by
  refine ⟨(hfin 0).toFinset, hinv, fun y hy ↦ (hfin 0).mem_toFinset.mpr hy, fun u hu ↦ ?_⟩
  have hu : J s(0, u) ≠ 0 := (hfin 0).mem_toFinset.mp hu
  refine (hfin 0).mem_toFinset.mpr ?_
  change J s(0, -u) ≠ 0
  rwa [← hinv u 0 (-u), zero_add, neg_add_cancel, Sym2.eq_swap]

/-- **Continuity from below.** Let `d ≥ 3` and `1 ≤ q < 2`, and let the couplings on `ℤ^d` be
translation invariant, of finite range, and connect the lattice. If the wired measure has no
infinite cluster at any `β' < β`, then it has none at `β`. -/
theorem wiredTheta_eq_zero_of_forall_lt (hd : 3 ≤ d) (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hq₂ : q < 2) {β : ℝ≥0} {x : Fin d → ℤ}
    (h : ∀ β' < β, wiredTheta (β' • J) q (zero_lt_one.trans_le hq) x = 0) :
    wiredTheta (β • J) q (zero_lt_one.trans_le hq) x = 0 := by
  have hq₀ := zero_lt_one.trans_le hq
  rcases eq_zero_or_pos β with rfl | hβ
  · exact wiredTheta_zero J hq₀ x
  obtain ⟨F, hF⟩ := exists_finiteRange hinv hfin
  obtain ⟨δ, hδ, hscale⟩ := exists_scale hd hF hconn hq hq₂
  set κ := ((2 - q) / 500) ^ 2
  have hκ : 0 < κ := pow_pos (by linarith) 2
  set η := (δ / 2) ^ κ⁻¹
  have hη : 0 < η := Real.rpow_pos_of_pos (by linarith) _
  -- The wired box around `Λ` has a cut with probability at least `η`.
  have key : ∀ Λ : Finset (Fin d → ℤ), x ∈ Λ →
      wiredTheta (β • J) q hq₀ x ≤ wiredArm (β • J) q hq₀ x Λ * (1 - η) := by
    intro Λ hx
    set K := grow F Λ 1
    obtain ⟨j₀, hj₀⟩ := hscale (half_pos hβ) K
    set R := 7 ^ j₀
    set Δ := grow F K R
    set Δ' := grow F K (R + 1)
    have hΛK : Λ ⊆ K := subset_grow F Λ 1
    have hKΔ : K ⊆ Δ := subset_grow F K R
    -- The bound for a crossing in the free box, first below `β` and then at `β`.
    have hfree : ∀ β' ∈ Set.Ico (β / 2) β, chance (freeBox (β' • J) q hq₀ Δ')
        (fun A ↦ ∃ y z : Δ', y.val ∈ (K : Set (Fin d → ℤ)) ∧ z.val ∉ Δ ∧ (boxNet Δ').Linked A y z) ≤
          1 - δ / 2 := by
      intro β' hβ'
      have hFβ := hF.smul β'
      have hzero : ∀ y, wiredTheta (β' • J) q hq₀ y = 0 := fun y ↦ by
        have := hFβ.wiredTheta_add hq₀ x (y - x)
        rw [add_sub_cancel] at this
        rw [this, h β' hβ'.2]
      have hN := hj₀ β' hβ'.1 fun ε hε ↦ hFβ.exists_largeProb_le hq hzero K hε
      obtain ⟨N, hN, hinj, hpos⟩ :=
        (hN.and ((eventually_injOn Δ').and (eventually_gt_atTop 0))).exists
      have : NeZero N := ⟨hpos.ne'⟩
      exact (hFβ.chance_leave_le hq hinj R).trans (hN this)
    have hfree : chance (freeBox (β • J) q hq₀ Δ')
        (fun A ↦ ∃ y z : Δ', y.val ∈ (K : Set (Fin d → ℤ)) ∧ z.val ∉ Δ ∧ (boxNet Δ').Linked A y z) ≤
          1 - δ / 2 := by
      have hcl := (isClosed_le (continuous_freeBox J hq₀ Δ' fun A ↦ ∃ y z : Δ',
        y.val ∈ (K : Set (Fin d → ℤ)) ∧ z.val ∉ Δ ∧ (boxNet Δ').Linked A y z)
          (continuous_const (y := 1 - δ / 2))).closure_subset_iff.mpr hfree
      rw [closure_Ico (half_lt_self hβ).ne] at hcl
      exact hcl (Set.right_mem_Icc.mpr (half_le_self (zero_le (a := β))))
    set W := chance (wiredBox (β • J) q hq₀ Δ) fun A ↦
      ∃ y : Δ, y.val ∈ K ∧ (wiredBoxNet Δ).Linked A (some y) none
    have hW₁ : W ≤ 1 := chance_le_one _ _
    have hcut := free_apart_le (J := β • J) hq hq₂ (grow_subset F K R)
      (fun y hy z hz ↦ (hF.smul β).mem_grow hy hz) K (coe_subset.mpr hKΔ)
    have hcut : δ / 2 ≤ (1 - W) ^ κ := le_trans (by linarith) hcut
    have hW : W ≤ 1 - η := by
      have := Real.rpow_le_rpow (by linarith) hcut (inv_nonneg.mpr hκ.le)
      rw [Real.rpow_rpow_inv (by linarith) hκ.ne'] at this
      linarith
    calc wiredTheta (β • J) q hq₀ x ≤ wiredArm (β • J) q hq₀ x Δ :=
          wiredTheta_le_wiredArm hq₀ (hKΔ (hΛK hx))
      _ ≤ wiredArm (β • J) q hq₀ x Λ * W := wiredArm_le_mul (hF.smul β).summable hq hx hΛK hKΔ
          fun y hy z hz ↦ (hF.smul β).mem_grow (m := 0) hy hz
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (chance_nonneg _ _)
  set θ := wiredTheta (β • J) q hq₀ x
  have hθ : 0 ≤ θ := wiredTheta_nonneg hq₀ x
  by_contra hne
  have hθ : 0 < θ := hθ.lt_of_ne (Ne.symm hne)
  obtain ⟨Λ, hx, hΛ⟩ := exists_wiredArm_lt hq₀ (show θ < θ * (1 + η) by nlinarith)
  have h₁ := key Λ hx
  have h₂ : θ ≤ wiredArm (β • J) q hq₀ x Λ := wiredTheta_le_wiredArm hq₀ hx
  nlinarith

/-- **No infinite cluster at the critical point** of the wired measure, for `d ≥ 3` and
`1 ≤ q < 2`. -/
theorem wiredTheta_critical_eq_zero (hd : 3 ≤ d) (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hq₂ : q < 2) (x : Fin d → ℤ) :
    wiredTheta (wiredCritical J q (zero_lt_one.trans_le hq) x • J) q (zero_lt_one.trans_le hq) x =
      0 := by
  have hq₀ := zero_lt_one.trans_le hq
  refine wiredTheta_eq_zero_of_forall_lt hd hinv hfin hconn hq hq₂ fun β hβ ↦ ?_
  exact (not_lt.mp (notMem_of_lt_csInf' hβ)).antisymm (wiredTheta_nonneg hq₀ x)

/-- The same for the free measure at the critical point of the wired one. -/
theorem freeTheta_critical_eq_zero (hd : 3 ≤ d) (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hq₂ : q < 2) (x : Fin d → ℤ) :
    freeTheta (wiredCritical J q (zero_lt_one.trans_le hq) x • J) q (zero_lt_one.trans_le hq) x =
      0 := by
  obtain ⟨F, hF⟩ := exists_finiteRange hinv hfin
  refine ((freeTheta_le_wiredTheta (hF.smul _).summable hq x).trans_eq
    (wiredTheta_critical_eq_zero hd hinv hfin hconn hq hq₂ x)).antisymm ?_
  exact Real.iInf_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ chance_nonneg _ _

/-- **Continuity** of the wired probability of an infinite cluster at the critical point. -/
theorem continuousAt_wiredTheta_critical (hd : 3 ≤ d)
    (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y)) (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hq₂ : q < 2) (x : Fin d → ℤ) :
    ContinuousAt (fun β : ℝ≥0 ↦ wiredTheta (β • J) q (zero_lt_one.trans_le hq) x)
      (wiredCritical J q (zero_lt_one.trans_le hq) x) := by
  have hq₀ := zero_lt_one.trans_le hq
  have h₀ := wiredTheta_critical_eq_zero hd hinv hfin hconn hq hq₂ x
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · exact Eventually.of_forall fun β ↦ (hc.trans_eq h₀).trans_le (wiredTheta_nonneg hq₀ x)
  · obtain ⟨Λ, hx, hΛ⟩ := exists_wiredArm_lt hq₀ hc
    filter_upwards [(continuous_wiredArm J hq₀ x Λ).continuousAt.eventually_lt_const hΛ] with β hβ
    exact (wiredTheta_le_wiredArm hq₀ hx).trans_lt hβ

end StatMech.Network
