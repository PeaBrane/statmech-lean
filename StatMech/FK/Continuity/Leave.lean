module

public import StatMech.FK.Continuity.Scales

/-!
# Clusters that leave a box

A cluster in a graph of finite range that leaves a large neighborhood of `K` has many vertices, so
the bound for large clusters on the torus bounds the probability of a crossing in a free box. The
bound holds at the critical point by continuity, since the box is finite. Conversely, if the wired
measure has no infinite cluster, then large clusters on large tori are unlikely.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
namespace StatMech.Network

attribute [-instance] Fintype.decidablePiFintype

/-! ## Continuity in the activities -/

/-- Probabilities on a finite graph are continuous in the activities. -/
theorem continuous_chance_fk {V E X : Type*} [Fintype V] [Fintype E] [TopologicalSpace X]
    (G : Network V E) {v : X → E → ℝ} (hv : ∀ t e, 0 ≤ v t e) (h : ∀ e, Continuous (v · e))
    {q : ℝ} (hq : 0 < q) (P : Finset E → Prop) :
    Continuous fun t ↦ chance (G.fk (v t) (hv t) q hq) P := by
  have hmass : ∀ A, Continuous fun t ↦ G.fkMass (v t) q A := fun A ↦
    (continuous_finsetProd _ fun e _ ↦ h e).mul continuous_const
  simp only [chance_eq]
  exact (continuous_finsetSum _ fun A _ ↦ (hmass A).mul continuous_const).div
    (continuous_finsetSum _ fun A _ ↦ hmass A) fun t ↦ (G.fk (v t) (hv t) q hq).pos.ne'

section Volumes
variable {V : Type*} (J : Sym2 V → ℝ≥0) {q : ℝ} (hq : 0 < q)

theorem continuous_freeBox (Λ : Finset V) (P : Finset Λ.sym2 → Prop) :
    Continuous fun β : ℝ≥0 ↦ chance (freeBox (β • J) q hq Λ) P := by
  refine continuous_chance_fk _ _ (fun e ↦ ?_) hq P
  change Continuous fun β : ℝ≥0 ↦ Real.exp ((β * J e : ℝ≥0) : ℝ) - 1
  fun_prop

theorem continuous_wiredArm (x : V) (Λ : Finset V) :
    Continuous fun β : ℝ≥0 ↦ wiredArm (β • J) q hq x Λ := by
  refine continuous_chance_fk _ _ (fun e ↦ ?_) hq _
  rcases e with e | y
  · change Continuous fun β : ℝ≥0 ↦ Real.exp ((β * J e : ℝ≥0) : ℝ) - 1
    fun_prop
  · change Continuous fun β : ℝ≥0 ↦
      Real.exp (∑' z : {z // z ∉ Λ}, ((β * J s(y.val, z.val) : ℝ≥0) : ℝ)) - 1
    simp only [NNReal.coe_mul, tsum_mul_left]
    fun_prop

variable {J} in
theorem wiredTheta_nonneg (x : V) : 0 ≤ wiredTheta J q hq x :=
  Real.iInf_nonneg fun _ ↦ chance_nonneg _ _

variable {J} in
theorem wiredTheta_le_wiredArm {x : V} {Λ : Finset V} (hx : x ∈ Λ) :
    wiredTheta J q hq x ≤ wiredArm J q hq x Λ :=
  ciInf_le (f := fun Λ : {Λ : Finset V // x ∈ Λ} ↦ wiredArm J q hq x Λ.val)
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ chance_nonneg _ _⟩ ⟨Λ, hx⟩

variable {J} in
theorem exists_wiredArm_lt {x : V} {c : ℝ} (h : wiredTheta J q hq x < c) :
    ∃ Λ : Finset V, x ∈ Λ ∧ wiredArm J q hq x Λ < c := by
  have : Nonempty {Λ : Finset V // x ∈ Λ} := ⟨⟨{x}, mem_singleton_self x⟩⟩
  obtain ⟨Λ, hΛ⟩ := exists_lt_of_ciInf_lt h
  exact ⟨Λ.val, Λ.property, hΛ⟩

/-- Without couplings there are no clusters. -/
theorem wiredTheta_zero (x : V) : wiredTheta ((0 : ℝ≥0) • J) q hq x = 0 := by
  refine le_antisymm ((wiredTheta_le_wiredArm hq (mem_singleton_self x)).trans ?_)
    (wiredTheta_nonneg hq x)
  have hzero : chance (wiredBox ((0 : ℝ≥0) • J) q hq {x}) (fun _ ↦ False) = 0 := by
    rw [chance_eq]
    simp
  refine le_trans (chance_mono_of_mass _ fun A hA ⟨y, _, hl⟩ ↦ ?_) hzero.le
  have := (wiredBoxNet {x}).eq_of_compatible A (σ := Option.isSome) (fun e he ↦ ?_) hl
  · exact absurd this (by simp)
  · refine absurd ?_ (act_ne_zero _ hA he)
    rcases e with e | y
    · change Real.exp ((0 * J e : ℝ≥0) : ℝ) - 1 = 0
      simp
    · change Real.exp (∑' z : {z // z ∉ ({x} : Finset V)},
        ((0 * J s(y.val, z.val) : ℝ≥0) : ℝ)) - 1 = 0
      simp

end Volumes

theorem chance_exists_le {Ω κ : Type*} [Fintype Ω] (μ : Weight Ω) (s : Finset κ)
    (P : κ → Ω → Prop) : chance μ (fun ω ↦ ∃ k ∈ s, P k ω) ≤ ∑ k ∈ s, chance μ (P k) := by
  simp only [chance]
  rw [← expect_sum]
  refine μ.expect_mono fun ω ↦ ?_
  have hnn : ∀ k ∈ s, (0 : ℝ) ≤ if P k ω then 1 else 0 := fun k _ ↦ by split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨k, hk, hP⟩ := h
    exact (ite_eq_left hP).symm.le.trans (single_le_sum hnn hk)
  · exact sum_nonneg hnn

/-! ## The lattice -/

variable {d : ℕ} {J : Sym2 (Fin d → ℤ) → ℝ≥0} {F : Finset (Fin d → ℤ)} {q : ℝ}

/-- The vertices that are reached from `K` by at most `m` steps in `F`. -/
def grow (F K : Finset (Fin d → ℤ)) : ℕ → Finset (Fin d → ℤ)
  | 0 => K
  | m + 1 => grow F K m ∪ (grow F K m ×ˢ F).image fun p ↦ p.1 + p.2

theorem grow_subset (F K : Finset (Fin d → ℤ)) (m : ℕ) : grow F K m ⊆ grow F K (m + 1) :=
  subset_union_left

theorem subset_grow (F K : Finset (Fin d → ℤ)) (m : ℕ) : K ⊆ grow F K m := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih => exact ih.trans (grow_subset F K m)

theorem add_mem_grow {K : Finset (Fin d → ℤ)} {m : ℕ} {x u : Fin d → ℤ} (hx : x ∈ grow F K m)
    (hu : u ∈ F) : x + u ∈ grow F K (m + 1) :=
  mem_union_right _ (mem_image.mpr ⟨(x, u), mem_product.mpr ⟨hx, hu⟩, rfl⟩)

namespace FiniteRange
variable (hF : FiniteRange J F)
include hF

theorem mem_grow {K : Finset (Fin d → ℤ)} {m : ℕ} {x y : Fin d → ℤ} (hx : x ∈ grow F K m)
    (h : 0 < J s(x, y)) : y ∈ grow F K (m + 1) := by
  have := add_mem_grow hx (hF.mem_of_ne h.ne')
  rwa [add_sub_cancel] at this

/-- If the wired measure has no infinite cluster, then large clusters on large tori are unlikely. -/
theorem exists_largeProb_le (hq : 1 ≤ q)
    (h : ∀ x, wiredTheta J q (zero_lt_one.trans_le hq) x = 0) (K : Finset (Fin d → ℤ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ _ : NeZero N,
      largeProb J F q (zero_lt_one.trans_le hq) N K (7 ^ k) ≤ ε := by
  have hq₀ := zero_lt_one.trans_le hq
  have hpos : 0 < ε / (#K + 1) := by positivity
  have hex : ∀ y, ∃ Λ : Finset (Fin d → ℤ), y ∈ Λ ∧ wiredArm J q hq₀ y Λ < ε / (#K + 1) := fun y ↦
    exists_wiredArm_lt hq₀ ((h y).trans_lt hpos)
  choose Λ hy hΛ using hex
  let k := ∑ y ∈ K, #(Λ y)
  have hk : ∀ y ∈ K, #(Λ y) < 7 ^ k := fun y hy ↦
    (single_le_sum (f := fun y ↦ #(Λ y)) (fun _ _ ↦ Nat.zero_le _) hy).trans_lt
      (Nat.lt_pow_self (by norm_num))
  refine ⟨k, ?_⟩
  filter_upwards [eventually_injOn (grow F (K.biUnion Λ) 1)] with N hN _
  have hsub : ∀ y ∈ K, Λ y ⊆ K.biUnion Λ := fun y hy ↦ subset_biUnion_of_mem Λ hy
  calc largeProb J F q hq₀ N K (7 ^ k)
      ≤ chance (pairLaw (wrap J F N) q hq₀) fun A ↦
          ∃ y ∈ K, ∃ z ∉ (Λ y).image (proj N), (pairNet _).Linked A (proj N y) z := by
        refine chance_mono _ fun A ⟨u, hu, hl⟩ ↦ ?_
        obtain ⟨y, hyK, rfl⟩ := mem_image.mp (mem_coe.mp hu)
        rw [add_zero] at hl
        refine ⟨y, hyK, ?_⟩
        by_contra hno
        push Not at hno
        have : (pairNet _).cluster A (proj N y) ⊆ (Λ y).image (proj N) := fun z hz ↦ by
          by_contra hz'
          exact hno z hz' (mem_cluster.mp hz)
        exact absurd ((large_iff.mp hl).trans ((card_le_card this).trans card_image_le))
          (not_le.mpr (hk y hyK))
    _ ≤ ∑ y ∈ K, chance (pairLaw (wrap J F N) q hq₀) fun A ↦
          ∃ z ∉ (Λ y).image (proj N), (pairNet _).Linked A (proj N y) z := chance_exists_le _ _ _
    _ ≤ ∑ _y ∈ K, ε / (#K + 1) := sum_le_sum fun y hyK ↦
        (hF.chance_arm_le hN ((hsub y hyK).trans (subset_grow _ _ 1))
          (fun x hx u hu ↦ add_mem_grow (m := 0) (hsub y hyK hx) hu) hq (hy y)).trans (hΛ y).le
    _ ≤ ε := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

/-- The open cluster of `y` in a box stays within `m` steps of `K` for the first `m` steps. -/
theorem reach_subset_grow {q : ℝ} {hq : 0 < q} {Δ K : Finset (Fin d → ℤ)} {A : Finset Δ.sym2}
    (hA : (freeBox J q hq Δ).mass A ≠ 0) {y : Δ} (hy : y.val ∈ K) (m : ℕ) :
    ∀ z ∈ (boxNet Δ).reach A y m, z.val ∈ grow F K m := by
  induction m with
  | zero =>
    intro z hz
    rw [mem_singleton.mp hz]
    exact hy
  | succ m ih =>
    intro z hz
    rcases mem_reach_succ.mp hz with hz | ⟨e, he, h⟩
    · exact grow_subset F K m (ih z hz)
    have hJ : 0 < J s(((boxNet Δ).src e).val, ((boxNet Δ).dst e).val) := by
      change 0 < J s((Quot.out e.val).1, (Quot.out e.val).2)
      rw [ends_eq]
      exact pos_of_ne_zero fun h₀ ↦ act_ne_zero _ hA he (by simp [h₀])
    rcases h with ⟨hs, rfl⟩ | ⟨hd, rfl⟩
    · exact hF.mem_grow (ih _ hs) hJ
    · rw [Sym2.eq_swap] at hJ
      exact hF.mem_grow (ih _ hd) hJ

/-- A crossing from `K` to distance `n` in a free box is at most as likely as a cluster with `n`
vertices at `K` on a large torus. -/
theorem chance_leave_le {N : ℕ} [NeZero N] (hq : 1 ≤ q) {Δ K : Finset (Fin d → ℤ)}
    (hN : Set.InjOn (proj N) (Δ : Set (Fin d → ℤ))) (n : ℕ) :
    chance (freeBox J q (zero_lt_one.trans_le hq) Δ)
        (fun A ↦ ∃ y z : Δ, y.val ∈ K ∧ z.val ∉ grow F K n ∧ (boxNet Δ).Linked A y z) ≤
      largeProb J F q (zero_lt_one.trans_le hq) N K n := by
  have hq₀ := zero_lt_one.trans_le hq
  have hP : Monotone ((pairNet (Fin d → ZMod N)).SomeLarge n
      (tile N K 0 : Finset (Fin d → ZMod N))) :=
    fun A B hAB ⟨x, hx, hl⟩ ↦ ⟨x, hx, large_iff.mpr ((large_iff.mp hl).trans (card_le_card
      fun z hz ↦ mem_cluster.mpr ((pairNet _).linked_mono _ hAB (mem_cluster.mp hz))))⟩
  refine le_trans (chance_mono_of_mass _ fun A hA ⟨y, z, hy, hz, hl⟩ ↦ ?_)
    (hF.chance_box_le hq hN hP)
  have hL := lumps_pair (U := Fin d → ZMod N) hN
  have hcard : n ≤ #((boxNet Δ).cluster A y) := by
    rcases (boxNet Δ).lt_card_reach A y n with h | h
    · exact absurd (hF.reach_subset_grow hA hy n z (h ▸ mem_cluster.mpr hl)) hz
    · exact h.le.trans (card_le_card fun w hw ↦ mem_cluster.mpr (linked_of_mem_reach hw))
  refine ⟨proj N y.val, mem_coe.mpr (mem_image.mpr ⟨y.val, hy, by rw [add_zero]⟩),
    large_iff.mpr (hcard.trans ?_)⟩
  rw [← card_image_of_injective _ hL.inj]
  refine card_le_card fun w hw ↦ ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
  exact mem_cluster.mpr (hL.linked_of (mem_cluster.mp hu))

end FiniteRange

end StatMech.Network
