module

public import StatMech.Potts.PartitionLimit
public import StatMech.Potts.UnitPair

/-!
# Free volume limits of marked FK connections

At zero activity on the new edges of an extension, the larger FK law is the pushforward
of the old law. Each extra vertex contributes three free colors independently of the old
bonds. Increasing the activities gives the comparison for simultaneous connections within
the prescribed blocks, with no requirement that distinct blocks stay disconnected.
-/
@[expose] public section
noncomputable section
open Classical Finset Filter Topology

namespace StatMech.ThreeState

namespace SpinMesh.Extension

variable {M N : SpinMesh} (i : M.Extension N)

private theorem compatible_map {C : Type} (A : Finset M.E) (σ : N.V → C) :
    N.net.Compatible (A.map i.edge) σ ↔ M.net.Compatible A (σ ∘ i.vert) := by
  simp only [Network.Compatible, forall_mem_map, i.src, i.dst, Function.comp_apply]

private theorem padded_joint (A : Finset M.E) (σ : N.V → Fin 3) :
    M.net.joint M.v (σ ∘ i.vert) A = N.net.joint i.padded σ (A.map i.edge) := by
  simp only [Network.joint, i.compatible_map, Network.bondMass, prod_map, i.padded_edge]

private theorem padded_fk_factor :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset M.E,
      N.net.fkMass i.padded 3 (A.map i.edge) = c * M.net.fkMass M.v 3 A := by
  let S := Set.range i.vert
  let j : M.V ⊕ ↥(Sᶜ) ≃ N.V :=
    (Equiv.sumCongr (Equiv.ofInjective i.vert i.vert.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl S)
  let e := (j.symm.arrowCongr (Equiv.refl (Fin 3))).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  refine ⟨Fintype.card (↥(Sᶜ) → Fin 3), by positivity, fun A ↦ ?_⟩
  have h := e.sum_comp (fun p ↦ M.net.joint M.v p.1 A)
  rw [Fintype.sum_prod_type_right] at h
  have hj (σ : N.V → Fin 3) :
      M.net.joint M.v (e σ).1 A = N.net.joint i.padded σ (A.map i.edge) :=
    i.padded_joint A σ
  simpa only [hj, sum_const, card_univ, nsmul_eq_mul, Network.sum_spins, Fintype.card_fin,
    Nat.cast_ofNat] using h

private theorem padded_fk_zero (D : Finset N.E) (hD : D ∉ Set.range (Finset.map i.edge)) :
    N.net.fkMass i.padded 3 D = 0 := by
  have hex : ∃ e ∈ D, e ∉ Set.range i.edge := by
    by_contra! h
    apply hD
    refine ⟨univ.filter (fun e ↦ i.edge e ∈ D), ?_⟩
    ext e
    constructor
    · intro he
      obtain ⟨d, hd, rfl⟩ := mem_map.mp he
      exact (mem_filter.mp hd).2
    · intro he
      obtain ⟨d, rfl⟩ := h e he
      exact mem_map_of_mem i.edge (mem_filter.mpr ⟨mem_univ _, he⟩)
  obtain ⟨e, he, hout⟩ := hex
  have hz : i.padded e = 0 := Function.extend_apply' _ _ _ hout
  exact mul_eq_zero_of_left (prod_eq_zero he hz) _

/-- At zero activity on the added edges, all bond observables have the old law. -/
theorem padded_fk_expect (f : Finset N.E → ℝ) :
    (N.net.fk i.padded i.padded_nonneg 3 (by norm_num)).expect f =
      (M.net.fk M.v M.nonneg 3 (by norm_num)).expect (fun A ↦ f (A.map i.edge)) := by
  let μ := M.net.fk M.v M.nonneg 3 (by norm_num)
  let ν := N.net.fk i.padded i.padded_nonneg 3 (by norm_num)
  obtain ⟨c, hc, hm⟩ := i.padded_fk_factor
  have hs (g : Finset N.E → ℝ) :
      ∑ D, ν.mass D * g D = c * ∑ A, μ.mass A * g (A.map i.edge) := by
    rw [mul_sum]
    symm
    refine Fintype.sum_of_injective _ (map_injective i.edge) _ _ ?_ ?_
    · intro D hD
      exact mul_eq_zero_of_left (i.padded_fk_zero D hD) _
    · intro A
      rw [← mul_assoc, show ν.mass (A.map i.edge) = c * μ.mass A from hm A]
  have ht : ν.total = c * μ.total := by
    simpa only [Weight.total, mul_one] using hs (fun _ ↦ 1)
  change ν.expect f = μ.expect _
  simp only [Weight.expect, smul_eq_mul, hs, ht]
  rw [mul_inv_rev, mul_assoc, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc.ne', one_mul]

/-- Open paths remain open under an extension. -/
theorem linked_map {A : Finset M.E} {x y : M.V} (h : M.net.Linked A x y) :
    N.net.Linked (A.map i.edge) (i.vert x) (i.vert y) := by
  apply M.net.eq_of_compatible A (σ := N.net.block (A.map i.edge) ∘ i.vert) _ h
  exact (i.compatible_map A _).mp fun _ he ↦ N.net.edge_linked _ he

/-- An event implying an increasing event after embedding has no larger free FK mass. -/
theorem event_mono (P : Finset M.E → Prop) (Q : Finset N.E → Prop) (hQ : Monotone Q)
    (h : ∀ A, P A → Q (A.map i.edge)) (n : ℕ := 0) : M.event n P ≤ N.event n Q := by
  have hfk := N.net.fk_stochastic_mono i.padded_nonneg i.padded_le (by norm_num : (1 : ℝ) ≤ 3)
    le_rfl (monotone_event hQ)
  rw [i.padded_fk_expect] at hfk
  simp only [event, i.scale]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg N.pos.le _)
  refine le_trans ?_ hfk
  apply Weight.expect_mono
  intro A
  by_cases hA : P A
  · simp [hA, h A hA]
  simp only [ite_eq_right hA]
  split <;> simp

/-- Free boundary comparison for all increasing marked connection events. -/
theorem connectionMass_mono {n : ℕ} (B : Setoid (Fin n)) (x y : Fin n → ℂ)
    (hx : ∀ j, i.vert (M.site (x j)) = N.site (y j)) :
    M.connectionMass n B x ≤ N.connectionMass n B y := by
  refine i.event_mono (M.connects B x) (N.connects B y) (N.connects_mono B y) ?_ n
  intro A h a b hab
  change N.net.Linked (A.map i.edge) (N.site (y a)) (N.site (y b))
  rw [← hx, ← hx]
  exact i.linked_map (h hab)

end SpinMesh.Extension

/-- Volume convergence for every finite list of marks, including repetitions. -/
theorem NestedSpinMeshes.connection_tendsto {M : ℕ → SpinMesh} (h : NestedSpinMeshes M)
    {n : ℕ} (B : Setoid (Fin n)) (x : Fin n → ℂ) :
    Tendsto (fun r ↦ (M r).connectionMass n B x) atTop
      (𝓝 (limUnder atTop (fun r ↦ (M r).connectionMass n B x))) := by
  let f (r : ℕ) := (M r).connectionMass n B x
  have hstep : ∀ᶠ r in atTop, f r ≤ f (r + 1) := by
    filter_upwards [eventually_all.mpr (fun j ↦ h.stable (x j))] with r hr
    exact (h.step r).connectionMass_mono B x x hr
  obtain ⟨k, hk⟩ := eventually_atTop.1 hstep
  have hb : BddAbove (f '' Set.Ici k) := by
    refine ⟨(M 0).scale ^ n, ?_⟩
    rintro _ ⟨r, _, rfl⟩
    rw [← h.scale_eq r]
    apply mul_le_of_le_one_right (pow_nonneg (M r).pos.le _)
    let μ := (M r).net.fk (M r).v (M r).nonneg 3 (by norm_num)
    refine le_trans (b := μ.expect (fun _ ↦ (1 : ℝ))) ?_ (μ.expect_const _).le
    exact μ.expect_mono fun _ ↦ by split <;> simp
  apply tendsto_nhds_limUnder
  exact ⟨_, Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici
    (monotoneOn_nat_Ici_of_le_succ hk) hb⟩

namespace SquareBox

/-- Simultaneous connections in the free square exhaustion at a fixed mesh. -/
def freeConn (k : ℕ) : PartitionDensities := fun n B x ↦
  limUnder atTop (fun r ↦ (unscaled k r).connectionMass n B x)

theorem freeConn_tendsto (k : ℕ) {n : ℕ} (B : Setoid (Fin n)) (x : Fin n → ℂ) :
    Tendsto (fun r ↦ (unscaled k r).connectionMass n B x) atTop (𝓝 (freeConn k n B x)) :=
  (nested (fun _ ↦ 1) (fun _ ↦ zero_lt_one) k).connection_tendsto B x

end SquareBox
end StatMech.ThreeState
