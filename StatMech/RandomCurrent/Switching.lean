module

public import StatMech.RandomCurrent.Edge
public import StatMech.RandomCurrent.Paths

/-!
# Switching on nested networks

This is the support version of the switching identity of Aizenman, Duminil-Copin and
Sidoravicius, Lemma 2.2. Keeping the entire occupied set fixed allows any test of that set.
A switching flow must use only occupied edges of the smaller network. In particular, ghost
edges of the larger network cannot witness connectivity in the smaller one.
-/

@[expose] public section
noncomputable section
open Classical
namespace StatMech.RandomCurrent

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Simultaneous translation of both parity configurations preserves the weight. -/
theorem jointMass_shift (J : E → ℝ) (I : Finset E) (p r : E → Bit) (b : E → Bool)
    {w : E → Bit} (hw : ∀ e, e ∉ bonds I b → w e = 0) :
    jointMass J I (p + w) (r + w) b = jointMass J I p r b := by
  unfold jointMass
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [Pi.add_apply]
  by_cases he : e ∈ bonds I b
  · obtain ⟨hi, hb⟩ := Finset.mem_filter.mp he
    rw [decide_eq_true hi, hb, joint_flip]
  · rw [hw e he, add_zero, add_zero]

variable (G : Network V E) (J : E → ℝ) (I : Finset E)

/-- Transport the same source difference in both currents along any supported flow. -/
theorem sector_shift (a c : (V → Bit) → Bit) (b : E → Bool) {w : E → Bit}
    (hw : ∀ e, e ∉ bonds I b → w e = 0) :
    sector G J I a c b = sector G J I (a + flux G w) (c + flux G w) b := by
  unfold sector
  refine Fintype.sum_equiv (Equiv.addRight w) _ _ fun p ↦ ?_
  refine Fintype.sum_equiv (Equiv.addRight w) _ _ fun r ↦ ?_
  simp only [Equiv.coe_addRight, flux_add, add_left_inj, jointMass_shift J I p r b hw]

theorem sector_eq_zero_of_no_flow (a c : (V → Bit) → Bit) (b : E → Bool)
    (h : ¬ ∃ p, flux G p = a ∧ ∀ e, e ∉ bonds I b → p e = 0) :
    sector G J I a c b = 0 := by
  unfold sector
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
  split
  · rename_i hp
    by_contra hmass
    exact h ⟨p, hp.1, jointMass_supported hmass⟩
  · rfl

/-- The first set of sources can be erased precisely on supports carrying a flow for it. -/
theorem sector_eq_ite (a c : (V → Bit) → Bit) (b : E → Bool) :
    sector G J I a c b =
      if ∃ p, flux G p = a ∧ ∀ e, e ∉ bonds I b → p e = 0 then
        sector G J I 0 (c + a) b
      else 0 := by
  split
  · rename_i h
    obtain ⟨w, hw, hs⟩ := h
    have haa : a + a = 0 := funext fun σ ↦ bit_add_self (a σ)
    rw [sector_shift G J I a c b hs, hw, haa]
  · exact sector_eq_zero_of_no_flow G J I a c b ‹_›

/-- Switch a pair of sites between arbitrary source sectors at fixed support. -/
theorem sector_switch (a c : (V → Bit) → Bit) (b : E → Bool) {x y : V}
    (h : G.Linked (bonds I b) x y) :
    sector G J I a c b = sector G J I (a + pair x y) (c + pair x y) b := by
  obtain ⟨w, hw, hs⟩ := (linked_iff_exists_flux G _ x y).mp h
  rw [sector_shift G J I a c b hs, hw]

theorem sector_pair_eq_zero (c : (V → Bit) → Bit) (b : E → Bool) {x y : V}
    (h : ¬ G.Linked (bonds I b) x y) :
    sector G J I (pair x y) c b = 0 :=
  sector_eq_zero_of_no_flow G J I _ c b (mt (linked_iff_exists_flux G _ x y).mpr h)

/-- A two-source first current forces a connection inside the smaller network.
On its support one can then move both sources to the second current. -/
theorem sector_pair_eq_ite (c : (V → Bit) → Bit) (b : E → Bool) (x y : V) :
    sector G J I (pair x y) c b =
      if G.Linked (bonds I b) x y then sector G J I 0 (c + pair x y) b else 0 := by
  rw [sector_eq_ite]
  exact if_congr (linked_iff_exists_flux G _ x y).symm rfl rfl

end StatMech.RandomCurrent
