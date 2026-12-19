module

public import StatMech.Potts.PairLower.Defs

/-! Joining the two spectator blocks commutes with conditioning on a positive
history. The two orders of operations have different unnormalized masses. -/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.Wiring.Join
variable {Ω : Type*} [Fintype Ω] {μ ν : Weight Ω} {J : Ω → Prop} {q : ℝ}
  (h : Join μ ν J q) (hq : 0 < q) {H : Ω → Prop} (hH : 0 < event μ H)

include h hq hH

private theorem condition_mass (ω : Ω) :
    μ.total * (joined (Reveal.condition μ H hH) J q hq).mass ω =
      if H ω then ν.mass ω else 0 := by
  by_cases hw : H ω
  · apply mul_left_cancel₀ hq.ne'
    rw [mul_left_comm, joined_spec _ _ _ hq ω, ite_eq_left hw, h ω]
    rw [mul_left_comm μ.total]
    simp only [Reveal.condition, hw, ite_true, Weight.prob, mul_inv_cancel_left₀ μ.total_pos.ne']
  · simp [joined, Reveal.condition, hw]

private theorem condition_total :
    μ.total * (joined (Reveal.condition μ H hH) J q hq).total =
      ν.total * event ν H := by
  unfold event Weight.expect
  simp only [smul_eq_mul, mul_inv_cancel_left₀ ν.total_pos.ne', mul_ite, mul_one, mul_zero]
  change μ.total * (∑ ω, (joined (Reveal.condition μ H hH) J q hq).mass ω) = _
  rw [mul_sum]
  exact sum_congr rfl (fun ω _ ↦ h.condition_mass hq hH ω)

/-- Every history of positive probability still occurs after the wiring change. -/
theorem history_pos : 0 < event ν H := by
  have ht := mul_pos μ.total_pos (joined (Reveal.condition μ H hH) J q hq).total_pos
  rw [h.condition_total hq hH] at ht
  exact pos_of_mul_pos_right ht ν.total_pos.le

/-- The mass normalization cancels once one takes probabilities. -/
theorem condition_prob (ω : Ω) :
    (joined (Reveal.condition μ H hH) J q hq).prob ω =
      (Reveal.condition ν H (h.history_pos hq hH)).prob ω := by
  have ht : (Reveal.condition ν H (h.history_pos hq hH)).total = event ν H :=
    (Reveal.event_sum ν H).symm
  rw [Weight.prob, Weight.prob, ht, ← div_eq_inv_mul, ← div_eq_inv_mul,
    div_eq_div_iff (Weight.total_pos _).ne' (h.history_pos hq hH).ne']
  apply mul_left_cancel₀ μ.total_pos.ne'
  rw [← mul_assoc, h.condition_mass hq hH, mul_left_comm μ.total, h.condition_total hq hH]
  by_cases hw : H ω
  · simp only [Reveal.condition, hw, ite_true, Weight.prob]
    rw [← mul_assoc, mul_comm ν.total⁻¹, mul_assoc (ν.mass ω), inv_mul_cancel₀ ν.total_pos.ne',
      mul_one]
  · simp [Reveal.condition, hw]

end StatMech.Wiring.Join

namespace StatMech.ThreeState.SpinMesh

variable (M : SpinMesh) (z : Fin 2 → ℂ) (H : Finset M.E → Prop) (h : 0 < M.event 0 H)

/-- The FK law on the actual contraction, before the exterior is fixed. -/
def wiredNet : Weight (Finset M.E) :=
  (M.net.wire (M.site (z 0)) (M.site (z 1))).fk M.v M.nonneg 3 (by norm_num)

include h

theorem wiredNet_pos : 0 < Wiring.event (M.wiredNet z) H := by
  apply (M.net.fk_wire (M.site (z 0)) (M.site (z 1)) M.v M.nonneg 3
    (by norm_num)).history_pos (by norm_num)
  simpa only [event, pow_zero, one_mul, Wiring.event] using h

theorem joinedHistory_prob (A : Finset M.E) :
    (M.joinedHistory z H h).prob A =
      (Reveal.condition (M.wiredNet z) H (M.wiredNet_pos z H h)).prob A :=
  (M.net.fk_wire (M.site (z 0)) (M.site (z 1)) M.v M.nonneg 3
    (by norm_num)).condition_prob (by norm_num)
    (by simpa only [event, pow_zero, one_mul, Wiring.event] using h) A

theorem joinedHistory_expect (f : Finset M.E → ℝ) :
    (M.joinedHistory z H h).expect f =
      (Reveal.condition (M.wiredNet z) H (M.wiredNet_pos z H h)).expect f := by
  simp only [Weight.expect_prob, M.joinedHistory_prob]

end StatMech.ThreeState.SpinMesh
