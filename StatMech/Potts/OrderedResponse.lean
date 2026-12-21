module

public import StatMech.Potts.HistoryComparison
public import StatMech.Potts.ResponseTree

/-!
# Arm-conditioned response bounds from leaf estimates

Follow the reference exploration even when the actual answers differ.
Comparison of the two unconditioned masses and an increasing conditioning
event suffice. Only pairs of positive histories need geometric estimates.
-/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.Reveal.Tree

variable {E : Type*} [Fintype E]
  (μ ν : Weight (Finset E)) (g : (Finset E → Prop) → ℝ) (a b : ℝ) (P : Finset E → Prop)

/-- At a successful leaf the response is fixed by the reference history alone.
At a failed leaf a common interval suffices. The three descendants record all
ordered pairs of answers, without any stochastic assumptions at internal nodes. -/
def LeafControl : Tree E → (Finset E → Prop) → (Finset E → Prop) → Prop
  | .stop flag, H, K => 0 < event μ H → 0 < event ν K →
      if flag then joint ν K P / event ν K = g H
      else joint ν K P / event ν K ∈ Set.Icc a b
  | .test e l r, H, K =>
      LeafControl r (fun A ↦ H A ∧ e ∈ A) (fun A ↦ K A ∧ e ∈ A) ∧
      LeafControl l (fun A ↦ H A ∧ e ∉ A) (fun A ↦ K A ∧ e ∈ A) ∧
      LeafControl l (fun A ↦ H A ∧ e ∉ A) (fun A ↦ K A ∧ e ∉ A)

variable {μ ν g a b P} {T : Tree E} {H K : Finset E → Prop}

theorem LeafControl.compatible (hc : T.LeafControl μ ν g a b P H K)
    (hl : Holley μ ν) (hk : OrderedHistories H K)
    (hH : 0 < event μ H) (hK : 0 < event ν K) :
    T.Compatible μ g a b (ResponseLaw.ofEvent ν P) H K := by
  induction T generalizing H K with
  | stop flag =>
    rw [LeafControl] at hc
    rw [Compatible]
    exact hc hH hK
  | test e l r left right =>
    have h := (hl.under hk hH hK).open_le e
    rw [condition_event, condition_event] at h
    change openProb μ H e ≤ openProb ν K e at h
    rw [LeafControl] at hc
    rw [Compatible]
    refine ⟨h, fun ho ↦ right hc.1 (hk.open_open e) ?_ ?_,
      fun hlt ↦ left hc.2.1 (hk.closed_open e) ?_ ?_,
      fun hcl ↦ left hc.2.2 (hk.closed_closed e) ?_ ?_⟩
    · rw [← mass_mul_openProb]; exact mul_pos hH ho
    · change 0 < event ν (fun A ↦ K A ∧ e ∈ A)
      rw [← mass_mul_openProb]; exact mul_pos hK (ho.trans_le h)
    · rw [← mass_mul_compl_openProb]
      exact mul_pos hH (sub_pos.mpr (hlt.trans_le (openProb_le_one ν K e)))
    · change 0 < event ν (fun A ↦ K A ∧ e ∈ A)
      rw [← mass_mul_openProb]; exact mul_pos hK ((openProb_nonneg μ H e).trans_lt hlt)
    · rw [← mass_mul_compl_openProb]; exact mul_pos hH (sub_pos.mpr (h.trans_lt hcl))
    · change 0 < event ν (fun A ↦ K A ∧ e ∉ A)
      rw [← mass_mul_compl_openProb]; exact mul_pos hK (sub_pos.mpr hcl)

/-- For FK use `Network.fk_holley` twice, padding absent bonds by activity zero.
The two targets and response events can differ. -/
theorem arm_response_bound {ν' : Weight (Finset E)} {P' : Finset E → Prop}
    (hl : Holley μ ν) (hl' : Holley μ ν') (hk : Monotone H) (hk' : Monotone K)
    (hH : 0 < event ν H) (hK : 0 < event ν' K)
    (hc : T.LeafControl μ ν g a b P (fun _ ↦ True) H)
    (hc' : T.LeafControl μ ν' g a b P' (fun _ ↦ True) K) :
    |event (condition ν H hH) P - event (condition ν' K hK) P'| ≤
      T.failureProbability μ * (b - a) := by
  have h0 : 0 < event μ (fun _ ↦ True) := by simp [event, Weight.expect_const]
  have ordered {J : Finset E → Prop} (hj : Monotone J) :
      OrderedHistories (fun _ ↦ True) J := fun _ _ _ h ↦ ⟨trivial, hj le_sup_right h⟩
  exact conditional_diameter_le hH hK (hc.compatible hl (ordered hk) h0 hH)
    (hc'.compatible hl' (ordered hk') h0 hK)

end StatMech.Reveal.Tree
