module

public import StatMech.Potts.WiringTilt.Condition
import Mathlib.Tactic.Linarith

/-!
# The cost of changing the connection observable

With two oppositely charged spectators, a connection created solely by joining
them contributes to one of the two neutral-pair remainders. Thus the sum over
the two orientations retains the whole boost, even when the probability of a
disjoint attachment has no separate upper estimate.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.Wiring.Join

variable {Ω : Type*} [Fintype Ω] {μ ν : Weight Ω} {J : Ω → Prop}

/-- Exact boost identity including the change in the observable. -/
theorem gain (h : Join μ ν J 3) {A B : Ω → Prop}
    (hle : ∀ x, A x → B x) (hfix : ∀ x, B x → J x → A x) :
    (1 + 2 * event μ J) * (event ν B - event μ A) =
      2 * cov μ A J + event μ (fun x ↦ B x ∧ ¬A x) := by
  have hu : event μ B = event μ A + event μ (fun x ↦ B x ∧ ¬A x) := by
    unfold event
    rw [← Weight.expect_add]
    congr 1
    funext x
    by_cases hx : A x
    · simp [hx, hle x hx]
    simp [hx]
  have hj : (fun x ↦ B x ∧ J x) = fun x ↦ A x ∧ J x := by
    funext x
    exact propext ⟨fun h ↦ ⟨hfix x h.1 h.2, h.2⟩, fun h ↦ ⟨hle x h.1, h.2⟩⟩
  have he := h.cross B
  rw [hj, hu] at he
  unfold cov
  linarith

end StatMech.Wiring.Join

namespace StatMech.ThreeState.SpinMesh

variable (M : SpinMesh) (x y : ℂ) (z : Fin 2 → ℂ)

theorem wiredPair_iff (A : Finset M.E) :
    M.wiredPair x y z A ↔ M.linked x y A ∨ M.pairArms x y z A :=
  M.net.wire_linked _ _ A _ _

theorem disjointArms_eq :
    M.disjointArms x y z = fun A ↦ M.wiredPair x y z A ∧ ¬M.linked x y A := by
  funext A
  rw [M.wiredPair_iff]
  by_cases h : M.linked x y A <;> simp [disjointArms, h]

theorem wiredPair_of_linked (A : Finset M.E) (h : M.wiredPair x y z A)
    (hj : M.linked (z 0) (z 1) A) : M.linked x y A := by
  rcases (M.wiredPair_iff x y z A).mp h with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact h
  · exact hx.trans (hj.trans hy.symm)
  · exact hx.trans (hj.symm.trans hy.symm)

/-- Each of the two disjoint assignments cancels the charges in one orientation. -/
theorem disjointArms_remainder (s : Fin 2 → Bool) (hs : s 0 ≠ s 1)
    {A : Finset M.E} (h : M.disjointArms x y z A) :
    M.pairRemainder true s x y z A ∨ M.pairRemainder false s x y z A := by
  have hb (b : Bool)
      (hc : ∀ c : M.net.Cluster A,
        (if M.net.block A (M.site x) = c then clock b else 0) +
          ((if M.net.block A (M.site y) = c then clock (!b) else 0) +
          ((if M.net.block A (M.site (z 0)) = c then clock (s 0) else 0) +
          (if M.net.block A (M.site (z 1)) = c then clock (s 1) else 0))) = 0) :
      M.pairRemainder b s x y z A := by
    refine ⟨fun c ↦ ?_, h.2⟩
    unfold fiberCharge
    rw [sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
    exact hc c
  have hclock (b : Bool) : clock (!b) = -clock b := by cases b <;> decide
  have hs' : s 1 = !(s 0) := by
    cases h₀ : s 0 <;> cases h₁ : s 1 <;> simp_all
  have hh : ∃ b, M.pairRemainder b s x y z A := by
    rcases h.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨!(s 0), hb _ fun c ↦ ?_⟩
      unfold linked Network.Linked at hx hy
      rw [hx, hy, hs', Bool.not_not, hclock]
      split_ifs <;> ring
    · refine ⟨s 0, hb _ fun c ↦ ?_⟩
      unfold linked Network.Linked at hx hy
      rw [hx, hy, hs', hclock]
      split_ifs <;> ring
  obtain ⟨b, hb'⟩ := hh
  cases b
  · exact Or.inr hb'
  exact Or.inl hb'

theorem pairRemainder_disjointArms (s : Fin 2 → Bool) (b : Bool)
    {A : Finset M.E} (h : M.pairRemainder b s x y z A) : M.disjointArms x y z A := by
  obtain ⟨i, j, hij, hx, hy, _⟩ := M.remainder_reaches b s x y z h
  refine ⟨?_, h.2⟩
  have he : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨hx, hy⟩
  · exact .inr ⟨hx, hy⟩

theorem pairRemainder_exclusive (s : Fin 2 → Bool) {A : Finset M.E}
    (ht : M.pairRemainder true s x y z A) (hf : M.pairRemainder false s x y z A) : False := by
  let c := M.net.block A (M.site x)
  have hcharge (b : Bool) (hb : M.pairRemainder b s x y z A) :
      clock b + fiberCharge (M.net.block A ∘ M.site ∘ z) (clock ∘ s) c = 0 := by
    have hc := hb.1 c
    have hy : M.net.block A (M.site y) ≠ c := Ne.symm ht.2
    unfold fiberCharge at hc ⊢
    rw [sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ] at hc
    rw [sum_filter]
    simpa only [withPair, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, hy, ite_false,
      show M.net.block A (M.site x) = c from rfl, ite_true, zero_add] using hc
  have hn : clock true ≠ clock false := by decide
  exact hn (add_right_cancel ((hcharge true ht).trans (hcharge false hf).symm))

/-- The assignments are mutually exclusive, giving an exact partition. -/
theorem disjointArms_event (s : Fin 2 → Bool) (hs : s 0 ≠ s 1) :
    M.event 0 (M.disjointArms x y z) =
      M.event 0 (M.pairRemainder true s x y z) + M.event 0 (M.pairRemainder false s x y z) := by
  unfold event
  rw [← mul_add, ← Weight.expect_add]
  congr 2
  funext A
  by_cases ht : M.pairRemainder true s x y z A
  · have hn : ¬M.pairRemainder false s x y z A := M.pairRemainder_exclusive x y z s ht
    simp [ht, hn, M.pairRemainder_disjointArms x y z s true ht]
  by_cases hf : M.pairRemainder false s x y z A
  · simp [ht, hf, M.pairRemainder_disjointArms x y z s false hf]
  have hn : ¬M.disjointArms x y z A :=
    fun h ↦ (M.disjointArms_remainder x y z s hs h).elim ht hf
  simp [hn, ht, hf]

/-- An exact finite identity for the sum of the two centered four-point
functions. All four insertions are on the original mesh. The comparison law
is FK on the same edges with the two spectators identified. -/
theorem centeredFK_add_eq (s : Fin 2 → Bool) (hs : s 0 ≠ s 1) :
    M.centeredFK true s x y z + M.centeredFK false s x y z =
      M.scale ^ 4 * ((1 + 2 * M.event 0 (M.linked (z 0) (z 1))) *
        (Wiring.event (M.wiredNet z) (M.wiredPair x y z) - M.event 0 (M.linked x y))) := by
  have he := (M.net.fk_wire (M.site (z 0)) (M.site (z 1)) M.v M.nonneg 3 (by norm_num)).gain
    (fun A hA ↦ (M.wiredPair_iff x y z A).mpr (.inl hA)) (M.wiredPair_of_linked x y z)
  rw [← M.disjointArms_eq] at he
  have hevent (P : Finset M.E → Prop) :
      M.event 0 P = Wiring.event (M.net.fk M.v M.nonneg 3 (by norm_num)) P := by
    simp [event, Wiring.event]
  have hc : M.covariance (M.linked x y) (M.balanced s z) =
      Wiring.cov (M.net.fk M.v M.nonneg 3 (by norm_num)) (M.linked x y)
        (M.linked (z 0) (z 1)) := by
    simp only [M.pair s z hs, covariance, hevent, Wiring.cov]
  unfold centeredFK
  rw [← mul_add, ← add_add_add_comm, ← M.disjointArms_event x y z s hs,
    ← two_mul (M.covariance _ _), hc, hevent, hevent, hevent]
  exact congrArg (M.scale ^ 4 * ·) he.symm

end StatMech.ThreeState.SpinMesh
