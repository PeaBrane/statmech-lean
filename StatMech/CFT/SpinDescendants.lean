module

public import StatMech.CFT.SpinAnchor

/-!
# A descendant test for the three charged spins at 0, 1 and infinity

For the vector field z^(1-n) - z at zero, the regular linear coefficient is
-1. At one and in the reciprocal coordinate the linear coefficients are -n
and 1. Moving these three terms to the other side gives 1, n and -1.
Only the two spectator zero modes contribute on tops.

We require these signed coefficients explicitly. The abstract Ward comparison
with arbitrary common coefficients does not by itself impose this convention.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.SpinAnchor
open GradeTransfer ProductSupport ProbeSewing SquareBox

/-- Signed zero-mode data for the first insertion, with the other tops at 1 and ∞. -/
def StandardFirst (c : Residues) : Prop :=
  ∀ s m, m < 0 → c.self s m = 1 ∧ c.next s m 0 = -(m : ℂ) ∧ c.last s m 0 = -1

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {A : Frame H} {T : Tensor H}
  {c : Fin 3 → Residues}

/-- With primary spectators the full contour sum reduces to a single term. -/
theorem mode_on_first (h : Ward A c T) (hc : StandardFirst (c 0))
    {x : H} {e : Bool → ℂ} (hx : A.Grade e x) (i j : Label) (s : Bool) {m : ℤ} (hm : m < 0) :
    T ((A.action s).mode m x) (A.top i) (A.top j) =
      (e s - m * weight i s - weight j s) * T x (A.top i) (A.top j) := by
  have hm₁ := h.first.move s m hm x (A.top i) (A.top j)
  have hz := hm₁.unique (hasSum_single 0 (by
    intro k hk
    have hp : 0 < (k : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    rw [(A.highest i s).positive _ hp, (A.highest j s).positive _ hp]
    have hy := h.second.smul 0 (A.top i) (A.top j) x
    have hz := h.third.smul 0 (A.top j) x (A.top i)
    simp only [rotate, zero_smul, zero_mul] at hy hz
    rw [hy, hz, mul_zero, mul_zero, add_zero]))
  obtain ⟨hself, hn, hl⟩ := hc s m hm
  have hy := h.second.smul (weight i s) (A.top i) (A.top j) x
  have hw := h.third.smul (weight j s) (A.top j) x (A.top i)
  simp only [rotate] at hy hw
  rw [hx, h.first.smul, hself, hn, hl, Nat.cast_zero, (A.highest i s).energy,
    (A.highest j s).energy, hy, hw] at hz
  linear_combination hz

/-- The list order is the order of application, as in Frame.word. -/
def raiseLevel (d : Bool → ℤ) (s : Bool) (m : ℤ) (t : Bool) : ℤ :=
  d t - if t = s then m else 0

def descendantFactor (d : Bool → ℤ) : Modes → ℝ
  | [] => 1
  | (s, m) :: w => ((d s : ℝ) - m / 15) * descendantFactor (raiseLevel d s m) w

theorem descendantFactor_pos (w : Modes) (hw : ∀ a ∈ w, a.2 < 0)
    (d : Bool → ℤ) (hd : ∀ s, 0 ≤ d s) : 0 < descendantFactor d w := by
  induction w generalizing d with
  | nil => simp [descendantFactor]
  | cons a w ih =>
    obtain ⟨s,m⟩ := a
    have hm : m < 0 := hw _ List.mem_cons_self
    rw [descendantFactor]
    refine mul_pos (sub_pos.mpr ?_) (ih (fun a ha ↦ hw a (List.mem_cons_of_mem _ ha)) _ ?_)
    · exact (div_neg_of_neg_of_pos (by exact_mod_cast hm) (by norm_num)).trans_le
        (by exact_mod_cast hd s)
    intro t
    exact sub_nonneg.mpr ((show (if t = s then m else 0) ≤ 0 by split <;> omega).trans (hd t))

theorem spin_word_first (h : Ward A c T) (hc : StandardFirst (c 0)) (q : Bool)
    (w : Modes) (hw : ∀ a ∈ w, a.2 < 0) {x : H} (d : Bool → ℤ)
    (hx : A.Grade (fun t ↦ 1 / 15 + d t) x) :
    T (A.word w x) (A.top (spin q)) (A.top (spin q)) =
      (descendantFactor d w : ℂ) * T x (A.top (spin q)) (A.top (spin q)) := by
  induction w generalizing d x with
  | nil => simp [Frame.word, descendantFactor]
  | cons a w ih =>
    obtain ⟨s,m⟩ := a
    have hm : m < 0 := hw _ List.mem_cons_self
    have hh : A.Grade (fun t ↦ 1 / 15 + (raiseLevel d s m t : ℂ)) ((A.action s).mode m x) := by
      simpa only [raiseLevel, Int.cast_sub, apply_ite Int.cast, Int.cast_zero, add_sub_assoc]
        using hx.mode s m
    rw [Frame.word, LinearMap.comp_apply,
      ih (fun a ha ↦ hw a (List.mem_cons_of_mem _ ha)) _ hh,
      mode_on_first h hc hx _ _ s hm, spin_weight, descendantFactor]
    push_cast
    ring

variable {S : ArmInput} {P : Probes Label} {L : Realization P S.F} {q : Bool}

/-- Every negative-mode word on the first spin has a nonzero three-point
matrix element. The two remaining spins are highest-weight vectors. -/
theorem Calibration.descendants (ha : Calibration P q) (ch : Channels S.F S.K)
    (h : SphereTensor L A c T) (hc : StandardFirst (c 0))
    (w : Modes) (hw : ∀ a ∈ w, a.2 < 0) :
    let z := T (A.word w (A.top (spin q))) (A.top (spin q)) (A.top (spin q))
    z = (descendantFactor 0 w : ℂ) * S.K ∧ 0 < z.re := by
  have ht : A.Grade (fun t ↦ 1 / 15 + ((0 : Bool → ℤ) t : ℂ)) (A.top (spin q)) := by
    intro t
    simp [(A.highest (spin q) t).energy, spin_weight]
  dsimp only
  rw [spin_word_first h.ward hc q w hw 0 ht, h.primary, ha.primary ch]
  refine ⟨rfl, ?_⟩
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (descendantFactor_pos w hw 0 fun _ ↦ le_rfl) S.K_pos

end StatMech.ThreeState.SpinAnchor
