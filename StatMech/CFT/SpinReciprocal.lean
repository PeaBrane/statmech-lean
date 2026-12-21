module

public import StatMech.CFT.SpinResidues
import Mathlib.Tactic.Module

/-!
# Testing the charged spin descendants from infinity

In the chart `w = 1/z`, the active vector field is `w^(1-n) - w` for `n > 0`.
The field in the finite plane is `z - z^(1+n)`. The spectators are now zero and one,
in that order. Moving the contour to zero picks out a positive mode as well as a
zero mode. This gives a second test on level two when the spectator at one is a top.
More generally, a single opposite word through level `2N` detects any given nonzero
linear combination through level `N` on the first leg of a nonzero primary triple.
The tensor obeying the three Ward identities is still an input.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.SpinAnchor
open GradeTransfer ProductSupport ProbeSewing SquareBox

namespace ThirdContour
open FirstContour

/-- In the finite chart the inversion Jacobian reverses the sign of the field
with opposite mode index. The polynomial continuation includes zero. -/
theorem finite_field {m : ℤ} (hm : m < 0) (z : ℂ) :
    reciprocal m z = -field (-m) z := by
  have he : (((-m).toNat + 1 : ℕ) : ℤ) = -m + 1 := by omega
  rw [reciprocal, field, ← zpow_natCast, he, neg_sub]

/-- The two outer charts exchange roles. At one we use the finite coordinate
`z - 1`, keeping the original orientation there. -/
def residues : Residues where
  self := FirstContour.residues.self
  next := FirstContour.residues.last
  last s m k := -FirstContour.residues.next s (-m) k

theorem expansion_infinity (s : Bool) (m : ℤ) (w : ℂ) :
    field m w = w ^ (m + 1) - residues.self s m * w :=
  FirstContour.expansion_zero s m w

theorem expansion_zero (s : Bool) (m : ℤ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ residues.next s m k * z ^ (k + 1)) (-reciprocal m z) :=
  FirstContour.expansion_infinity s m z

theorem expansion_one (s : Bool) {m : ℤ} (hm : m < 0) {z : ℂ} (hz : ‖z - 1‖ < 1) :
    HasSum (fun k : ℕ ↦ residues.last s m k * (z - 1) ^ (k + 1)) (-reciprocal m z) := by
  rw [finite_field hm]
  simpa only [residues, neg_mul] using (FirstContour.expansion_one s (-m) hz).neg

theorem zero_modes (s : Bool) {m : ℤ} (hm : m < 0) :
    residues.self s m = 1 ∧ residues.next s m 0 = -1 ∧ residues.last s m 0 = -(m : ℂ) := by
  obtain ⟨ha, _, hb⟩ := standardFirst s m hm
  refine ⟨ha, hb, ?_⟩
  simp [residues, FirstContour.residues, signedCoeff_zero, (field_deriv_one (-m)).deriv]

theorem next_positive (s : Bool) (m : ℤ) {k : ℕ} (hk : 0 < k) :
    residues.next s m k = if (k : ℤ) = -m then 1 else 0 :=
  FirstContour.last_positive s m hk

end ThirdContour

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {A : Frame H} {T : Tensor H}
  {c : Fin 3 → Residues}

/-- Moving a negative mode from infinity with a primary at one. No energy
or highest-weight assumption is needed on either outer state. -/
theorem move_third (h : Ward A c T) (hc : c 2 = ThirdContour.residues)
    (x : H) (i : Label) (z : H) (s : Bool) {m : ℤ} (hm : m < 0) :
    T x (A.top i) ((A.action s).mode m z) =
      T ((A.action s).mode (-m) x) (A.top i) z + T x (A.top i) ((A.action s).mode 0 z) -
        T ((A.action s).mode 0 x) (A.top i) z - m * weight i s * T x (A.top i) z := by
  have hs := h.third.move s m hm z x (A.top i)
  simp only [rotate, hc] at hs
  obtain ⟨ha, hb, hd⟩ := ThirdContour.zero_modes s hm
  rw [ha] at hs
  have ht := (hasSum_ite_eq (0 : ℕ)
    (-T ((A.action s).mode 0 x) (A.top i) z - m * weight i s * T x (A.top i) z)).add
      (hasSum_ite_eq (-m).toNat (T ((A.action s).mode (-m) x) (A.top i) z))
  have he := hs.unique (ht.congr_fun (by
    intro k
    by_cases hk : k = 0
    · subst k
      have hw := h.second.smul (weight i s) (A.top i) z x
      simp only [rotate] at hw
      rw [hb, hd, Nat.cast_zero, (A.highest i s).energy, hw, ite_eq_left rfl,
        ite_eq_right (by omega)]
      ring
    have hp : 0 < (k : ℤ) := by omega
    have hz := h.second.smul 0 (A.top i) z x
    simp only [rotate, zero_smul, zero_mul] at hz
    rw [ite_eq_right hk, ThirdContour.next_positive s m (by omega), (A.highest i s).positive k hp,
      hz, mul_zero, add_zero, zero_add]
    by_cases hn : (k : ℤ) = -m
    · rw [ite_eq_left hn, ite_eq_left (by omega), hn, one_mul]
    rw [ite_eq_right hn, ite_eq_right (by omega), zero_mul]))
  linear_combination he

theorem mode_on_third (h : Ward A c T) (hc : c 2 = ThirdContour.residues)
    (s : Bool) {m : ℤ} (hm : m < 0) {x z : H} {a b : ℂ}
    (hx : (A.action s).mode 0 x = a • x) (i : Label) (hz : (A.action s).mode 0 z = b • z) :
    T x (A.top i) ((A.action s).mode m z) =
      T ((A.action s).mode (-m) x) (A.top i) z + (b - a - m * weight i s) * T x (A.top i) z := by
  have hw := h.third.smul b z x (A.top i)
  simp only [rotate] at hw
  rw [move_third h hc x i z s hm, hx, hz, h.first.smul, hw]
  ring

/-- The two chiral words of level two, with arbitrary complex coefficients. -/
def spinLevelTwo (A : Frame H) (q s : Bool) (a b : ℂ) : H :=
  let v := A.top (spin q)
  let R := A.action s
  a • R.mode (-2) v + b • R.mode (-1) (R.mode (-1) v)

theorem spinLevelTwo_energy (A : Frame H) (q s : Bool) (a b : ℂ) :
    (A.action s).mode 0 (spinLevelTwo A q s a b) = (31 / 15 : ℂ) • spinLevelTwo A q s a b := by
  have he := (A.highest (spin q) s).energy
  rw [spinLevelTwo, map_add, map_smul, map_smul, Virasoro.energy_shift he,
    Virasoro.energy_shift (Virasoro.energy_shift he (-1)), spin_weight]
  norm_num
  module

theorem spinLevelTwo_one (A : Frame H) (q s : Bool) (a b : ℂ) :
    (A.action s).mode 1 (spinLevelTwo A q s a b) =
      (3 * a + 34 / 15 * b) • (A.action s).mode (-1) (A.top (spin q)) := by
  have hv := A.highest (spin q) s
  rw [spinLevelTwo, map_add, map_smul, map_smul, hv.mode_one_two, hv.mode_one_sq, spin_weight]
  module

/-- The quasiprimary line has slope `-45/34`, distinct from the kernel of the
test with two primary spectators. -/
theorem spinLevelTwo_quasiprimary_iff (A : Frame H) (q s : Bool) (a b : ℂ) :
    (A.action s).mode 1 (spinLevelTwo A q s a b) = 0 ↔ b = -(45 / 34) * a := by
  have hn : (A.action s).mode (-1) (A.top (spin q)) ≠ 0 := by
    intro he
    have ht := congrArg (A.test (spin q)) (A.highest (spin q) s).mode_one_one
    rw [he, map_zero, map_zero, map_smul, A.dual, spin_weight] at ht
    norm_num at ht
  rw [spinLevelTwo_one, smul_eq_zero, or_iff_left hn]
  constructor
  · intro he
    linear_combination 15 / 34 * he
  intro he
  rw [he]
  ring

theorem spinLevelTwo_two (A : Frame H) (q s : Bool) (a b : ℂ) :
    (A.action s).mode 2 (spinLevelTwo A q s a b) =
      (2 / 3 * a + 2 / 5 * b) • A.top (spin q) := by
  have hv := A.highest (spin q) s
  rw [spinLevelTwo, map_add, map_smul, map_smul, hv.mode_two_two, hv.mode_two_sq, spin_weight]
  module

theorem spinLevelTwo_top (h : Ward A c T) (hc : StandardFirst (c 0)) (q s : Bool) (a b : ℂ) :
    let v := A.top (spin q)
    T (spinLevelTwo A q s a b) v v = (2 / 15 * a + 16 / 225 * b) * T v v v := by
  have hv : A.Grade (weight (spin q)) (A.top (spin q)) := fun t ↦ (A.highest (spin q) t).energy
  dsimp only
  rw [spinLevelTwo, h.first.add, h.first.smul, h.first.smul,
    mode_on_first h hc hv _ _ s (show (-2 : ℤ) < 0 by decide),
    mode_on_first h hc (hv.mode s (-1)) _ _ s (show (-1 : ℤ) < 0 by decide),
    mode_on_first h hc hv _ _ s (show (-1 : ℤ) < 0 by decide), spin_weight]
  norm_num
  ring

theorem spinLevelTwo_mixed (h : Ward A c T) (hc : c 2 = ThirdContour.residues)
    (q s : Bool) (a b : ℂ) :
    let v := A.top (spin q)
    let x := spinLevelTwo A q s a b
    T x v ((A.action s).mode (-2) v) =
      (2 / 3 * a + 2 / 5 * b) * T v v v - 28 / 15 * T x v v := by
  dsimp only
  rw [mode_on_third h hc s (show (-2 : ℤ) < 0 by decide) (spinLevelTwo_energy A q s a b)
    (spin q) (A.highest (spin q) s).energy, neg_neg, spinLevelTwo_two, h.first.smul, spin_weight]
  push_cast
  ring

variable {S : ArmInput} {P : Probes Label} {L : Realization P S.F} {q : Bool} {d : Residues}

/-- The level-two kernel of the top test is detected by a single descendant
at infinity. Its first positive mode also shows that it is not quasiprimary. -/
theorem Calibration.mixed_level_two (ha : Calibration P q) (ch : Channels S.F S.K)
    (h : SphereTensor L A ![FirstContour.residues, d, ThirdContour.residues] T) (s : Bool) :
    let v := A.top (spin q)
    let x := spinLevelTwo A q s 1 (-(15 / 8))
    T x v v = 0 ∧ T x v ((A.action s).mode (-2) v) = -(S.K : ℂ) / 12 ∧
      T x v ((A.action s).mode (-2) v) ≠ 0 ∧ (A.action s).mode 1 x ≠ 0 := by
  dsimp only
  rw [spinLevelTwo_mixed h.ward rfl, spinLevelTwo_top h.ward FirstContour.standardFirst,
    h.primary, ha.primary ch]
  simp only [Ne, spinLevelTwo_quasiprimary_iff]
  norm_num [S.K_pos.ne']
  ring

/-- The top and the level-two test at infinity jointly separate both coefficients
in a single chirality, without assuming a positive metric on the descendant space. -/
theorem Calibration.separate_level_two (ha : Calibration P q) (ch : Channels S.F S.K)
    (h : SphereTensor L A ![FirstContour.residues, d, ThirdContour.residues] T)
    (s : Bool) (a b : ℂ) :
    let v := A.top (spin q)
    let x := spinLevelTwo A q s a b
    T x v v = 0 ∧ T x v ((A.action s).mode (-2) v) = 0 ↔ a = 0 ∧ b = 0 := by
  have hk := Complex.ofReal_ne_zero.mpr S.K_pos.ne'
  dsimp only
  rw [spinLevelTwo_mixed h.ward rfl, spinLevelTwo_top h.ward FirstContour.standardFirst,
    h.primary, ha.primary ch]
  constructor
  · rintro ⟨h₀, h₂⟩
    rw [h₀, mul_zero, sub_zero] at h₂
    have ht := (mul_eq_zero.mp h₀).resolve_right hk
    have hu := (mul_eq_zero.mp h₂).resolve_right hk
    constructor
    · linear_combination 135 / 2 * ht - 12 * hu
    linear_combination -(225 / 2) * ht + 45 / 2 * hu
  rintro ⟨rfl, rfl⟩
  simp

/-- Finite linear combinations of negative-mode words on a single top with total
level at most `N`. Both chiralities count towards this budget. Allowing negative
budgets (where only zero is available) makes the mode shift exact. -/
inductive DescendantSpan (A : Frame H) (i : Label) : ℤ → H → Prop where
  | zero {N} : DescendantSpan A i N 0
  | top {N} (hn : 0 ≤ N) : DescendantSpan A i N (A.top i)
  | add {N x y} : DescendantSpan A i N x → DescendantSpan A i N y → DescendantSpan A i N (x + y)
  | smul {N x} (a : ℂ) : DescendantSpan A i N x → DescendantSpan A i N (a • x)
  | lower {N x} (s : Bool) (m : ℤ) (hm : m < 0) : DescendantSpan A i (N + m) x →
      DescendantSpan A i N ((A.action s).mode m x)

namespace DescendantSpan
variable {i : Label} {N : ℤ} {x : H}

theorem mono (hx : DescendantSpan A i N x) {M : ℤ} (hm : N ≤ M) :
    DescendantSpan A i M x := by
  induction hx generalizing M with
  | zero => exact .zero
  | top hn => exact .top (hn.trans hm)
  | add _ _ ih ik => exact .add (ih hm) (ik hm)
  | smul a _ ih => exact .smul a (ih hm)
  | lower s m hn _ ih => exact .lower s m hn (ih (by omega))

/-- Sum of the energy shifts across the two chiralities. -/
def wordLevel (w : Modes) : ℤ := (w.map fun a ↦ -a.2).sum

private theorem append_mode (A : Frame H) (w : Modes) (s : Bool) (m : ℤ) (x : H) :
    A.word (w ++ [(s, m)]) x = (A.action s).mode m (A.word w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih ((A.action a.1).mode a.2 x)

/-- Reversal and negation convert an opposite word into a test of the same level. -/
theorem as_bra (A : Frame H) (i : Label) (w : Modes) (hw : ∀ a ∈ w, a.2 < 0) :
    ∃ u : Modes, (∀ a ∈ u, 0 < a.2) ∧ (u.map Prod.snd).sum = wordLevel w ∧
      A.bra (dual i) u = A.word w (A.top i) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], by simp, rfl, by simp [Frame.bra, Frame.word]⟩
  | append_singleton w a ih =>
    obtain ⟨s, m⟩ := a
    have hm : m < 0 := hw _ (List.mem_append_right w List.mem_cons_self)
    obtain ⟨u, hu, hl, he⟩ := ih (fun a ha ↦ hw a (List.mem_append_left _ ha))
    refine ⟨(s, -m) :: u, List.forall_mem_cons.mpr ⟨neg_pos.mpr hm, hu⟩, ?_, ?_⟩
    · simp [hl, wordLevel, add_comm]
    rw [Frame.bra, neg_neg, he, append_mode]

/-- A submodule containing every individual word through this level contains the span. -/
theorem into (hx : DescendantSpan A i N x) (W : Submodule ℂ H)
    (hw : ∀ w : Modes, (∀ a ∈ w, a.2 < 0) → wordLevel w ≤ N → A.word w (A.top i) ∈ W) :
    x ∈ W := by
  induction hx generalizing W with
  | zero => exact W.zero_mem
  | top hn => exact hw [] (by simp) (by simpa [wordLevel] using hn)
  | add _ _ ih ik => exact W.add_mem (ih W hw) (ik W hw)
  | smul a _ ih => exact W.smul_mem a (ih W hw)
  | lower s m hm _ ih =>
    apply ih (W.comap ((A.action s).mode m))
    intro w hneg hle
    rw [Submodule.mem_comap, ← append_mode]
    apply hw
    · intro a ha
      rcases List.mem_append.mp ha with hw' | hs
      · exact hneg a hw'
      rw [List.mem_singleton.mp hs]
      exact hm
    simp only [wordLevel, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil] at hle ⊢
    omega

theorem negative (hx : DescendantSpan A i N x) (hn : N < 0) : x = 0 := by
  induction hx with
  | zero => rfl
  | top => omega
  | add _ _ ih ik => rw [ih hn, ik hn, add_zero]
  | smul a _ ih => rw [ih hn, smul_zero]
  | lower s m hm _ ih => rw [ih (by omega), map_zero]

theorem mode (hx : DescendantSpan A i N x) (s : Bool) (m : ℤ) :
    DescendantSpan A i (N - m) ((A.action s).mode m x) := by
  induction hx generalizing s m with
  | zero => rw [map_zero]; exact .zero
  | top hn =>
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · exact .lower s m hm (.top (by omega))
    · rw [(A.highest i s).energy]
      exact .smul _ (.top (by omega))
    rw [(A.highest i s).positive m hm]
    exact .zero
  | add _ _ ih ik => rw [map_add]; exact .add (ih s m) (ik s m)
  | smul a _ ih => rw [map_smul]; exact .smul a (ih s m)
  | lower t k hk hv ih =>
    by_cases he : s = t
    · subst t
      rw [(A.action s).comm]
      refine .add (.add (.lower s k hk ((ih s m).mono (by omega)))
        (.smul _ ((ih s (m + k)).mono (by omega)))) ?_
      split
      · exact .smul _ (hv.mono (by omega))
      exact .zero
    rw [A.commute s t he]
    exact .lower t k hk ((ih s m).mono (by omega))

theorem word (hx : DescendantSpan A i N x) (w : Modes) :
    DescendantSpan A i (N + wordLevel w) (A.word w x) := by
  induction w generalizing N x with
  | nil => simpa [wordLevel, Frame.word] using hx
  | cons a w ih =>
    obtain ⟨s, m⟩ := a
    rw [Frame.word, LinearMap.comp_apply]
    apply (ih (hx.mode s m)).mono
    simp [wordLevel, sub_eq_add_neg, add_assoc]

theorem iff_mem_span :
    DescendantSpan A i N x ↔ x ∈ Submodule.span ℂ
      {y | ∃ w : Modes, (∀ a ∈ w, a.2 < 0) ∧ wordLevel w ≤ N ∧ y = A.word w (A.top i)} := by
  constructor
  · exact fun hx ↦ hx.into _ fun w hn hl ↦ Submodule.subset_span ⟨w, hn, hl, rfl⟩
  intro hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, _, hl, rfl⟩ := hy
    have hv : DescendantSpan A i 0 (A.top i) := .top le_rfl
    exact (hv.word w).mono (by simpa using hl)
  | zero => exact .zero
  | add _ _ _ _ ih ik => exact .add ih ik
  | smul a _ _ ih => exact .smul a ih

theorem test (hx : DescendantSpan A i N x) {j : Label} (hj : j ≠ i) : A.test j x = 0 := by
  induction hx with
  | zero => exact map_zero _
  | top => rw [A.dual, ite_eq_right hj]
  | add _ _ ih ik => rw [map_add, ih, ik, add_zero]
  | smul a _ ih => rw [map_smul, ih, smul_zero]
  | lower s m hm => exact A.lower j s m hm _

private theorem word_zero {x : H} (ht : ∀ j, A.test j x = 0)
    (hp : ∀ s m, 0 < m → (A.action s).mode m x = 0)
    (i : Label) (w : Modes) (hw : ∀ a ∈ w, 0 ≤ a.2) : A.test i (A.word w x) = 0 := by
  induction w generalizing x with
  | nil => exact ht i
  | cons a w ih =>
    obtain ⟨s, m⟩ := a
    have hm : 0 ≤ m := hw _ List.mem_cons_self
    rw [Frame.word, LinearMap.comp_apply]
    rcases hm.eq_or_lt with rfl | hm
    · refine ih (fun j ↦ by rw [A.test_energy, ht j, mul_zero]) ?_
        (fun a ha ↦ hw _ (List.mem_cons_of_mem _ ha))
      intro t n hn
      by_cases he : t = s
      · subst t
        rw [(A.action s).comm, ite_eq_right (by omega), add_zero, hp _ _ hn]
        simp [hp s n hn]
      rw [A.commute t s he, hp _ _ hn, map_zero]
    rw [hp _ _ hm, map_zero, map_zero]

/-- Reducedness excludes a second singular vector even for a mixture of levels. -/
theorem singular (hx : DescendantSpan A i N x)
    (hp : ∀ s m, 0 < m → (A.action s).mode m x = 0) : x = A.test i x • A.top i := by
  apply sub_eq_zero.mp
  apply A.separate
  intro j w hw
  rw [map_zero, map_zero]
  refine word_zero ?_ ?_ j w hw
  · intro k
    rw [map_sub, map_smul, A.dual]
    by_cases he : k = i
    · simp [he]
    simp [he, hx.test he]
  intro s m hm
  rw [map_sub, map_smul, hp s m hm, (A.highest i s).positive m hm, smul_zero, sub_zero]

end DescendantSpan

/-- With the middle primary fixed, opposite descendants through total level `2N`
separate the entire span through level `N`, including mixtures of levels and
chiralities. Only the reciprocal Ward move and a nonzero top value are needed. -/
theorem separate_third (h : Ward A c T) (hc : c 2 = ThirdContour.residues) {i j k : Label}
    (hv : T (A.top i) (A.top j) (A.top k) ≠ 0) (N : ℕ) {x : H}
    (hx : DescendantSpan A i N x)
    (ht : ∀ z, DescendantSpan A k (2 * (N : ℤ)) z → T x (A.top j) z = 0) : x = 0 := by
  induction N using Nat.strong_induction_on generalizing x with
  | ind N ih =>
    -- Subtract consecutive moves to remove the zero mode of x. The two new probes
    -- cost at most 2(N - m) + m + 1 ≤ 2N levels.
    have he (s : Bool) (m : ℤ) (hm : 0 < m) :
        (A.action s).mode m x = (A.action s).mode (m + 1) x := by
      by_cases hbig : (N : ℤ) < m
      · rw [(hx.mode s m).negative (by omega), (hx.mode s (m + 1)).negative (by omega)]
      apply sub_eq_zero.mp
      rw [sub_eq_add_neg, ← neg_one_smul ℂ ((A.action s).mode (m + 1) x)]
      refine ih ((N : ℤ) - m).toNat (by omega)
        (.add ((hx.mode s m).mono (by omega))
          (.smul _ ((hx.mode s (m + 1)).mono (by omega)))) ?_
      intro z hz
      have hu (r : ℤ) (hr : 0 < r) (hr' : r ≤ m + 1) :
          T ((A.action s).mode r x) (A.top j) z = T ((A.action s).mode 0 x) (A.top j) z := by
        have heq := move_third h hc x j z s (show -r < 0 by omega)
        rw [neg_neg, ht _ ((hz.mode s (-r)).mono (by omega)),
          ht _ ((hz.mode s 0).mono (by omega)), ht _ (hz.mono (by omega))] at heq
        linear_combination -heq
      rw [h.first.add, h.first.smul, hu m hm (by omega), hu (m + 1) (by omega) le_rfl]
      ring
    have hp (s : Bool) (m : ℤ) (hm : 0 < m) : (A.action s).mode m x = 0 := by
      have hall (k : ℕ) : (A.action s).mode m x = (A.action s).mode (m + k) x := by
        induction k with
        | zero => simp
        | succ k ih => rw [ih, Nat.cast_succ, ← add_assoc, he s (m + k) (by omega)]
      exact (hall N).trans ((hx.mode s (m + N)).negative (by omega))
    have hs := hx.singular hp
    have hz := ht (A.top k) (.top (by omega))
    rw [hs, h.first.smul] at hz
    rw [hs, (mul_eq_zero.mp hz).resolve_right hv, zero_smul]

/-- The detecting probe can be chosen as a single word, possibly the empty one. -/
theorem detect_third (h : Ward A c T) (hc : c 2 = ThirdContour.residues) {i j k : Label}
    (hv : T (A.top i) (A.top j) (A.top k) ≠ 0) (N : ℕ) {x : H}
    (hx : DescendantSpan A i N x) (hne : x ≠ 0) :
    ∃ w : Modes, (∀ a ∈ w, a.2 < 0) ∧ DescendantSpan.wordLevel w ≤ 2 * (N : ℤ) ∧
      T x (A.top j) (A.word w (A.top k)) ≠ 0 := by
  let f : H →ₗ[ℂ] ℂ :=
    { toFun := T x (A.top j)
      map_add' := fun z z' ↦ h.third.add z z' x (A.top j)
      map_smul' := fun r z ↦ h.third.smul r z x (A.top j) }
  by_contra! ht
  apply hne
  refine separate_third h hc hv N hx ?_
  intro z hz
  exact hz.into (LinearMap.ker f) ht

theorem Calibration.detect_descendant (ha : Calibration P q) (ch : Channels S.F S.K)
    (h : SphereTensor L A c T) (hc : c 2 = ThirdContour.residues)
    (N : ℕ) {x : H} (hx : DescendantSpan A (spin q) N x) (hne : x ≠ 0) :
    ∃ w : Modes, (∀ a ∈ w, a.2 < 0) ∧ DescendantSpan.wordLevel w ≤ 2 * (N : ℤ) ∧
      T x (A.top (spin q)) (A.word w (A.top (spin q))) ≠ 0 :=
  detect_third h.ward hc (ha.nonzero ch h).1 N hx hne

/-- The detected amplitude is a nonzero coordinate of a finite-grade product.
The incoming test is on the dual of the third top, with its parity applied once. -/
theorem nonzero_output_third (h : Ward A c T) (hc : c 2 = ThirdContour.residues) {i j k : Label}
    (hv : T (A.top i) (A.top j) (A.top k) ≠ 0) (N : ℕ) {x : H}
    (hx : DescendantSpan A i N x) (hne : x ≠ 0) :
    ∃ u : Modes, (∀ a ∈ u, 0 < a.2) ∧ (u.map Prod.snd).sum ≤ 2 * (N : ℤ) ∧
      ∃ v, Output A T (fun t ↦ weight (dual k) t + shift t u) x (A.top j) v ∧
        A.test (dual k) (A.word u v) ≠ 0 ∧ v ≠ 0 := by
  obtain ⟨w, hw, hl, ht⟩ := detect_third h hc hv N hx hne
  obtain ⟨u, hu, hs, he⟩ := DescendantSpan.as_bra A k w hw
  let e : Bool → ℂ := fun t ↦ weight (dual k) t + shift t u
  obtain ⟨v, ho, _⟩ := h.existsUnique_output e x (A.top j)
  have hr : reaches e (dual k) u := fun t ↦ add_sub_cancel_right _ _
  have hn : A.test (dual k) (A.word u v) ≠ 0 := by
    rw [ho.read (dual k) u (fun a ha ↦ (hu a ha).le) hr, he]
    exact mul_ne_zero (parity_ne _) ht
  refine ⟨u, hu, hs.trans_le hl, v, ho, hn, ?_⟩
  intro hz
  exact hn (by rw [hz, map_zero, map_zero])

end StatMech.ThreeState.SpinAnchor
