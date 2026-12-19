module

public import StatMech.Potts.SpinScaling

/-!
# A centered neutral pair with arbitrary spectator spins

When the two inserted sites are connected, their opposite charges cancel on their
common cluster. This splits the centered moment into an FK covariance and the probability
of a neutral configuration with two distinct clusters reaching the spectators. Both
terms are nonnegative without a separation assumption at the lattice level.
-/
@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace StatMech.ThreeState

variable {n : ℕ}

def withPair {α : Type*} (u v : α) (x : Fin n → α) : Fin (n + 2) → α :=
  Fin.cons u (Fin.cons v x)

theorem withPair_separated {α : Type*} {u v : α} {x : Fin n → α}
    (h : Function.Injective (withPair u v x)) : u ≠ v ∧ Function.Injective x := by
  simp only [withPair, Fin.cons_injective_iff] at h
  exact ⟨fun he ↦ h.1 ⟨0, by simp [he]⟩, h.2.2⟩

namespace SpinMesh

variable (M : SpinMesh) (b : Bool) (s : Fin n → Bool) (x y : ℂ) (z : Fin n → ℂ)

/-- The covariance of two FK indicators, with no field normalization. -/
def covariance (P Q : Finset M.E → Prop) : ℝ :=
  M.event 0 (fun A ↦ P A ∧ Q A) - M.event 0 P * M.event 0 Q

theorem covariance_nonneg {P Q : Finset M.E → Prop} (hP : Monotone P) (hQ : Monotone Q) :
    0 ≤ M.covariance P Q :=
  sub_nonneg.mpr (M.event_product hP hQ (fun _ hp hq ↦ ⟨hp, hq⟩) 0 0)

/-- Every marked cluster of a neutral configuration contains at least two insertions. -/
theorem balanced_reaches {A : Finset M.E} (h : M.balanced s z A) (i : Fin n) :
    ∃ j, j ≠ i ∧ M.linked (z j) (z i) A := by
  by_contra! he
  have hc := h (M.net.block A (M.site (z i)))
  unfold fiberCharge at hc
  rw [sum_filter, sum_eq_single i] at hc
  · have hn : clock (s i) ≠ 0 := by cases s i <;> decide
    simp [hn] at hc
  · intro j _ hj
    exact ite_eq_right (he j hj)
  simp

private theorem clock_neg : clock (!b) = -clock b := by cases b <;> decide

private theorem pair_charge (A : Finset M.E) :
    M.balanced (withPair b (!b) s) (withPair x y z) A ↔
      ∀ c : M.net.Cluster A,
        (if M.net.block A (M.site x) = c then clock b else 0) +
        ((if M.net.block A (M.site y) = c then -clock b else 0) +
          fiberCharge (M.net.block A ∘ M.site ∘ z) (clock ∘ s) c) = 0 := by
  unfold balanced Network.Neutral
  apply forall_congr'
  intro c
  unfold fiberCharge
  rw [sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Function.comp_apply, withPair, Fin.cons_zero, Fin.cons_succ, clock_neg, sum_filter]

/-- On the connection event, testing all charges is the same as testing the spectators. -/
theorem balanced_withPair {A : Finset M.E} (ha : M.linked x y A) :
    M.balanced (withPair b (!b) s) (withPair x y z) A ↔ M.balanced s z A := by
  rw [M.pair_charge b s x y z A]
  change M.net.block A (M.site x) = M.net.block A (M.site y) at ha
  unfold balanced Network.Neutral
  apply forall_congr'
  intro c
  rw [ha]
  split <;> simp

def pairRemainder (A : Finset M.E) : Prop :=
  M.balanced (withPair b (!b) s) (withPair x y z) A ∧ ¬M.linked x y A

/-- A disconnected neutral pair forces two distinct clusters to reach spectators. -/
theorem remainder_reaches {A : Finset M.E} (h : M.pairRemainder b s x y z A) :
    ∃ i j, i ≠ j ∧ M.linked x (z i) A ∧ M.linked y (z j) A ∧ ¬M.linked (z i) (z j) A := by
  have hc := (M.pair_charge b s x y z A).mp h.1
  have hxy : M.net.block A (M.site x) ≠ M.net.block A (M.site y) := h.2
  have hb : clock b ≠ 0 := by cases b <;> decide
  have reach (c : M.net.Cluster A)
      (hp : fiberCharge (M.net.block A ∘ M.site ∘ z) (clock ∘ s) c ≠ 0) :
      ∃ i, M.net.block A (M.site (z i)) = c := by
    by_contra! he
    exact hp (by simp [fiberCharge, he])
  obtain ⟨i, hi⟩ := reach (M.net.block A (M.site x)) (by
    intro hz
    simpa [hxy.symm, hz, hb] using hc (M.net.block A (M.site x)))
  obtain ⟨j, hj⟩ := reach (M.net.block A (M.site y)) (by
    intro hz
    simpa [hxy, hz, hb] using hc (M.net.block A (M.site y)))
  have hn : M.net.block A (M.site (z i)) ≠ M.net.block A (M.site (z j)) := by
    rwa [hi, hj]
  exact ⟨i, j, fun h ↦ hn (by rw [h]), hi.symm, hj.symm, hn⟩

/-- The unnormalized neutral-pair identity, with the two nonnegative terms separated. -/
theorem neutral_identity :
    M.event 0 (M.balanced (withPair b (!b) s) (withPair x y z)) -
      M.event 0 (M.linked x y) * M.event 0 (M.balanced s z) =
    M.covariance (M.linked x y) (M.balanced s z) + M.event 0 (M.pairRemainder b s x y z) := by
  unfold covariance
  rw [sub_add_eq_add_sub, sub_left_inj]
  unfold event
  rw [← mul_add, ← Weight.expect_add]
  apply congrArg
  apply congrArg
  funext A
  unfold pairRemainder
  by_cases ha : M.linked x y A
  · simp [ha, M.balanced_withPair b s x y z ha]
  simp [ha]

theorem pair_covariance_nonneg :
    0 ≤ M.covariance (M.linked x y) (M.balanced s z) :=
  M.covariance_nonneg (M.linked_mono x y) (M.net.neutral_mono _ _)

/-- Insert the normalization factors only after taking the FK covariance. -/
def centeredFK : ℝ :=
  M.scale ^ (n + 2) * (M.covariance (M.linked x y) (M.balanced s z) +
    M.event 0 (M.pairRemainder b s x y z))

theorem centeredFK_nonneg : 0 ≤ M.centeredFK b s x y z :=
  mul_nonneg (pow_nonneg M.pos.le _)
    (add_nonneg (M.pair_covariance_nonneg s x y z) (M.event_nonneg _ _))

private theorem event_scale (m : ℕ) (P : Finset M.E → Prop) :
    M.event m P = M.scale ^ m * M.event 0 P := by
  simp only [event, pow_zero, one_mul]

theorem centeredFK_eq :
    M.centeredFK b s x y z =
      M.event (n + 2) (M.balanced (withPair b (!b) s) (withPair x y z)) -
        M.event 2 (M.linked x y) * M.event n (M.balanced s z) := by
  rw [centeredFK, ← M.neutral_identity, M.event_scale (n + 2), M.event_scale 2, M.event_scale n,
    pow_add]
  ring

end SpinMesh

namespace SpinLimit

variable {M : ℕ → SpinMesh} {F : Correlations} (h : SpinLimit M F) (hp : PairScaling M)
  (b : Bool) (s : Fin n → Bool) (x y : ℂ) (z : Fin n → ℂ)

include h hp

/-- The mesh limit is taken at fixed separated locations, before any collision limit. -/
theorem centered_tendsto (hx : Function.Injective (withPair x y z)) :
    Tendsto (fun k ↦ ‖x - y‖ ^ ((4 : ℝ) / 15) * (M k).centeredFK b s x y z) atTop
      (𝓝 (‖x - y‖ ^ ((4 : ℝ) / 15) * (F (n + 2) (withPair b (!b) s) (withPair x y z)).re -
        (F n s z).re)) := by
  obtain ⟨hxy, hz⟩ := withPair_separated hx
  have hc : ‖x - y‖ ^ ((4 : ℝ) / 15) * ‖x - y‖ ^ ((-4 : ℝ) / 15) = 1 := by
    rw [← Real.rpow_add (norm_sub_pos_iff.mpr hxy)]
    norm_num
  have ht := ((h.balanced (withPair b (!b) s) hx).sub
    ((hp _ _ hxy).mul (h.balanced s hz))).const_mul (‖x - y‖ ^ ((4 : ℝ) / 15))
  rw [mul_sub, ← mul_assoc, hc, one_mul] at ht
  simpa only [SpinMesh.centeredFK_eq] using ht

/-- The nonnegative half of the centered-pair estimate needs no mixing bound. -/
theorem centered_nonneg (hx : Function.Injective (withPair x y z)) :
    0 ≤ ‖x - y‖ ^ ((4 : ℝ) / 15) * (F (n + 2) (withPair b (!b) s) (withPair x y z)).re -
      (F n s z).re :=
  ge_of_tendsto (h.centered_tendsto hp b s x y z hx)
    (Eventually.of_forall fun k ↦
      mul_nonneg (by positivity) ((M k).centeredFK_nonneg b s x y z))

/-- A real upper bound on the centered expression also bounds its complex norm. -/
theorem norm_centered (hx : Function.Injective (withPair x y z)) :
    ‖↑(‖x - y‖ ^ ((4 : ℝ) / 15)) * F (n + 2) (withPair b (!b) s) (withPair x y z) -
      F n s z‖ =
      ‖x - y‖ ^ ((4 : ℝ) / 15) * (F (n + 2) (withPair b (!b) s) (withPair x y z)).re -
        (F n s z).re := by
  conv_lhs =>
    rw [← h.real (withPair b (!b) s) hx, ← h.real s (withPair_separated hx).2,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (h.centered_nonneg hp b s x y z hx)]

omit hp in
theorem centered_nonneutral (hx : Function.Injective (withPair x y z))
    (hs : ∑ i, clock (s i) ≠ 0) :
    ‖x - y‖ ^ ((4 : ℝ) / 15) * (F (n + 2) (withPair b (!b) s) (withPair x y z)).re -
      (F n s z).re = 0 := by
  have hn : ∑ i, clock (withPair b (!b) s i) ≠ 0 := by
    have hb : clock (!b) = -clock b := by cases b <;> decide
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simpa [withPair, hb] using hs
  rw [h.selection (withPair b (!b) s) hx hn, h.selection s (withPair_separated hx).2 hs]
  simp

theorem centered_empty (s : Fin 0 → Bool) (z : Fin 0 → ℂ) (hxy : x ≠ y) :
    ‖x - y‖ ^ ((4 : ℝ) / 15) * (F 2 (withPair b (!b) s) (withPair x y z)).re -
      (F 0 s z).re = 0 := by
  have hx : Function.Injective (withPair x y z) := by
    simp [withPair, Fin.cons_injective_iff, hxy, Function.injective_of_subsingleton]
  rw [(h.base hp).two _ _ hx, (h.base hp).vacuum]
  have hb : withPair b (!b) s 0 ≠ withPair b (!b) s 1 := by
    cases b <;> simp [withPair]
  rw [ite_eq_right hb, Complex.ofReal_re, Complex.one_re]
  change ‖x - y‖ ^ ((4 : ℝ) / 15) * ‖x - y‖ ^ ((-4 : ℝ) / 15) - 1 = 0
  rw [← Real.rpow_add (norm_sub_pos_iff.mpr hxy)]
  norm_num

end SpinLimit

end StatMech.ThreeState
