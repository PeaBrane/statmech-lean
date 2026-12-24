module

public import StatMech.FK.Tiles.Closed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

/-!
# The factor of a closed strand

* `Diagram.SmallLoop.around_iff`: a small closed strand goes around a corner if its winding number
  is not zero there.
* `Diagram.SmallLoop.norm_part`: its factor is `2 cos lam`, or `2 |cos (lam + θ)|` around a distant
  point with the charge `θ`.
* `Diagram.norm_part_of_not_winds`: a closed strand which meets no string and does not wind around
  the torus has the factor `2 cos lam`.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {lam : ℝ} {r : ℕ} {D : Diagram M} {σ : Tile M → Bool} {f : Flag M}

/-- The small strand `S` goes around the corner `v`. -/
def Around (D : Diagram M) (r : ℕ) (S : Finset (Flag M)) (v : Tile M) : Prop := Small r S ∧
  (∀ f ∈ S, D.wall f = false ∧ ∃ a b : ℤ, |a| ≤ r ∧ |b| ≤ r ∧ f.1 = move v a b) ∧
    Odd #{k ∈ range (r + 1) | (move v (k : ℕ) (-1), (1 : Fin 4)) ∈ S}

theorem odd_wind {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} (I : Finset ℕ) (w : ℤ × ℤ) :
    Odd (wind A d I (corner w)) ↔ Odd #{j ∈ I | OnRay (corner w) (mid (A j) (d j))} := by
  have key : (2 : ℤ) ∣ wind A d I (corner w) -
      (#{j ∈ I | OnRay (corner w) (mid (A j) (d j))} : ℕ) := by
    rw [card_filter, Nat.cast_sum, wind, ← sum_sub_distrib]
    refine dvd_sum fun j _ ↦ ?_
    by_cases o : OnRay (corner w) (mid (A j) (d j))
    · obtain ⟨x, -, ⟨e, -⟩ | ⟨e, -⟩⟩ := mid_even o.1 <;>
        rw [ite_eq_left o, ite_eq_left o, e] <;> decide
    · simp [o]
  rw [← Int.odd_natCast, Int.odd_iff, Int.odd_iff]
  omega

namespace SmallLoop

variable {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ}

private theorem card_ray (h : D.SmallLoop r σ f A d b n) {w : ℤ × ℤ}
    (hw : ∀ j < n, |(A j).1 - w.1| ≤ r ∧ |(A j).2 - w.2| ≤ r) :
    #{j ∈ range n | OnRay (corner w) (mid (A j) (d j))} = #{k ∈ range (r + 1) |
      (move (place (f.1, 3) w) (k : ℕ) (-1), (1 : Fin 4)) ∈ D.strand σ f} := by
  have hr := h.reg.pos
  have hM := h.reg.size
  have hflag : ∀ k : ℕ, (move (place (f.1, 3) w) (k : ℕ) (-1), (1 : Fin 4)) =
      StatMech.Tiles.lift (f.1, 3) (w.1 + k, w.2 - 1) 1 := fun k ↦ by
    rw [lift_abs, place_abs]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [move] <;> push_cast <;> ring
  have hside : ∀ j, OnRay (corner w) (mid (A j) (d j)) → w.1 ≤ (A j).1 ∧
      mid (A j) (d j) = (2 * (A j).1, 2 * w.2 - 1) := fun j o ↦ by
    obtain ⟨x, e, ⟨-, e'⟩ | ⟨-, e'⟩⟩ := mid_even o.1 <;>
      · have := o.2
        rw [e] at this
        simp only [corner] at this
        have h₁ : (A j).1 = x := by rw [e']
        exact ⟨by omega, Prod.ext (by rw [h₁]; exact e) o.1⟩
  refine card_nbij (fun j ↦ ((A j).1 - w.1).toNat) (fun j hj ↦ ?_) (fun i hi j hj e ↦ ?_)
    fun k hk ↦ ?_
  · obtain ⟨hj, o⟩ := mem_filter.1 hj
    obtain ⟨h₁, h₂⟩ := hside j o
    have h₃ := (hw j (mem_range.1 hj)).1
    rw [abs_le] at h₃
    refine mem_filter.2 ⟨mem_range.2 (show ((A j).1 - w.1).toNat < r + 1 by omega), ?_⟩
    show (move (place (f.1, 3) w) (((A j).1 - w.1).toNat : ℕ) (-1), (1 : Fin 4)) ∈ D.strand σ f
    rw [hflag]
    refine h.lift_mem (mem_range.1 hj) (h₂.trans ?_)
    rw [Int.toNat_of_nonneg (by omega)]
    exact Prod.ext (by simp [mid, dir]) (by simp [mid, dir]; ring)
  · obtain ⟨hi, oi⟩ := mem_filter.1 hi
    obtain ⟨hj, oj⟩ := mem_filter.1 hj
    obtain ⟨h₁, h₂⟩ := hside i oi
    obtain ⟨h₃, h₄⟩ := hside j oj
    simp only at e
    refine h.loop.inj i j (mem_range.1 hi) (mem_range.1 hj) (h₂.trans (Eq.trans ?_ h₄.symm))
    rw [show (A i).1 = (A j).1 by omega]
  · obtain ⟨hk, hm⟩ := mem_filter.1 hk
    have hk := mem_range.1 hk
    rw [hflag] at hm
    have hmid : ∀ i, mid (A i) (d i) = (2 * (w.1 + k), 2 * w.2 - 1) → (A i).1 = w.1 + k →
        i < n → k ∈ (fun j ↦ ((A j).1 - w.1).toNat) ''
          ((range n).filter fun j ↦ OnRay (corner w) (mid (A j) (d j)) : Finset ℕ) := by
      intro i e e' hi
      refine ⟨i, mem_coe.2 (mem_filter.2 ⟨mem_range.2 hi, ?_⟩), ?_⟩
      · rw [e]; exact ⟨rfl, by simp only [corner]; omega⟩
      · simp only [e']; omega
    obtain ⟨j, hj, e | e⟩ := h.runs.mem_iff.1 hm
    · rw [← h.lift.run_eq] at e
      have h₁ := hw j hj
      rw [abs_le, abs_le] at h₁
      obtain ⟨e₁, e₂⟩ := lift_inj e (by simp only; rw [abs_lt]; omega)
        (by simp only; rw [abs_lt]; omega)
      refine hmid j ?_ (by rw [← e₁]) hj
      rw [← e₁, ← e₂]
      exact Prod.ext (by simp [mid, dir]) (by simp [mid, dir]; ring)
    · rw [h.lift.pass_eq] at e
      have h₁ := hw j hj
      rw [abs_le, abs_le] at h₁
      obtain ⟨e₁, e₂⟩ := lift_inj e (by simp only; rw [abs_lt]; omega)
        (by simp only; rw [abs_lt]; omega)
      obtain ⟨i, hi, g₁, g₂⟩ := h.loop.mid_mod (j + 1)
      refine hmid i ?_ ?_ hi
      · rw [← g₁, h.lift.walk.mid_succ, ← e₁, ← e₂]
        exact Prod.ext (by simp [mid, dir]) (by simp [mid, dir]; ring)
      · rw [← g₂, (h.lift.walk j).1, ← e₁, ← e₂]; simp [dir]

theorem around_iff (h : D.SmallLoop r σ f A d b n) {v : Tile M} :
    D.Around r (D.strand σ f) v ↔
      ∃ w, place (f.1, 3) w = v ∧ wind A d (range n) (corner w) ≠ 0 := by
  have hr := h.reg.pos
  have hM := h.reg.size
  constructor
  · rintro ⟨-, h₂, h₃⟩
    obtain ⟨-, a, c, ha, hc, e⟩ := h₂ f mem_strand_self
    have hv : place (f.1, 3) (-a, -c) = v := by
      rw [place_abs, e]
      refine Prod.ext ?_ ?_ <;> simp only [move] <;> push_cast <;> ring
    refine ⟨(-a, -c), hv, fun hz ↦ ?_⟩
    have hnear : ∀ j < n, |(A j).1 - -a| ≤ r ∧ |(A j).2 - -c| ≤ r := by
      intro j hj
      obtain ⟨-, a', c', ha', hc', e'⟩ := h₂ _ (h.mem hj)
      rw [h.lift.fst_eq, ← hv] at e'
      have hwin := h.lift.window hM h.small (fun j hj ↦ h.mem hj) h.runs.pos hj
      rw [h.start] at hwin
      simp only [sub_zero, abs_lt] at hwin
      rw [abs_le] at ha hc
      have := place_near (R := r + 1) e' (by omega) (by omega)
        (by simp only; rcases abs_cases ((A j).1 - -a) with ⟨q, -⟩ | ⟨q, -⟩ <;> omega)
        (by simp only; rcases abs_cases ((A j).2 - -c) with ⟨q, -⟩ | ⟨q, -⟩ <;> omega)
      simp only at this
      omega
    rw [← hv, ← h.card_ray (w := (-a, -c)) hnear, ← odd_wind, hz] at h₃
    exact absurd h₃ (by decide)
  · rintro ⟨w, rfl, hw⟩
    have hnear := fun j (hj : j < n) ↦ h.near hw hj
    refine ⟨h.small, fun g hg ↦ ⟨(h.free g hg).1, ?_⟩, ?_⟩
    · obtain ⟨j, hj, e⟩ := h.runs.mem_iff.1 hg
      have e' : g.1 = place (f.1, 3) (A j) := by
        rw [← h.lift.fst_eq]; rcases e with rfl | rfl <;> rfl
      refine ⟨(A j).1 - w.1, (A j).2 - w.2, (hnear j hj).1, (hnear j hj).2, ?_⟩
      rw [e', place_abs, place_abs]
      refine Prod.ext ?_ ?_ <;> simp only [move] <;> push_cast <;> ring
    · rw [← h.card_ray hnear, ← odd_wind]
      have h₁ := (h.loop.wind_corner w).resolve_left (by omega)
      rcases h.loop.turning_eq with t | t <;> rw [t] at h₁
      · rw [show wind A d (range n) (corner w) = 1 by omega]; decide
      · rw [show wind A d (range n) (corner w) = -1 by omega]; decide

end SmallLoop

/-- The factor of a closed strand without marked steps. -/
theorem norm_part_closed (hD : D.Regular r) {n : ℕ} (h : D.Runs σ f n) (hn : run σ f n = f)
    (hS : ∀ g ∈ D.strand σ f, D.wall g = false ∧ D.source g = none) {c : Flag M → Bool}
    (hc : D.Valid σ c) : ‖D.part lam σ c (D.strand σ f)‖ = 2 * |cos (lam / 4 *
      turning (fun j ↦ right σ (run σ f j)) n + ∑ j ∈ range n, D.string (pass σ (run σ f j)))| := by
  have hamp : ∏ g ∈ D.strand σ f, D.amp lam g = 1 := prod_eq_one fun g hg ↦ by
    simp [amp, (hS g hg).1]
  have hslope : ∀ g ∈ D.strand σ f, D.slope lam g = D.string g / 2 := fun g hg ↦ by
    simp [slope, (hS g hg).1]
  have hsum : ∑ j ∈ range n, (D.slope lam (pass σ (run σ f j)) - D.slope lam (run σ f j)) =
      ∑ j ∈ range n, D.string (pass σ (run σ f j)) := by
    have e₁ := sum_range_succ (fun j ↦ D.string (run σ f j)) n
    have e₂ := sum_range_succ' (fun j ↦ D.string (run σ f j)) n
    rw [hn] at e₁
    rw [show run σ f 0 = f from rfl] at e₂
    have e₃ : ∑ j ∈ range n, D.string (run σ f (j + 1)) =
        -∑ j ∈ range n, D.string (pass σ (run σ f j)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ ↦ by rw [run, hD.string_opp]
    have e₄ : ∑ j ∈ range n, (D.slope lam (pass σ (run σ f j)) - D.slope lam (run σ f j)) =
        ∑ j ∈ range n, D.string (pass σ (run σ f j)) / 2 -
          ∑ j ∈ range n, D.string (run σ f j) / 2 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [hslope _ (h.mem_iff.2 ⟨j, mem_range.1 hj, .inl rfl⟩),
        hslope _ (h.mem_iff.2 ⟨j, mem_range.1 hj, .inr rfl⟩)]
    rw [e₄, ← sum_div, ← sum_div]
    linarith
  rw [part_eq hD.even h (fun g hg ↦ (hS g hg).2) hc, hamp, one_mul, hsum, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem abs_cos_turn {T : ℤ} (hT : T = 4 ∨ T = -4) (x : ℝ) :
    |cos (lam / 4 * T + T / 4 * x)| = |cos (lam + x)| := by
  rcases hT with rfl | rfl
  · congr 2; push_cast; ring
  · rw [← cos_neg]; congr 2; push_cast; ring

/-- **The factor of a small closed strand.** -/
theorem SmallLoop.norm_part {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ}
    (h : D.SmallLoop r σ f A d b n) (hlam : 0 < cos lam) {c : Flag M → Bool}
    (hc : D.Valid σ c) : ‖D.part lam σ c (D.strand σ f)‖ = 2 * cos lam *
      ∏ v with D.Point v, (|cos (lam + D.charge v)| / cos lam) ^
        (if D.Around r (D.strand σ f) v then 1 else 0) := by
  have hT := h.loop.turning_eq
  have hb : turning (fun j ↦ right σ (run σ f j)) n = turning b n :=
    sum_congr rfl fun j _ ↦ by rw [h.lift.right_eq]
  have hstr : ∀ v, (∀ w, wind A d (range n) (corner w) ≠ 0 →
      chargeAt (fun t q ↦ D.string (StatMech.Tiles.lift (f.1, 3) t q)) w ≠ 0 → w = v) →
      ∑ j ∈ range n, D.string (pass σ (run σ f j)) =
        wind A d (range n) (corner v) * D.charge (place (f.1, 3) v) := by
    intro v hv
    rw [← charge_abs, ← h.loop.sum_string (fun t q ↦ ?_) hv]
    · exact sum_congr rfl fun j _ ↦ by rw [h.lift.pass_eq]
    · rw [← opp_lift, h.reg.string_opp]
  rw [norm_part_closed h.reg h.runs h.back h.free hc, hb]
  by_cases hex : ∃ w, wind A d (range n) (corner w) ≠ 0 ∧ D.Point (place (f.1, 3) w)
  · obtain ⟨w, hw, hp⟩ := hex
    rw [hstr w fun w' h₁ h₂ ↦ h.point_unique hw h₁ hp
      (h.point_of_wind hc h₁ (by rwa [charge_abs] at h₂))]
    have h₁ := (h.loop.wind_corner w).resolve_left (by omega)
    have h₂ : (wind A d (range n) (corner w) : ℝ) = turning b n / 4 := by
      rw [← h₁]; push_cast; ring
    rw [h₂, abs_cos_turn hT, prod_eq_single (place (f.1, 3) w)]
    · rw [ite_eq_left (h.around_iff.2 ⟨w, rfl, hw⟩), pow_one]
      field_simp
    · intro v hv hne
      rw [ite_eq_right, pow_zero]
      intro ha
      obtain ⟨w', rfl, hw'⟩ := h.around_iff.1 ha
      exact hne (by rw [h.point_unique hw hw' hp (mem_filter.1 hv).2])
    · exact fun hn ↦ absurd (mem_filter.2 ⟨mem_univ _, hp⟩) hn
  · push Not at hex
    have hz : ∑ j ∈ range n, D.string (pass σ (run σ f j)) = 0 := by
      have hzero : ∀ w, wind A d (range n) (corner w) ≠ 0 → D.charge (place (f.1, 3) w) = 0 :=
        fun w hw ↦ by
          by_contra hq
          exact hex w hw (h.point_of_wind hc hw hq)
      rw [hstr (0, 0) fun w h₁ h₂ ↦ absurd (by rw [charge_abs]; exact hzero w h₁) h₂]
      by_cases hw : wind A d (range n) (corner (0, 0)) = 0
      · rw [hw]; simp
      · rw [hzero _ hw, mul_zero]
    have := abs_cos_turn (lam := lam) hT 0
    rw [mul_zero, add_zero, add_zero] at this
    rw [hz, add_zero, this, abs_of_pos hlam, prod_eq_one, mul_one]
    intro v hv
    rw [ite_eq_right, pow_zero]
    intro ha
    obtain ⟨w, rfl, hw⟩ := h.around_iff.1 ha
    exact hex w hw (mem_filter.1 hv).2

/-- **The factor of a closed strand which meets no string and does not wind around the torus.** -/
theorem norm_part_of_not_winds (hD : D.Regular r) (hlam : 0 < cos lam)
    (hS : ∀ g ∈ D.strand σ f, D.wall g = false ∧ D.source g = none)
    (hstr : ∀ g ∈ D.strand σ f, D.string g = 0) (hW : ¬D.Winds σ (D.strand σ f))
    {c : Flag M → Bool} (hc : D.Valid σ c) :
    ‖D.part lam σ c (D.strand σ f)‖ = 2 * cos lam := by
  obtain ⟨n, hn⟩ := exists_runs hD.wall_opp (.inr fun g hg ↦ (hS g hg).1)
  have hback : run σ f n = f := by
    rcases hn.ends with ⟨h, -⟩ | ⟨-, -, h⟩
    · rw [(hS f mem_strand_self).1] at h; exact absurd h (by simp)
    · exact h
  have h0 : StatMech.Tiles.lift (f.1, 3) (0, 0) f.2 = f := by rw [lift_abs]; simp [move]
  obtain ⟨A, d, b, hl, hA, -⟩ := exists_lifted σ h0
  have hM : 1 < M := by
    have := hD.size
    have := hD.pos
    omega
  have hloop := hl.loop hD.even hn hback (lift_closed hM hD.even hn hback hS hc hW hl)
  have hb : turning (fun j ↦ right σ (run σ f j)) n = turning b n :=
    sum_congr rfl fun j _ ↦ by rw [hl.right_eq]
  have := abs_cos_turn (lam := lam) hloop.turning_eq 0
  rw [mul_zero, add_zero, add_zero] at this
  rw [norm_part_closed hD hn hback hS hc, hb, sum_eq_zero fun j hj ↦
    hstr _ (hn.mem_iff.2 ⟨j, mem_range.1 hj, .inr rfl⟩), add_zero, this, abs_of_pos hlam]

end Diagram
end StatMech.Tiles
