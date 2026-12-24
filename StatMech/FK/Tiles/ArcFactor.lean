module

public import StatMech.FK.Tiles.ArcStrings
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

/-!
# The factor of a small arc

* `Diagram.SmallArc.norm_part_left`: an arc with both ends on one bank has the factor
  `arcWeight (drop m)` over a mark `m`. Without a mark the factor is `2 cos lam` or `1`.
* `Diagram.SmallArc.norm_part_tip`: an arc around a tip has the factor `cos lam / sin lam`.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {lam : ℝ} {r : ℕ} {D : Diagram M} {σ : Tile M → Bool} {f : Flag M}

/-- The absolute weight of an arc between two walls. -/
theorem prod_amp_arc (hD : D.Regular r) (hlam : 0 < sin lam) {n : ℕ} (h : D.Runs σ f n)
    (hf : D.wall f = true) : ∏ x ∈ D.strand σ f, D.amp lam x = 1 / (2 * sin lam) := by
  have hl := h.wall_last hf
  set g := pass σ (run σ f (n - 1)) with hg
  have hfg : f ≠ g := Runs.run_ne_pass hD.even 0 (n - 1)
  have hiff : ∀ x ∈ D.strand σ f, D.wall x = true ↔ x = f ∨ x = g := fun x hx ↦
    h.wall_iff hD.wall_opp hf hx
  rw [← prod_subset (s₁ := {f, g}) (fun x hx ↦ ?_) fun x hx hx' ↦ ?_, prod_pair hfg]
  · simp only [amp, hf, hl, ite_true]
    rw [← rpow_add (by positivity)]
    norm_num [rpow_neg_one]
  · rcases mem_insert.1 hx with rfl | hx
    · exact mem_strand_self
    · rw [mem_singleton.1 hx]; exact h.last_mem
  · have : D.wall x = false := by
      by_contra hw
      exact hx' (by simpa using (hiff x hx).1 (by simpa using hw))
    simp [amp, this]

/-- The factor of an arc between two walls. -/
theorem norm_part_arc (hD : D.Regular r) (hlam : 0 < sin lam) {n : ℕ} (h : D.Runs σ f n)
    (hf : D.wall f = true) (hS : ∀ g ∈ D.strand σ f, D.source g = none) {c : Flag M → Bool}
    (hc : D.Valid σ c) : ‖D.part lam σ c (D.strand σ f)‖ = |cos (lam / 4 *
      turning (fun j ↦ right σ (run σ f j)) n + ∑ j ∈ range n, D.string (pass σ (run σ f j)) +
        D.phase lam f - D.phase lam (pass σ (run σ f (n - 1))))| / sin lam := by
  have hl := h.wall_last hf
  set g := pass σ (run σ f (n - 1)) with hg
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.pos; omega⟩
  rw [Nat.add_sub_cancel] at hg
  have hamp := prod_amp_arc hD hlam h hf
  have hslope : ∀ x, D.slope lam x = D.string x / 2 - if D.wall x then D.phase lam x else 0 :=
    fun x ↦ by
      cases hw : D.wall x
      · simp [slope, hw]
      · simp [slope, hw, hD.string_wall x hw]
  have hsum : ∑ j ∈ range (m + 1), (D.slope lam (pass σ (run σ f j)) - D.slope lam (run σ f j)) =
      ∑ j ∈ range (m + 1), D.string (pass σ (run σ f j)) + D.phase lam f - D.phase lam g := by
    have e₁ : ∑ j ∈ range (m + 1), D.string (run σ f j) =
        -∑ j ∈ range (m + 1), D.string (pass σ (run σ f j)) := by
      rw [sum_range_succ', sum_range_succ (fun j ↦ D.string (pass σ (run σ f j))), ← hg,
        hD.string_wall g hl, show run σ f 0 = f from rfl, hD.string_wall f hf, add_zero, add_zero,
        ← sum_neg_distrib]
      exact sum_congr rfl fun j _ ↦ by rw [run, hD.string_opp]
    have e₂ : ∑ j ∈ range (m + 1), (if D.wall (pass σ (run σ f j)) then
        D.phase lam (pass σ (run σ f j)) else 0) = D.phase lam g := by
      rw [sum_range_succ, ← hg, ite_eq_left hl, sum_eq_zero fun j hj ↦ ?_, zero_add]
      rw [h.inner j (by have := mem_range.1 hj; omega)]; simp
    have e₃ : ∑ j ∈ range (m + 1), (if D.wall (run σ f j) then D.phase lam (run σ f j) else 0) =
        D.phase lam f := by
      rw [sum_range_succ', show run σ f 0 = f from rfl, ite_eq_left hf, sum_eq_zero fun j hj ↦ ?_,
        zero_add]
      rw [h.wall_run hD.wall_opp (by omega) (by have := mem_range.1 hj; omega)]; simp
    simp only [hslope, sum_sub_distrib]
    rw [← sum_div, ← sum_div, e₁, e₂, e₃]
    ring
  rw [part_eq hD.even h hS hc, hamp, hsum, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (2 * sin lam)), abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← add_sub_assoc, ← add_assoc]
  field_simp

/-! ### Walls without marks -/

omit [NeZero M] in
/-- Along a wall without marks the base is constant, the sides are high and low in turn, and no
string leaves. -/
theorem Regular.flat_run (hD : D.Regular r) {m : ℕ}
    (hw : ∀ i : ℕ, i ≤ m → D.wall (along f i) = true) (hm : ∀ i : ℕ, i < m → ¬D.Mark (along f i)) :
    D.base (along f m) = D.base f ∧ D.high (along f m) = xor (D.high f) m.bodd := by
  induction m with
  | zero => simp [along_zero]
  | succ m ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun i hi ↦ hw i (by omega)) fun i hi ↦ hm i (by omega)
    have e : along (along f m) 1 = along f (m + 1 : ℕ) := by rw [along_add]; push_cast; rfl
    have hw₁ := hw m (by omega)
    have hw₂ := hw (m + 1) le_rfl
    rw [← e] at hw₂
    have h₃ := (hD.flat _ hw₁ hw₂ (hm m (by omega))).1
    have h₄ : D.high (along (along f m) 1) ≠ D.high (along f m) := fun h ↦
      hm m (by omega) ⟨hw₁, hw₂, h⟩
    rw [← e, h₃, h₁]
    refine ⟨rfl, ?_⟩
    rw [h₂] at h₄
    rw [Nat.bodd_succ]
    revert h₄
    cases D.high (along (along f m) 1) <;> cases D.high f <;> cases m.bodd <;> simp

omit [NeZero M] in
theorem Regular.potential_const {G : ℤ → ℝ}
    (hD : D.Regular r) (hG : ∀ x, G x = G (x - 1) + -D.string (stem (along f (x - 1)))) {a c : ℤ}
    (hac : a ≤ c) (hw : ∀ x, a ≤ x → x ≤ c → D.wall (along f x) = true)
    (hm : ∀ x, a ≤ x → x < c → ¬D.Mark (along f x)) : G c = G a := by
  refine (antidiff_const hG fun x h₁ h₂ ↦ ?_).symm
  rw [min_eq_left hac] at h₁
  rw [max_eq_right hac] at h₂
  have hw₁ := hw (x - 1) (by omega) (by omega)
  have hw₂ := hw x (by omega) (by omega)
  rw [(hD.flat _ hw₁ (by rw [along_add, sub_add_cancel]; exact hw₂)
    (hm (x - 1) (by omega) (by omega))).2, neg_zero]

/-! ### Arcs with both ends on one bank -/

namespace SmallArc

variable {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ} {k : ℤ}

theorem turning_eq (h : D.SmallArc r σ f A d b n k) (n : ℕ) :
    StatMech.Tiles.turning (fun j ↦ right σ (run σ f j)) n = StatMech.Tiles.turning b n :=
  sum_congr rfl fun j _ ↦ by rw [h.lift.right_eq]

theorem parity (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) : Odd k := by
  have e := (h.ends.resolve_right fun h' ↦ by rw [hd] at h'; exact absurd h'.2.1 (by decide)).2.2
  have := congrArg (colour h.reg.even) e
  rw [colour_pass, colour_run, colour_along] at this
  have := add_left_cancel this
  rw [← Int.not_even_iff_odd]
  rintro ⟨x, rfl⟩
  rw [← two_mul, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul] at this
  exact absurd this (by decide)

theorem parity_tip (h : D.SmallArc r σ f A d b n k) (hd : d n = 3) : Even k := by
  have e := (h.ends.resolve_left fun h' ↦ by rw [hd] at h'; exact absurd h'.2.1 (by decide)).2.2
  have := congrArg (colour h.reg.even) e
  rw [colour_pass, colour_run, colour_opp, colour_along, add_assoc] at this
  have := add_left_cancel this
  have hz : (k : ZMod 2) = 0 := (left_eq_add.1 (by rw [add_comm]; exact this))
  exact even_iff_two_dvd.2 (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).1 hz)

/-- **The factor of a small arc with both ends on one bank**, from the left end on. -/
theorem norm_part_left (h : D.SmallArc r σ f A d b n k) (h₀ : 0 < lam) (h₁ : lam < π / 2)
    (hd : d n = 1) (hk : 0 < k) {c : Flag M → Bool} (hc : D.Valid σ c) :
    (∃ i : ℕ, i < k ∧ D.Mark (along f i) ∧
      ‖D.part lam σ c (D.strand σ f)‖ = arcWeight lam (D.drop lam (along f i))) ∨
    (∀ i : ℕ, i < k → ¬D.Mark (along f i)) ∧
      ‖D.part lam σ c (D.strand σ f)‖ = if D.high f then 2 * cos lam else 1 := by
  have hsin : 0 < sin lam := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hD := h.reg
  have hkr := h.abs_lt
  rw [_root_.abs_lt] at hkr
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
  have hodd : m.bodd = true := by
    have := h.parity hd
    rw [Int.odd_natCast, Nat.odd_iff, Nat.mod_two_of_bodd] at this
    revert this
    cases m.bodd <;> simp
  have hw : ∀ x : ℤ, 0 ≤ x → x ≤ m → D.wall (along f x) = true := fun x a b ↦
    h.between (.inl ⟨a, b⟩)
  obtain ⟨G, hG, hX⟩ := h.sum_string
  have e := (h.ends.resolve_right fun h' ↦ by rw [hd] at h'; exact absurd h'.2.1 (by decide)).2.2
  have key := norm_part_arc hD hsin h.runs h.wall h.free hc
  rw [h.turning_eq, h.turning.1 hd, ite_eq_left hk, hX, e] at key
  have hmain : ∀ δ : ℝ, δ * lam = G m - G 0 + D.phase lam f - D.phase lam (along f m) →
      ‖D.part lam σ c (D.strand σ f)‖ = arcWeight lam δ := fun δ hδ ↦ by
    rw [key, arcWeight]
    congr 3
    push_cast
    linarith
  by_cases hex : ∃ i : ℕ, i < m ∧ D.Mark (along f i)
  · obtain ⟨i, hi, hm⟩ := hex
    refine .inl ⟨i, by exact_mod_cast hi, hm, hmain _ ?_⟩
    have hno : ∀ x : ℤ, 0 ≤ x → x ≤ m → x ≠ i → ¬D.Mark (along f x) := fun x a b hne ↦ by
      have := hD.mark_mark _ hm (x - i) (by omega) (by rw [abs_le]; omega)
      rwa [along_add, add_sub_cancel] at this
    have e₁ : along (along f i) 1 = along f (i + 1) := along_add _ _ _
    obtain ⟨b₁, c₁⟩ := hD.flat_run (f := f) (m := i) (fun j hj ↦ hw j (by omega) (by omega))
      fun j hj ↦ hno j (by omega) (by omega) (by omega)
    obtain ⟨b₂, c₂⟩ := hD.flat_run (f := along f (i + 1)) (m := m - i - 1)
      (fun j hj ↦ by rw [along_add]; exact hw _ (by omega) (by omega))
      fun j hj ↦ by rw [along_add]; exact hno _ (by omega) (by omega) (by omega)
    rw [along_add, show (i : ℤ) + 1 + (m - i - 1 : ℕ) = m by omega] at b₂ c₂
    have e₂ : D.high (along f m) = D.high f := by
      have h₃ := hm.2.2
      rw [e₁] at h₃
      have h₄ : (m - i - 1).bodd = i.bodd := by
        have : m.bodd = !xor i.bodd (m - i - 1).bodd := by
          rw [← Nat.bodd_add, ← Nat.bodd_succ]; congr 1; omega
        rw [hodd] at this
        revert this
        cases i.bodd <;> cases (m - i - 1).bodd <;> simp
      rw [c₂, h₃, c₁, h₄]
      cases D.high f <;> cases i.bodd <;> rfl
    have g₁ : G i = G 0 := hD.potential_const hG (by omega) (fun x a b ↦ hw x a (by omega))
      fun x a b ↦ hno x a (by omega) (by omega)
    have g₂ : G m = G (i + 1) := hD.potential_const hG (by omega) (fun x a b ↦ hw x (by omega) b)
      fun x a b ↦ hno x (by omega) (by omega) (by omega)
    have g₃ := hG (i + 1)
    rw [add_sub_cancel_right] at g₃
    simp only [phase, drop, e₂, e₁, b₂]
    rw [g₂, g₃, g₁, b₁]
    field_simp
    ring
  · push Not at hex
    refine .inr ⟨fun i hi ↦ hex i (by exact_mod_cast hi), ?_⟩
    obtain ⟨b₁, c₁⟩ := hD.flat_run (f := f) (m := m) (fun j hj ↦ hw j (by omega) (by omega)) hex
    have g₁ : G m = G 0 := hD.potential_const hG (by omega) hw fun x a b hx ↦
      hex x.toNat (by omega) (by rwa [Int.toNat_of_nonneg a])
    rw [hodd, Bool.xor_true] at c₁
    cases hh : D.high f
    · rw [hmain (-(π / (2 * lam) - 3 / 2)) ?_, (arcWeight_plain h₀ h₁).2]
      · simp
      · simp only [phase, b₁, c₁, hh, g₁]
        simp
        ring
    · rw [hmain (π / (2 * lam) - 3 / 2) ?_, (arcWeight_plain h₀ h₁).1]
      · simp
      · simp only [phase, b₁, c₁, hh, g₁]
        simp
        ring

end SmallArc
end Diagram
end StatMech.Tiles
