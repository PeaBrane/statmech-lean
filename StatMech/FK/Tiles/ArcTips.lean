module

public import StatMech.FK.Tiles.ArcFactor
import Mathlib.Tactic.LinearCombination

/-!
# Small arcs around tips

* `Diagram.SmallArc.norm_part_tip`: an arc around a tip has the factor `cos lam / sin lam`.
* `Diagram.SmallArc.exists_left`: an arc with both ends on one bank has a left end.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

theorem along_inj {f : Flag M} {x y : ℤ} (h : along f x = along f y) (hxy : |y - x| < M) :
    x = y := by
  rw [along_eq_lift, along_eq_lift] at h
  exact congrArg Prod.fst (lift_inj h hxy (by simpa using (abs_nonneg _).trans_lt hxy)).1

theorem along_opp_along (f : Flag M) (x y : ℤ) :
    along (opp (along f x)) y = opp (along f (x - y)) := by
  rw [opp_along_eq_lift, along_lift_one, opp_along_eq_lift]

namespace Diagram

variable {lam : ℝ} {r : ℕ} {D : Diagram M} {f : Flag M}

/-- The two banks have the same base, and both are high or both are low. -/
def SameBanks (D : Diagram M) (f : Flag M) : Prop :=
  D.base (opp f) = D.base f ∧ D.high (opp f) = D.high f

private theorem Regular.sameBanks_step (hD : D.Regular r) (hw : D.wall f = true)
    (hw' : D.wall (along f 1) = true) (hm : ¬D.Mark f) (hm' : ¬D.Mark (opp (along f 1))) :
    D.SameBanks (along f 1) ↔ D.SameBanks f := by
  have e : along (opp (along f 1)) 1 = opp f := by rw [along_opp_along, sub_self, along_zero]
  have w₁ : D.wall (opp (along f 1)) = true := by rw [hD.wall_opp, hw']
  have w₂ : D.wall (along (opp (along f 1)) 1) = true := by rw [e, hD.wall_opp, hw]
  have h₁ := (hD.flat f hw hw' hm).1
  have h₂ := (hD.flat _ w₁ w₂ hm').1
  have h₃ : D.high (along f 1) ≠ D.high f := fun h ↦ hm ⟨hw, hw', h⟩
  have h₄ : D.high (along (opp (along f 1)) 1) ≠ D.high (opp (along f 1)) :=
    fun h ↦ hm' ⟨w₁, w₂, h⟩
  rw [e] at h₂ h₄
  unfold SameBanks
  rw [h₁, h₂]
  refine and_congr_right fun _ ↦ ?_
  revert h₃ h₄
  cases D.high (along f 1) <;> cases D.high f <;> cases D.high (opp f) <;>
    cases D.high (opp (along f 1)) <;> simp

/-- Near a tip, both banks agree on the whole wall up to the next mark. -/
theorem Regular.sameBanks (hD : D.Regular r)
    (hm : ∀ x : ℤ, |x| < r → ¬D.Mark (along f x) ∧ ¬D.Mark (opp (along f x))) {z : ℤ}
    (hz : |z| < r) (hw : D.wall (along f z) = false) {i : ℤ} (hi : |i| < r)
    (h : D.wall (along f i) = true) : D.SameBanks (along f i) := by
  rw [abs_lt] at hz hi
  obtain ⟨l, hl⟩ : ∃ l, (i - z).natAbs = l := ⟨_, rfl⟩
  induction l generalizing i with
  | zero =>
    obtain rfl : i = z := by omega
    rw [hw] at h; exact absurd h (by simp)
  | succ l ih =>
    rcases lt_or_ge i z with hiz | hiz
    · have e : along (along f i) 1 = along f (i + 1) := along_add _ _ _
      cases hw' : D.wall (along f (i + 1))
      · exact hD.tip _ h (.inl (by rw [e, hw']))
      · have := ih (i := i + 1) (by omega) hw' (by omega)
        rw [← e] at this
        exact (hD.sameBanks_step h (by rw [e, hw']) (hm i (by rw [abs_lt]; omega)).1
          (by rw [e]; exact (hm (i + 1) (by rw [abs_lt]; omega)).2)).1 this
    · have e : along (along f (i - 1)) 1 = along f i := by rw [along_add, sub_add_cancel]
      cases hw' : D.wall (along f (i - 1))
      · exact hD.tip _ h (.inr (by rw [along_add]; exact hw'))
      · have := ih (i := i - 1) (by omega) hw' (by omega)
        rw [← e]
        exact (hD.sameBanks_step hw' (by rw [e, h]) (hm (i - 1) (by rw [abs_lt]; omega)).1
          (by rw [e]; exact (hm i (by rw [abs_lt]; omega)).2)).2 this

variable [NeZero M] {σ : Tile M → Bool}

namespace SmallArc

variable {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ} {k : ℤ}

/-- There is no mark near an arc around a tip. -/
theorem no_mark (h : D.SmallArc r σ f A d b n k) (hd : d n = 3) (x : ℤ) (hx : |x| < r) :
    ¬D.Mark (along f x) ∧ ¬D.Mark (opp (along f x)) := by
  obtain ⟨z, hz, hw⟩ := h.crosses hd
  have hx' := hx
  rw [_root_.abs_lt] at hx
  constructor <;> intro hm
  · rw [h.reg.walls_of_mark (x := x + 1) (.inl (by rwa [add_sub_cancel_right]))
      (by rw [abs_le]; omega) hz.le] at hw
    exact absurd hw (by simp)
  · rw [h.reg.walls_of_mark (.inr hm) hx'.le hz.le] at hw
    exact absurd hw (by simp)

/-- **The factor of an arc around a tip.** -/
theorem norm_part_tip (h : D.SmallArc r σ f A d b n k) (h₀ : 0 < lam) (h₁ : lam < π / 2)
    (hd : d n = 3) {c : Flag M → Bool} (hc : D.Valid σ c) :
    ‖D.part lam σ c (D.strand σ f)‖ = cos lam / sin lam := by
  have hsin : 0 < sin lam := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₁⟩
  have hD := h.reg
  have hkr := h.abs_lt
  have hm := h.no_mark hd
  obtain ⟨z, hz, hw⟩ := h.crosses hd
  have hag := hD.sameBanks hm hz hw hkr h.wall_last
  have heven := h.parity_tip hd
  rw [_root_.abs_lt] at hkr
  obtain ⟨G, hG, hX⟩ := h.sum_string
  have e := (h.ends.resolve_left fun h' ↦ by rw [hd] at h'; exact absurd h'.2.1 (by decide)).2.2
  have hbodd : ∀ m : ℕ, Even (m : ℤ) → m.bodd = false := fun m hm ↦ by
    rw [Int.even_natCast, Nat.even_iff, Nat.mod_two_of_bodd] at hm
    revert hm
    cases m.bodd <;> simp
  have key : G k = G 0 ∧ D.base (along f k) = D.base f ∧ D.high (along f k) = D.high f := by
    rcases le_total 0 k with hk | hk
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
      obtain ⟨b₁, c₁⟩ := hD.flat_run (f := f) (m := m)
        (fun j hj ↦ h.between (.inl ⟨by omega, by omega⟩))
        fun j hj ↦ (hm j (by rw [_root_.abs_lt]; omega)).1
      rw [hbodd m heven, Bool.xor_false] at c₁
      exact ⟨hD.potential_const hG hk (fun x a b ↦ h.between (.inl ⟨a, b⟩))
        fun x a b ↦ (hm x (by rw [_root_.abs_lt]; omega)).1, b₁, c₁⟩
    · obtain ⟨m, hm'⟩ : ∃ m : ℕ, -k = m := ⟨(-k).toNat, by omega⟩
      obtain ⟨b₁, c₁⟩ := hD.flat_run (f := along f k) (m := m)
        (fun j hj ↦ by rw [along_add]; exact h.between (.inr ⟨by omega, by omega⟩))
        fun j hj ↦ by rw [along_add]; exact (hm _ (by rw [_root_.abs_lt]; omega)).1
      rw [along_add, ← hm', add_neg_cancel, along_zero] at b₁ c₁
      rw [hbodd m (by rw [← hm']; exact heven.neg), Bool.xor_false] at c₁
      exact ⟨(hD.potential_const hG hk (fun x a b ↦ h.between (.inr ⟨a, b⟩))
        fun x a b ↦ (hm x (by rw [_root_.abs_lt]; omega)).1).symm, b₁.symm, c₁.symm⟩
  rw [norm_part_arc hD hsin h.runs h.wall h.free hc, h.turning_eq, hX, e, key.1, sub_self, add_zero]
  have : D.phase lam (opp (along f k)) = D.phase lam f := by
    simp only [phase, hag.1, hag.2, key.2.1, key.2.2]
  rw [this, add_sub_cancel_right]
  congr 1
  rcases h.turning.2 hd with t | t <;> rw [t]
  · rw [show lam / 4 * ((4 : ℤ) : ℝ) = lam by push_cast; ring, abs_of_pos hcos]
  · rw [show lam / 4 * ((-4 : ℤ) : ℝ) = -lam by push_cast; ring, cos_neg, abs_of_pos hcos]

/-- An arc with both ends on one bank has a left end. -/
theorem exists_left (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) :
    ∃ f' A' d' b' n' k', D.strand σ f' = D.strand σ f ∧ D.SmallArc r σ f' A' d' b' n' k' ∧
      d' n' = 1 ∧ 0 < k' := by
  rcases lt_or_gt_of_ne (h.ne_zero hd) with hk | hk
  swap
  · exact ⟨f, A, d, b, n, k, rfl, h, hd, hk⟩
  have hD := h.reg
  have hr := hD.pos
  have hM := hD.size
  have e := (h.ends.resolve_right fun h' ↦ by rw [hd] at h'; exact absurd h'.2.1 (by decide)).2.2
  have hmem := h.runs.last_mem
  have hS := strand_eq hD.wall_opp hmem
  have hne : f ≠ pass σ (run σ f (n - 1)) := Runs.run_ne_pass hD.even 0 _
  rw [e] at hmem hS hne
  obtain ⟨A', d', b', n', k', h'⟩ := exists_smallArc (σ := σ) hD h.wall_last
    (by rw [hS]; exact h.free) (by rw [hS]; exact h.small)
  have hf := ((h'.runs.wall_iff hD.wall_opp h.wall_last (g := f)
    (by rw [hS]; exact mem_strand_self)).1 h.wall).resolve_left hne
  have hk₁ := h.abs_lt
  have hk₂ := h'.abs_lt
  rw [_root_.abs_lt] at hk₁ hk₂
  rcases h'.ends with ⟨-, e₁, e₂⟩ | ⟨-, -, e₂⟩
  · refine ⟨_, A', d', b', n', k', hS, h', e₁, ?_⟩
    rw [e₂, along_add] at hf
    have := along_inj ((along_zero f).trans hf) (by rw [_root_.abs_lt]; omega)
    omega
  · rw [e₂] at hf
    have : ∀ q : Fin 4, q ≠ q + 2 := by decide
    exact absurd (congrArg Prod.snd hf) (this f.2)

end SmallArc
end Diagram
end StatMech.Tiles
