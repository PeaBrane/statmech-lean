module

public import StatMech.FK.Tiles.ArcTurning
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# The strings which a small arc crosses

* `Diagram.Regular.charge_near`: near a wall the strings end at marks only.
* `Diagram.SmallArc.sum_string`: a small arc crosses the strings which leave the marks between its
  ends, and no others.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

/-! ### Corners in the frame of a flag -/

/-- The corner where a side starts, counterclockwise. -/
def begin_ (g : Flag M) : Tile M :=
  ![(g.1.1 + 1, g.1.2), (g.1.1 + 1, g.1.2 + 1), (g.1.1, g.1.2 + 1), g.1] g.2

theorem sideAt_begin (f : Flag M) (A : ℤ × ℤ) (q : Fin 4) :
    Diagram.sideAt (begin_ (lift f (st A q) 3)) (q + (f.2 + 3)) = lift f A (q + 3) := by
  obtain ⟨⟨x, y⟩, c⟩ := f
  fin_cases c <;> fin_cases q <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [Diagram.sideAt, begin_, lift, place, st, move, dir] <;> ring1

theorem charge_begin (D : Diagram M) (f : Flag M) (w : ℤ × ℤ) :
    chargeAt (fun A q ↦ D.string (lift f A q)) w = D.charge (begin_ (lift f w 3)) := by
  have e : ∀ A q, st A q = w → D.string (Diagram.sideAt (begin_ (lift f w 3)) (q + (f.2 + 3))) =
      D.string (lift f A (q + 3)) := fun A q h ↦ by rw [← h, sideAt_begin]
  rw [Diagram.charge, ← Equiv.sum_comp (Equiv.addRight (f.2 + 3))]
  simp only [Equiv.coe_addRight, Fin.sum_univ_four]
  rw [e (w.1 - 1, w.2) 0 (by simp [st]), e (w.1 - 1, w.2 - 1) 1 (by simp [st]),
    e (w.1, w.2 - 1) 2 (by simp [st]), e w 3 (by simp [st]), chargeAt]
  simp only [show (0 : Fin 4) + 3 = 3 by decide, show (1 : Fin 4) + 3 = 0 by decide,
    show (2 : Fin 4) + 3 = 1 by decide, show (3 : Fin 4) + 3 = 2 by decide]
  ring

theorem stem_along (f : Flag M) (x : ℤ) :
    Diagram.stem (along f (x - 1)) = opp (lift f (x - 1, 0) 0) := by
  rw [opp_lift, Diagram.stem, along_add, along_eq_lift]
  refine Prod.ext ?_ ?_
  · exact congrArg (place f) (Prod.ext (by simp [dir]) (by simp [dir]))
  · have : ∀ c : Fin 4, c + 3 = 0 + 2 + c + 1 := by decide
    exact this f.2

theorem colour_along (h : Even M) (f : Flag M) (k : ℤ) :
    colour h (along f k) = colour h f + (k : ZMod 2) := by
  have : ∀ q : Fin 4, ((dir (q + 1)).1 : ZMod 2) + ((dir (q + 1)).2 : ZMod 2) = 1 := by decide
  simp only [colour, along, move, map_add, map_mul, map_intCast, Int.cast_mul]
  linear_combination (k : ZMod 2) * this f.2

namespace Diagram

variable [NeZero M] {lam : ℝ} {r : ℕ} {D : Diagram M} {σ : Tile M → Bool} {f : Flag M}

omit [NeZero M] in
/-- Near a wall the strings end at marks only. -/
theorem Regular.charge_near (hD : D.Regular r) (hf : D.wall f = true) {x y : ℤ} (hx : |x| ≤ r)
    (hy : |y| ≤ r) (hc : chargeAt (fun A q ↦ D.string (lift f A q)) (x, y) ≠ 0) :
    y = 0 ∧ (D.Mark (along f (x - 1)) ∨ D.Mark (opp (along f x))) := by
  have hr := hD.pos
  have hM := hD.size
  rw [abs_le] at hx hy
  rw [charge_begin] at hc
  set v := begin_ (lift f (x, y) 3) with hv
  have hf₀ : place f (0, 0) = f.1 := congrArg Prod.fst (lift_zero f)
  have hside : ∀ a, ∃ t q, st t q = (x, y) ∧ a = q + (f.2 + 3) ∧
      sideAt v a = lift f t (q + 3) := fun a ↦ by
    obtain ⟨t, ht⟩ := exists_st (x, y) (a - (f.2 + 3))
    refine ⟨t, _, ht, (sub_add_cancel a _).symm, ?_⟩
    rw [hv, ← ht, ← sideAt_begin, sub_add_cancel]
  have hnear : ∀ t q, st t q = (x, y) → Near (4 * r) (place f t) f.1 ∧
      Near (4 * r) f.1 (place f t) ∧ |t.1| ≤ r + 1 ∧ |t.2| ≤ r + 1 := fun t q ht ↦ by
    have := st_near t q
    rw [ht] at this
    refine ⟨hf₀ ▸ near_place ?_ ?_, hf₀ ▸ near_place ?_ ?_, ?_, ?_⟩ <;> push_cast <;>
      rw [abs_le] <;> omega
  rcases hD.ends v hc with hp | ⟨m, hm, hs⟩ | ⟨a, ha⟩
  · obtain ⟨t, q, ht, -, e⟩ := hside 1
    have e' : v = place f t := congrArg Prod.fst e
    obtain ⟨-, -, ht₁, ht₂⟩ := hnear t q ht
    rw [abs_le] at ht₁ ht₂
    obtain ⟨a, c, ha, hc, e₁⟩ : Near (r + 1) (place f t) (place f (0, 0)) :=
      near_place (by push_cast; rw [abs_le]; omega) (by push_cast; rw [abs_le]; omega)
    push_cast at ha hc
    rw [abs_le] at ha hc
    have := (hD.point_wall v f hp a c (by omega) (by omega) (by omega) (by omega)
      (by rw [e', ← e₁, hf₀])).1
    rw [hf] at this
    exact absurd this (by simp)
  · obtain ⟨t, q, ht, hq, e⟩ := hside (m.2 + 2)
    have hm₁ : along m 1 = lift f t q := by
      have e₀ := congrArg Prod.fst (hs.trans e)
      refine Prod.ext e₀ ?_
      have : ∀ m q c : Fin 4, m + 2 = q + (c + 3) → m = q + c + 1 := by decide
      exact this _ _ _ hq
    have hm₂ : m = along (lift f t q) (-1) := by rw [← hm₁, along_add]; simp [along_zero]
    obtain ⟨-, hn, ht₁, ht₂⟩ := hnear t q ht
    rw [abs_le] at ht₁ ht₂
    have hw := hm.2.1
    rw [hm₁] at hw
    obtain ⟨i, hi, e'⟩ := hD.straight f _ hf hw hn
    rw [abs_le] at hi
    rcases e' with e' | e'
    · rw [along_eq_lift] at e'
      obtain ⟨rfl, rfl⟩ := lift_inj e' (by simp only; rw [abs_lt]; omega)
        (by simp only; rw [abs_lt]; omega)
      have e₁ := Prod.ext_iff.1 ht
      simp only [st] at e₁
      refine ⟨by simpa using e₁.2.symm, .inl ?_⟩
      have : m = along f (x - 1) := by
        rw [hm₂, ← along_eq_lift, along_add, ← e₁.1]; rfl
      rwa [← this]
    · rw [opp_along_eq_lift] at e'
      obtain ⟨rfl, rfl⟩ := lift_inj e' (by simp only; rw [abs_lt]; omega)
        (by simp only; rw [abs_lt]; omega)
      have e₁ := Prod.ext_iff.1 ht
      simp [st] at e₁
      refine ⟨e₁.2.symm, .inr ?_⟩
      have : m = opp (along f x) := by
        rw [hm₂, along_lift_one, opp_along_eq_lift, ← e₁.1]
        simp
      rwa [← this]
  · obtain ⟨t, q, ht, -, e⟩ := hside a
    have := (hD.source_far _ f ha (by rw [e]; exact (hnear t q ht).1)).1
    rw [hf] at this
    exact absurd this (by simp)

omit [NeZero M] in
/-- The wall has no gap near a mark. -/
theorem Regular.walls_of_mark (hD : D.Regular r) {x : ℤ}
    (h : D.Mark (along f (x - 1)) ∨ D.Mark (opp (along f x))) (hx : |x| ≤ r) {y : ℤ}
    (hy : |y| ≤ r) : D.wall (along f y) = true := by
  have hr := hD.pos
  rw [abs_le] at hx hy
  rcases h with h | h
  · have := hD.mark_tip _ h (y - (x - 1)) (by omega) (by omega)
    rwa [along_add, add_sub_cancel] at this
  · have := hD.mark_tip _ h (x - y) (by omega) (by omega)
    rwa [opp_along_eq_lift, along_lift_one, sub_sub_cancel, ← opp_along_eq_lift,
      hD.wall_opp] at this

/-- **The strings which a small arc crosses** are given by those which leave the wall between its
ends. -/
theorem SmallArc.sum_string {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ} {k : ℤ}
    (h : D.SmallArc r σ f A d b n k) : ∃ G : ℤ → ℝ,
      (∀ x, G x = G (x - 1) + -D.string (stem (along f (x - 1)))) ∧
        ∑ j ∈ range n, D.string (pass σ (run σ f j)) = G k - G 0 := by
  have hD := h.reg
  have hn := h.runs.pos
  have hk := h.abs_lt
  set s : ℤ × ℤ → Fin 4 → ℝ := fun A q ↦ D.string (StatMech.Tiles.lift f A q) with hs
  have hopp : ∀ t q, s (t + dir q) (q + 2) = -s t q := fun t q ↦ by
    simp only [hs]; rw [← opp_lift, hD.string_opp]
  obtain ⟨φ, K, h₀, h₁, h₂⟩ := exists_potential hopp 0
  have hzero : ∀ {x y x' : ℤ}, |x| < r → |y| ≤ r → min x 0 < x' → x' ≤ max x 0 →
      (y = 0 → ∃ z : ℤ, |z| < r ∧ D.wall (along f z) = false) → chargeAt s (x', y) = 0 := by
    intro x y x' hx hy h₃ h₄ hz
    by_contra hc
    rw [_root_.abs_lt] at hx
    have hx' : |x'| ≤ r := abs_le.2 ⟨((le_min hx.1.le (by omega)).trans_lt h₃).le,
      h₄.trans (max_le hx.2.le (by omega))⟩
    obtain ⟨hy₀, hm⟩ := hD.charge_near h.wall hx' hy hc
    obtain ⟨z, hz₁, hz₂⟩ := hz hy₀
    rw [hD.walls_of_mark hm hx' hz₁.le] at hz₂
    exact absurd hz₂ (by simp)
  have key := h.lift.walk.sum_string (n := n - 1) hopp h₀ h₁ h₂ fun j hj x y e x' h₃ h₄ ↦ by
    have hwin := h.window (j := j + 1) (by omega)
    obtain ⟨x₁, e₁, e₂⟩ := mid_even (y := y) (by rw [e])
    rw [e] at e₁
    simp only at e₁
    obtain rfl : x = x₁ := by omega
    have hw : |x| < r ∧ |y| ≤ r := by
      rcases e₂ with ⟨-, e₂⟩ | ⟨-, e₂⟩ <;> rw [e₂] at hwin <;>
        simp only [_root_.abs_lt, abs_le] at hwin ⊢ <;> omega
    refine hzero hw.1 hw.2 h₃ h₄ fun hy ↦ ⟨x, hw.1, ?_⟩
    subst hy
    exact (h.inner (by omega) (by omega) (x := x) (e.trans rfl)).1
  have hlast : D.string (pass σ (run σ f (n - 1))) = 0 :=
    hD.string_wall _ (h.runs.wall_last h.wall)
  refine ⟨fun x ↦ φ (x, 0), fun x ↦ ?_, ?_⟩
  · rw [stem_along, hD.string_opp, neg_neg]
    exact h₁ x 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at key hlast
    rw [sum_range_succ, hlast, add_zero, sum_congr rfl fun j _ ↦ by rw [h.lift.pass_eq], key,
      h.start]
    congr 1
    have hl := h.last
    rw [Nat.add_sub_cancel] at hl
    rcases hl with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
    · rw [e₁]
    · have hd : d (m + 1) = 3 := by rw [(h.lift.walk m).2, e₂]; rfl
      have hz := h.crosses hd
      have e₃ := h₂ k 0
      have e₄ : s (k, 0 - 1) 1 = 0 := by
        simp only [hs]
        rw [zero_sub, ← opp_along_eq_lift, hD.string_opp, hD.string_wall _ h.wall_last, neg_zero]
      have e₅ : K 0 k = K 0 0 := antidiff_const (h₀ 0) fun x h₃ h₄ ↦
        hzero hk (by simp) h₃ h₄ fun _ ↦ hz
      rw [e₄, e₅, sub_self, add_zero, zero_sub] at e₃
      rw [e₁]
      linarith

end Diagram
end StatMech.Tiles
