module

public import StatMech.FK.Tiles.Expansion
public import StatMech.FK.Tiles.Potential
import Mathlib.Tactic.LinearCombination

/-!
# Strands of a regular diagram in the plane

* `Lifted`: the lift of a strand.
* `Lifted.window`: the lift of a small strand stays in a small square.
* `Lifted.loop`: a closed strand which does not wind around the torus is closed in the plane.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

theorem mid_inj {t t' : ℤ × ℤ} {q q' : Fin 4} (h : mid t q = mid t' q') :
    (t' = t ∧ q' = q) ∨ (t' = t + dir q ∧ q' = q + 2) := by
  have h₁ := (Prod.ext_iff.1 h).1
  have h₂ := (Prod.ext_iff.1 h).2
  simp only [mid] at h₁ h₂
  rcases dir_cases q with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
    rcases dir_cases q' with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
    simp only [e, e'] at h₁ h₂ <;>
    first
      | omega
      | (left; exact ⟨Prod.ext (by omega) (by omega), rfl⟩)
      | (right; exact ⟨Prod.ext (by rw [e]; simp only [Prod.fst_add]; omega)
          (by rw [e]; simp only [Prod.snd_add]; omega), rfl⟩)

/-- `A`, `d`, `b` is the lift of the strand from `f`, in the frame of `g`. -/
structure Lifted (σ : Tile M → Bool) (g f : Flag M) (A : ℕ → ℤ × ℤ) (d : ℕ → Fin 4)
    (b : ℕ → Bool) : Prop where
  walk : Walk A d b
  run_eq : ∀ j, lift g (A j) (d j) = run σ f j
  right_eq : ∀ j, b j = right σ (run σ f j)

theorem exists_lifted (σ : Tile M → Bool) {g f : Flag M} {t : ℤ × ℤ} {q : Fin 4}
    (h : lift g t q = f) : ∃ A d b, Lifted σ g f A d b ∧ A 0 = t ∧ d 0 = q :=
  ⟨_, _, _, ⟨h ▸ walk_liftRun σ g t q, fun j ↦ h ▸ lift_liftRun σ g t q j, fun _ ↦ rfl⟩, rfl, rfl⟩

namespace Lifted

variable {σ : Tile M → Bool} {g f : Flag M} {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool}

theorem pass_eq (h : Lifted σ g f A d b) (j : ℕ) :
    pass σ (run σ f j) = lift g (A j) (ex (b j) (d j)) := by
  rw [← h.run_eq, pass_lift, h.run_eq, h.right_eq]

theorem fst_eq (h : Lifted σ g f A d b) (j : ℕ) : (run σ f j).1 = place g (A j) := by
  rw [← h.run_eq]; rfl

/-- Two strands which meet in the plane meet on the torus. -/
theorem meet (h : Lifted σ g f A d b) {j : ℕ} {t : ℤ × ℤ} {q : Fin 4}
    (e : mid (A j) (d j) = mid t q) :
    lift g t q = run σ f j ∨ lift g t q = opp (run σ f j) := by
  rcases mid_inj e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl (h.run_eq j)
  · exact .inr (by rw [← h.run_eq, opp_lift])

theorem abs_step (h : Lifted σ g f A d b) (j : ℕ) :
    |(A (j + 1)).1 - (A j).1| ≤ 1 ∧ |(A (j + 1)).2 - (A j).2| ≤ 1 := by
  rw [(h.walk j).1]
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  have : ∀ q : Fin 4, |(dir q).1| ≤ 1 ∧ |(dir q).2| ≤ 1 := by decide
  exact this _

/-- **The lift of a small strand stays in a small square.** -/
theorem window [NeZero M] (h : Lifted σ g f A d b) {r : ℕ} (hr : 16 * r ≤ M)
    {S : Finset (Flag M)} (hS : Diagram.Small r S) {n : ℕ} (hn : ∀ j < n, run σ f j ∈ S)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    |(A j).1 - (A i).1| < r ∧ |(A j).2 - (A i).2| < r := by
  have hr₀ : 0 < r := by
    obtain ⟨a, _, ha, -⟩ := hS _ (hn i hi) _ (hn i hi)
    have := abs_nonneg a
    omega
  have near : ∀ i j, i < n → j < n → |(A j).1 - (A i).1| ≤ 2 * r →
      |(A j).2 - (A i).2| ≤ 2 * r → |(A j).1 - (A i).1| < r ∧ |(A j).2 - (A i).2| < r := by
    intro i j hi hj h₁ h₂
    obtain ⟨a, c, ha, hc, e⟩ := hS _ (hn i hi) _ (hn j hj)
    rw [h.fst_eq, h.fst_eq] at e
    exact place_near e ha hc (by omega) (by omega)
  have key : ∀ j < n, |(A j).1 - (A 0).1| < r ∧ |(A j).2 - (A 0).2| < r := by
    intro j hj
    induction j with
    | zero => simpa using hr₀
    | succ j ih =>
      have ih := ih (by omega)
      have hs := h.abs_step j
      refine near 0 (j + 1) (by omega) hj ?_ ?_
      · have := abs_sub_le (A (j + 1)).1 (A j).1 (A 0).1
        omega
      · have := abs_sub_le (A (j + 1)).2 (A j).2 (A 0).2
        omega
  have k₁ := key i hi
  have k₂ := key j hj
  simp only [abs_lt] at k₁ k₂
  exact near i j hi hj (by rw [abs_le]; omega) (by rw [abs_le]; omega)

theorem inj (h : Lifted σ g f A d b) (he : Even M) {i j : ℕ}
    (e : mid (A i) (d i) = mid (A j) (d j)) : run σ f i = run σ f j := by
  rcases h.meet e with e | e
  · rw [← e, h.run_eq]
  · rw [h.run_eq] at e
    have := congrArg (colour he) e
    rw [colour_opp, colour_run, colour_run] at this
    exact absurd this.symm (colour_ne he f)

theorem loop [NeZero M] {D : Diagram M} (h : Lifted σ g f A d b) (he : Even M) {n : ℕ}
    (hr : D.Runs σ f n) (hn : run σ f n = f) (hA : A n = A 0) : Loop A d b n := by
  have hd : d n = d 0 := by
    have := (h.run_eq n).trans (hn.trans (h.run_eq 0).symm)
    have := (Prod.ext_iff.1 this).2
    simpa [lift] using this
  have hrun : ∀ j, run σ f (j + n) = run σ f j := fun j ↦ by
    induction j with
    | zero => rw [zero_add, hn, run]
    | succ j ih => rw [show j + 1 + n = j + n + 1 by ring, run, ih, run]
  have hb : ∀ j, b (j + n) = b j := fun j ↦ by rw [h.right_eq, h.right_eq, hrun]
  refine ⟨h.walk, fun j ↦ ?_, hr.pos, fun i j hi hj e ↦ hr.inj i j hi hj (h.inj he e)⟩
  induction j with
  | zero => exact ⟨by rw [zero_add, hA], by rw [zero_add, hd], hb 0⟩
  | succ j ih =>
    rw [show j + 1 + n = j + n + 1 by ring, (h.walk _).1, (h.walk _).2, ih.1, ih.2.1, hb,
      (h.walk j).1, (h.walk j).2, show j + n + 1 = j + 1 + n by ring]
    exact ⟨rfl, rfl, hb _⟩

end Lifted

/-! ### Closed strands which do not wind -/

private theorem val_add_one [NeZero M] (hM : 1 < M) (a : ZMod M) :
    ((a + 1).val : ℤ) = a.val + 1 - M * if a + 1 = 0 then 1 else 0 := by
  have : Fact (1 < M) := ⟨hM⟩
  have ha := ZMod.val_lt a
  have h₁ : (a + 1).val = (a.val + 1) % M := by rw [ZMod.val_add, ZMod.val_one]
  have h₂ : a + 1 = 0 ↔ (a + 1).val = 0 := (ZMod.val_eq_zero _).symm
  rcases Nat.lt_or_ge (a.val + 1) M with h | h
  · rw [Nat.mod_eq_of_lt h] at h₁
    rw [ite_eq_right (by rw [h₂]; omega), h₁]; push_cast; ring
  · have h' : a.val + 1 = M := by omega
    rw [h', Nat.mod_self] at h₁
    rw [ite_eq_left (h₂.2 h₁), h₁]; push_cast; omega

/-- A closed sequence of steps on a circle: its displacement in the line is given by the crossings
of one point. -/
theorem sum_steps [NeZero M] (hM : 1 < M) {x : ℕ → ZMod M} {δ : ℕ → ℤ}
    (hx : ∀ j, x (j + 1) = x j + δ j) (hδ : ∀ j, δ j = 0 ∨ δ j = 1 ∨ δ j = -1) (n : ℕ) :
    ∑ j ∈ range n, δ j = (x n).val - (x 0).val + M * ∑ j ∈ range n,
      ((if δ j = 1 ∧ x (j + 1) = 0 then 1 else 0) - if δ j = -1 ∧ x j = 0 then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    have hx' := hx n
    rcases hδ n with e | e | e <;> rw [e] at hx' ⊢
    · rw [hx']; simp
    · push_cast at hx'
      have := val_add_one hM (x n)
      rw [← hx'] at this
      simp only [true_and, show ¬((1 : ℤ) = -1) by decide, false_and, ite_false, sub_zero]
      rw [this]; ring
    · push_cast at hx'
      have := val_add_one hM (x (n + 1))
      have e' : x (n + 1) + 1 = x n := by rw [hx']; ring
      rw [e'] at this
      simp only [true_and, show ¬((-1 : ℤ) = 1) by decide, false_and, ite_false, zero_sub]
      rw [this]; ring

namespace Diagram

variable [NeZero M] {D : Diagram M} {σ : Tile M → Bool} {f : Flag M}

/-- The arrows are constant along a closed strand without marked steps. -/
theorem Valid.run_eq {c : Flag M → Bool} (hc : D.Valid σ c) {n : ℕ} (h : D.Runs σ f n)
    (hS : ∀ g ∈ D.strand σ f, D.source g = none) {j : ℕ} (hj : j < n) : c (run σ f j) = c f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have := hc.1 _ (h.inner j hj)
    rw [hS _ (h.mem_iff.2 ⟨j, by omega, .inr rfl⟩)] at this
    simp only at this
    rw [run, this, hc.2, ih (by omega), Bool.not_not]

private theorem no_winding (hM : 1 < M) (he : Even M) {n : ℕ} (h : D.Runs σ f n)
    (hn : run σ f n = f) (hS : ∀ g ∈ D.strand σ f, D.source g = none) {c : Flag M → Bool}
    (hc : D.Valid σ c) {x : Tile M → ZMod M} {s : Fin 4} {δ : Fin 4 → ℤ}
    (hδ : ∀ q, δ q = 0 ∨ δ q = 1 ∨ δ q = -1) (h₁ : ∀ q, δ q = 1 ↔ q + 2 = s)
    (h₂ : ∀ q, δ q = -1 ↔ q = s) (hx : ∀ g : Flag M, x (opp g).1 = x g.1 + δ g.2)
    (hsum : ∑ g ∈ D.strand σ f with x g.1 = 0 ∧ g.2 = s, sign (c g) = 0) :
    ∑ j ∈ range n, δ (pass σ (run σ f j)).2 = 0 := by
  have key := sum_steps hM (x := fun j ↦ x (run σ f j).1)
    (δ := fun j ↦ δ (pass σ (run σ f j)).2) (fun j ↦ hx _) (fun j ↦ hδ _) n
  rw [hn, run, sub_self, zero_add] at key
  rw [key]
  have hz : (sign (c f) : ℝ) * ((∑ j ∈ range n, ((if δ (pass σ (run σ f j)).2 = 1 ∧
      x (run σ f (j + 1)).1 = 0 then 1 else 0) - if δ (pass σ (run σ f j)).2 = -1 ∧
        x (run σ f j).1 = 0 then 1 else 0) : ℤ) : ℝ) = 0 := by
    rw [← hsum, sum_filter, h.sum_strand he, sum_add_distrib]
    have hcyc : ∀ F : Flag M → ℝ, ∑ j ∈ range n, F (run σ f j) =
        ∑ j ∈ range n, F (run σ f (j + 1)) := fun F ↦ by
      have e₁ := sum_range_succ (fun j ↦ F (run σ f j)) n
      have e₂ := sum_range_succ' (fun j ↦ F (run σ f j)) n
      rw [hn] at e₁
      rw [show run σ f 0 = f from rfl] at e₂
      linarith
    rw [hcyc fun g ↦ if x g.1 = 0 ∧ g.2 = s then sign (c g) else 0, ← sum_add_distrib,
      Int.cast_sum, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj := mem_range.1 hj
    have hc₁ : c (run σ f (j + 1)) = c f := by
      by_cases hj' : j + 1 < n
      · exact hc.run_eq h hS hj'
      · rw [show j + 1 = n by omega, hn]
    have hc₂ : c (pass σ (run σ f j)) = !c f := by rw [hc.2, hc.run_eq h hS hj]
    have e₁ : (run σ f (j + 1)).2 = (pass σ (run σ f j)).2 + 2 := rfl
    have e₂ : (pass σ (run σ f j)).1 = (run σ f j).1 := rfl
    rw [hc₁, hc₂, e₁, e₂]
    simp only [h₁, h₂, and_comm (a := x _ = 0)]
    push_cast
    split_ifs <;> cases c f <;> simp [sign]
  have : sign (c f) ≠ 0 := by cases c f <;> simp [sign]
  have := (mul_eq_zero.1 hz).resolve_left this
  rw [Int.cast_eq_zero.1 this, mul_zero]

/-- **A closed strand which does not wind around the torus is closed in the plane.** -/
theorem lift_closed (hM : 1 < M) (he : Even M) {n : ℕ} (h : D.Runs σ f n) (hn : run σ f n = f)
    (hS : ∀ g ∈ D.strand σ f, D.wall g = false ∧ D.source g = none) {c : Flag M → Bool}
    (hc : D.Valid σ c) (hW : ¬D.Winds σ (D.strand σ f)) {t : Tile M} {A : ℕ → ℤ × ℤ}
    {d : ℕ → Fin 4} {b : ℕ → Bool} (hl : Lifted σ (t, 3) f A d b) : A n = A 0 := by
  have hc' : ∀ g ∈ D.strand σ f, c (opp g) = !c g ∧ c (g.1, partner (σ g.1) g.2) = !c g :=
    fun g hg ↦ by
      have := hc.1 g (hS g hg).1
      rw [(hS g hg).2] at this
      exact ⟨this, hc.2 g⟩
  have hW' : ∑ g ∈ D.strand σ f with g.1.1 = 0 ∧ g.2 = 2, sign (c g) = 0 ∧
      ∑ g ∈ D.strand σ f with g.1.2 = 0 ∧ g.2 = 3, sign (c g) = 0 := by
    by_contra hne
    rw [not_and_or] at hne
    exact hW ⟨hS, c, hc', hne⟩
  have hp : ∀ j, (pass σ (run σ f j)).2 = ex (b j) (d j) := fun j ↦ by
    rw [hl.pass_eq, lift]
    simp only [add_assoc]
    exact add_zero _
  have hA : ∀ j, (A (j + 1)).1 - (A j).1 = (dir (pass σ (run σ f j)).2).1 ∧
      (A (j + 1)).2 - (A j).2 = (dir (pass σ (run σ f j)).2).2 := fun j ↦ by
    rw [hp, (hl.walk j).1]; simp
  have e₁ := no_winding hM he h hn (fun g hg ↦ (hS g hg).2) hc (x := fun t ↦ t.1) (s := 2)
    (δ := fun q ↦ (dir q).1) (by decide) (by decide) (by decide) (fun g ↦ rfl) hW'.1
  have e₂ := no_winding hM he h hn (fun g hg ↦ (hS g hg).2) hc (x := fun t ↦ t.2) (s := 3)
    (δ := fun q ↦ (dir q).2) (by decide) (by decide) (by decide) (fun g ↦ rfl) hW'.2
  rw [← sum_congr rfl fun j _ ↦ (hA j).1, sum_range_sub (fun j ↦ (A j).1)] at e₁
  rw [← sum_congr rfl fun j _ ↦ (hA j).2, sum_range_sub (fun j ↦ (A j).2)] at e₂
  exact Prod.ext (by omega) (by omega)

end Diagram
end StatMech.Tiles
