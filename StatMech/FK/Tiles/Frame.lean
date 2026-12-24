module

public import StatMech.FK.Tiles.Winding
public import StatMech.FK.Tiles.Regular
public import StatMech.FK.Tiles.Weights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The plane over a torus

* `lift f A q`: the side `q` of the tile `A` of the plane, in the frame where the flag `f` is the
  lower side of the tile `(0, 0)`.
* `run`: a strand on the torus, as a sequence of flags, and `Run.walk`: its lift to the plane.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tiles

variable {M : ℕ}

/-- The tile `A` in the frame of `f`. -/
def place (f : Flag M) (A : ℤ × ℤ) : Tile M :=
  move f.1 (A.1 * (dir (f.2 + 1)).1 + A.2 * (dir (f.2 + 2)).1)
    (A.1 * (dir (f.2 + 1)).2 + A.2 * (dir (f.2 + 2)).2)

def lift (f : Flag M) (A : ℤ × ℤ) (q : Fin 4) : Flag M := (place f A, q + f.2 + 1)

private theorem frame_facts : ∀ c q : Fin 4, 3 + c + 1 = c ∧ q + 2 + c + 1 = q + c + 1 + 2 ∧
    dir (q + c + 1) = ((dir q).1 * (dir (c + 1)).1 + (dir q).2 * (dir (c + 2)).1,
      (dir q).1 * (dir (c + 1)).2 + (dir q).2 * (dir (c + 2)).2) ∧
    dir (1 + c + 1 + 1) = -dir (c + 1) ∧
    ((dir (c + 1)).1 * (dir (c + 1)).1 + (dir (c + 1)).2 * (dir (c + 1)).2 = 1 ∧
      (dir (c + 2)).1 * (dir (c + 2)).1 + (dir (c + 2)).2 * (dir (c + 2)).2 = 1 ∧
      (dir (c + 1)).1 * (dir (c + 2)).1 + (dir (c + 1)).2 * (dir (c + 2)).2 = 0) ∧
    (dir (c + 1) = (1, 0) ∧ dir (c + 2) = (0, 1) ∨ dir (c + 1) = (0, 1) ∧ dir (c + 2) = (-1, 0) ∨
      dir (c + 1) = (-1, 0) ∧ dir (c + 2) = (0, -1) ∨
        dir (c + 1) = (0, -1) ∧ dir (c + 2) = (1, 0)) := by
  decide

theorem lift_zero (f : Flag M) : lift f (0, 0) 3 = f := by
  refine Prod.ext (Prod.ext ?_ ?_) (frame_facts f.2 0).1 <;> simp [lift, place, move]

theorem opp_lift (f : Flag M) (A : ℤ × ℤ) (q : Fin 4) :
    opp (lift f A q) = lift f (A + dir q) (q + 2) := by
  obtain ⟨-, e₁, e₂, -⟩ := frame_facts f.2 q
  refine Prod.ext (Prod.ext ?_ ?_) e₁.symm <;>
    simp only [opp, lift, place, move, e₂, Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

theorem along_lift (f : Flag M) (A : ℤ × ℤ) (k : ℤ) :
    along (lift f A 3) k = lift f (A.1 + k, A.2) 3 := by
  obtain ⟨e₁, -⟩ := frame_facts f.2 0
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    simp only [along, lift, place, move, e₁] <;> push_cast <;> ring

theorem along_lift_one (f : Flag M) (A : ℤ × ℤ) (k : ℤ) :
    along (lift f A 1) k = lift f (A.1 - k, A.2) 1 := by
  obtain ⟨-, -, -, e₁, -⟩ := frame_facts f.2 0
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    simp only [along, lift, place, move, e₁, Prod.fst_neg, Prod.snd_neg] <;> push_cast <;> ring

theorem along_eq_lift (f : Flag M) (k : ℤ) : along f k = lift f (k, 0) 3 := by
  conv_lhs => rw [← lift_zero f]
  rw [along_lift, zero_add]

theorem opp_along_eq_lift (f : Flag M) (k : ℤ) : opp (along f k) = lift f (k, -1) 1 := by
  rw [along_eq_lift, opp_lift]
  exact congrArg₂ (lift f) (Prod.ext (by simp [dir]) (by simp [dir])) rfl

private theorem eq_of_cast {a b : ℤ} (h : (a : ZMod M) = b) (h' : |a - b| < M) : a = b := by
  have : (M : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [h, sub_self]
  have := Int.eq_zero_of_abs_lt_dvd this h'
  omega

theorem place_move (f : Flag M) (A A' : ℤ × ℤ) : ∃ a c : ℤ,
    place f A' = move (place f A) a c ∧
      ((a = A'.1 - A.1 ∧ c = A'.2 - A.2) ∨ (a = -(A'.2 - A.2) ∧ c = A'.1 - A.1) ∨
        (a = -(A'.1 - A.1) ∧ c = -(A'.2 - A.2)) ∨ (a = A'.2 - A.2 ∧ c = -(A'.1 - A.1))) := by
  obtain ⟨-, -, -, -, -, h⟩ := frame_facts f.2 0
  refine ⟨(A'.1 - A.1) * (dir (f.2 + 1)).1 + (A'.2 - A.2) * (dir (f.2 + 2)).1,
    (A'.1 - A.1) * (dir (f.2 + 1)).2 + (A'.2 - A.2) * (dir (f.2 + 2)).2, ?_, ?_⟩
  · refine Prod.ext ?_ ?_ <;> simp only [place, move] <;> push_cast <;> ring
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> simp only <;> omega

private theorem move_inj {t : Tile M} {a c a' c' : ℤ} (h : move t a c = move t a' c')
    (h₁ : |a - a'| < M) (h₂ : |c - c'| < M) : a = a' ∧ c = c' :=
  ⟨eq_of_cast (add_left_cancel (Prod.ext_iff.1 h).1) h₁,
    eq_of_cast (add_left_cancel (Prod.ext_iff.1 h).2) h₂⟩

/-- The projection of the plane to the torus is injective on small squares. -/
theorem place_inj {f : Flag M} {A A' : ℤ × ℤ} (h : place f A = place f A')
    (h₁ : |A'.1 - A.1| < M) (h₂ : |A'.2 - A.2| < M) : A = A' := by
  obtain ⟨a, c, e, hac⟩ := place_move f A A'
  rw [← h] at e
  have e' : move (place f A) 0 0 = move (place f A) a c := by
    rw [← e]; simp [move]
  rw [abs_lt] at h₁ h₂
  have := move_inj e' (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
  exact Prod.ext (by omega) (by omega)

theorem lift_inj {f : Flag M} {A A' : ℤ × ℤ} {q q' : Fin 4} (h : lift f A q = lift f A' q')
    (h₁ : |A'.1 - A.1| < M) (h₂ : |A'.2 - A.2| < M) : A = A' ∧ q = q' :=
  ⟨place_inj (Prod.ext_iff.1 h).1 h₁ h₂, by
    have := (Prod.ext_iff.1 h).2
    simpa [lift] using this⟩

theorem near_place {f : Flag M} {A A' : ℤ × ℤ} {R : ℕ} (h₁ : |A'.1 - A.1| ≤ R)
    (h₂ : |A'.2 - A.2| ≤ R) : Diagram.Near R (place f A) (place f A') := by
  obtain ⟨a, c, e, hac⟩ := place_move f A A'
  rw [abs_le] at h₁ h₂
  exact ⟨a, c, by rw [abs_le]; omega, by rw [abs_le]; omega, e⟩

/-- Two tiles which are close on the torus are close in the plane, if they are not far apart. -/
theorem place_near {f : Flag M} {A A' : ℤ × ℤ} {a c R : ℤ} (h : place f A' = move (place f A) a c)
    (ha : |a| < R) (hc : |c| < R) (h₁ : |A'.1 - A.1| + R ≤ M) (h₂ : |A'.2 - A.2| + R ≤ M) :
    |A'.1 - A.1| < R ∧ |A'.2 - A.2| < R := by
  obtain ⟨a', c', e, hac⟩ := place_move f A A'
  have g₁ := abs_nonneg (A'.1 - A.1)
  have g₂ := abs_nonneg (A'.2 - A.2)
  have g₃ := le_abs_self (A'.1 - A.1)
  have g₄ := neg_abs_le (A'.1 - A.1)
  have g₅ := le_abs_self (A'.2 - A.2)
  have g₆ := neg_abs_le (A'.2 - A.2)
  rw [abs_lt] at ha hc
  have := move_inj (e.symm.trans h) (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
  rw [abs_lt, abs_lt]
  omega

/-! ### Strands on the torus -/

/-- The other end of the strand in a tile. -/
def pass (σ : Tile M → Bool) (f : Flag M) : Flag M := (f.1, partner (σ f.1) f.2)

/-- The strand which enters by `f` turns to the right. -/
def right (σ : Tile M → Bool) (f : Flag M) : Bool := decide (partner (σ f.1) f.2 = f.2 + 1)

theorem pass_eq (σ : Tile M → Bool) (f : Flag M) : pass σ f = (f.1, ex (right σ f) f.2) := by
  refine Prod.ext rfl ?_
  simp only [pass, right, ex, decide_eq_true_eq]
  split_ifs with h
  · exact h
  · unfold partner at h ⊢
    split_ifs at h ⊢ with h'
    · exact absurd rfl h
    · rfl

theorem turn_eq (σ : Tile M → Bool) (f : Flag M) : turn (σ f.1) f.2 = quarter (right σ f) := by
  simp only [turn, right, quarter, decide_eq_true_eq]

theorem pass_pass (σ : Tile M → Bool) (f : Flag M) : pass σ (pass σ f) = f := by
  have : ∀ s q, partner s (partner s q) = q := by decide
  exact Prod.ext rfl (this _ _)

theorem turn_pass (σ : Tile M → Bool) (f : Flag M) :
    turn (σ (pass σ f).1) (pass σ f).2 = -turn (σ f.1) f.2 := by
  have : ∀ s q, turn s (partner s q) = -turn s q := by decide
  exact this _ _

theorem ex_add : ∀ (b : Bool) (q c : Fin 4), ex b (q + c + 1) = ex b q + c + 1 := by decide

theorem pass_lift (σ : Tile M → Bool) (f : Flag M) (A : ℤ × ℤ) (q : Fin 4) :
    pass σ (lift f A q) = lift f A (ex (right σ (lift f A q)) q) := by
  rw [pass_eq]
  exact Prod.ext rfl (ex_add _ _ _)

/-- The strand from `f`, as a sequence of flags by which it enters its tiles. -/
def run (σ : Tile M → Bool) (f : Flag M) : ℕ → Flag M
  | 0 => f
  | j + 1 => opp (pass σ (run σ f j))

/-- The lift of a strand to the plane. -/
def liftRun (σ : Tile M → Bool) (f : Flag M) (A : ℤ × ℤ) (q : Fin 4) : ℕ → (ℤ × ℤ) × Fin 4
  | 0 => (A, q)
  | j + 1 =>
    let p := liftRun σ f A q j
    let e := ex (right σ (lift f p.1 p.2)) p.2
    (p.1 + dir e, e + 2)

theorem lift_liftRun (σ : Tile M → Bool) (f : Flag M) (A : ℤ × ℤ) (q : Fin 4) (j : ℕ) :
    lift f (liftRun σ f A q j).1 (liftRun σ f A q j).2 = run σ (lift f A q) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run, ← ih, pass_lift, opp_lift]; rfl

theorem walk_liftRun (σ : Tile M → Bool) (f : Flag M) (A : ℤ × ℤ) (q : Fin 4) :
    Walk (fun j ↦ (liftRun σ f A q j).1) (fun j ↦ (liftRun σ f A q j).2)
      fun j ↦ right σ (run σ (lift f A q) j) := fun j ↦ by
  simp only [← lift_liftRun]
  exact ⟨rfl, rfl⟩

/-! ### Colours of the flags -/

/-- A colouring of the flags for an even torus. It changes along every link. -/
def colour (h : Even M) (f : Flag M) : ZMod 2 :=
  ZMod.castHom (even_iff_two_dvd.1 h) (ZMod 2) (f.1.1 + f.1.2) + (f.2.val : ZMod 2)

theorem colour_opp (h : Even M) (f : Flag M) : colour h (opp f) = colour h f + 1 := by
  have : ∀ q : Fin 4, (((dir q).1 : ZMod 2) + ((dir q).2 : ZMod 2) + ((q + 2).val : ZMod 2)) =
    (q.val : ZMod 2) + 1 := by decide
  simp only [colour, opp, move, map_add, map_intCast]
  linear_combination this f.2

theorem colour_pass (h : Even M) (σ : Tile M → Bool) (f : Flag M) :
    colour h (pass σ f) = colour h f + 1 := by
  have : ∀ s q, ((partner s q).val : ZMod 2) = (q.val : ZMod 2) + 1 := by decide
  simp only [colour, pass, this]
  ring

theorem colour_run (h : Even M) (σ : Tile M → Bool) (f : Flag M) (j : ℕ) :
    colour h (run σ f j) = colour h f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run, colour_opp, colour_pass, ih, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]

theorem colour_ne (h : Even M) (f : Flag M) : colour h f + 1 ≠ colour h f := by
  intro e
  exact absurd (add_eq_left.1 e) (by decide)

end StatMech.Tiles
