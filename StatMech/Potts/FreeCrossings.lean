module

public import StatMech.Potts.DyadicFlood

/-!
# Free box crossings for the critical three-state random-cluster model

The free law on a finite set of sites, and the probability that an open path crosses a
rectangle lengthwise. `FreeCrossings` is the published box-crossing theorem in the only form
used here: integer aspect ratios, with a margin of one width on every side. It is a statement
about finite volumes. It is assumed where needed and is not proved in this library.

A public Lean proof exists: Zijie Zhuang, PottsContinuity-lean, commit `f458b19`, Lean 4.35.0-rc3
(https://github.com/zijie123123/PottsContinuity-lean). We built it at that version and checked in
Lean that it implies `FreeCrossings`. This library does not depend on it.
-/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.ThreeState.SquareBox

/-- The square-lattice bonds between sites of a finite set, each stored once. -/
abbrev Bond (S : Finset (ℤ × ℤ)) := {p : ↥S × ↥S // Forward p.1.val p.2.val}

/-- The induced graph on a finite set of sites, with bonds oriented east or north. -/
def netOn (S : Finset (ℤ × ℤ)) : Network ↥S (Bond S) where
  src e := e.val.1
  dst e := e.val.2

/-- The free three-state random-cluster law on `S` at the self-dual activity `√3`. -/
def freeFK (S : Finset (ℤ × ℤ)) : Weight (Finset (Bond S)) :=
  (netOn S).fk (fun _ ↦ Real.sqrt 3) (fun _ ↦ Real.sqrt_nonneg _) 3 (by norm_num)

/-- The rectangle `[a,b] × [c,d]`. -/
def rect (a b c d : ℤ) : Finset (ℤ × ℤ) := Finset.Icc a b ×ˢ Finset.Icc c d

/-- An open path inside `[0,an] × [0,n]` joins its left side to its right side. -/
def Crossed (S : Finset (ℤ × ℤ)) (a n : ℕ) (A : Finset (Bond S)) : Prop :=
  ∃ x y : ↥S, x.val ∈ rect 0 (a * n) 0 n ∧ y.val ∈ rect 0 (a * n) 0 n ∧
    x.val.1 = 0 ∧ y.val.1 = a * n ∧
    (netOn S).Linked (A.filter fun e ↦
      e.val.1.val ∈ rect 0 (a * n) 0 n ∧ e.val.2.val ∈ rect 0 (a * n) 0 n) x y

/-- Probability of `Crossed` under the free law on `[-n,(a+1)n] × [-n,2n]`. -/
def crossing (a n : ℕ) : ℝ :=
  Reveal.event (freeFK (rect (-n) ((a + 1) * n) (-n) (2 * n))) (Crossed _ a n)

/-- Duminil-Copin, Sidoravicius and Tassion, *Continuity of the phase transition for planar
random-cluster and Potts models with 1 ≤ q ≤ 4*, arXiv:1505.04159v1, Theorem 3 (property P5)
with Theorem 4, at `q = 3`. For each aspect ratio the crossing probability is bounded below
uniformly in the scale. Only integer aspect ratios are assumed. -/
def FreeCrossings : Prop := ∀ a : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ crossing a n

variable {S : Finset (ℤ × ℤ)} {a b c d : ℤ}

theorem mem_rect {p : ℤ × ℤ} : p ∈ rect a b c d ↔ (a ≤ p.1 ∧ p.1 ≤ b) ∧ c ≤ p.2 ∧ p.2 ≤ d := by
  simp only [rect, Finset.mem_product, Finset.mem_Icc]

/-- The library's boxes are the case `S = box m`. -/
theorem netOn_box (m : ℕ) : netOn (box m) = net m := rfl

theorem freeFK_box (m : ℕ) : freeFK (box m) = squareFK m := rfl

/-- Opening bonds preserves a crossing. -/
theorem crossed_mono (S : Finset (ℤ × ℤ)) (a n : ℕ) : Monotone (Crossed S a n) := by
  rintro A B h ⟨x, y, hx, hy, h₀, h₁, hl⟩
  exact ⟨x, y, hx, hy, h₀, h₁, (netOn S).linked_mono _ (Finset.filter_subset_filter _ h) hl⟩

end StatMech.ThreeState.SquareBox
