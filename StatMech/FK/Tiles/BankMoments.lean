module

public import StatMech.FK.Tiles.BankShells
public import StatMech.FK.Tiles.ShellMoments
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Polynomial moments at a marked bank

Split the dyadic squares along one bank into four residue classes. Exposing the exterior of
an enlarged square determines all earlier counts in its class. A uniform conditional tail for
raw passages across each square then controls every fixed power of the bank factor.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {f : Flag M} {n r : ℕ}
    {lam t C p : ℝ} {cap : Flag M → Flag M} {σ : Tile M → Bool}

namespace BankShell

/-- Switches exposed when estimating passages across level `j`. -/
def exterior (f : Flag M) (j : ℕ) : Finset (Tile M) := univ.filter (· ∉ collar f j)

/-- The levels congruent to `c` modulo four, in increasing order. -/
def group (D : Diagram M) (f : Flag M) (hM : 16 * r ≤ M) (c : Fin 4) : ShellGroup M where
  length := (Nat.log 2 r - 1 + 3 - c.val) / 4
  exposed i := exterior f (4 * i + c.val)
  count i := rawCount D f (4 * i + c.val)
  past := by
    intro j hj i hi τ υ he
    exact congrArg Nat.cast (rawCount_eq_of_exterior (D := D) (f := f)
      (i := 4 * i + c.val) (j := 4 * j + c.val) hM (by omega) (by omega) (by omega)
      (by omega) fun v hv ↦ he v (mem_filter.mpr ⟨mem_univ _, hv⟩))

/-- Each level occurs exactly once across the four classes, also at a truncated last block. -/
theorem sum_total (D : Diagram M) (f : Flag M) (hM : 16 * r ≤ M) (τ : Tile M → Bool) :
    ∑ c, (group D f hM c).total τ =
      ∑ j ∈ range (Nat.log 2 r - 1), rawCount D f j τ := by
  rw [← sum_fiberwise (range (Nat.log 2 r - 1)) (fun j ↦ (⟨j % 4, by omega⟩ : Fin 4))]
  refine sum_congr rfl fun c _ ↦ ?_
  unfold ShellGroup.total
  refine sum_nbij' (fun i ↦ 4 * i + c.val) (· / 4) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  all_goals
    intro i hi
    simp only [group, mem_filter, mem_range, Fin.ext_iff] at hi ⊢
    omega

/-- Logarithmic length, with a coefficient independent of the torus and the bank. -/
theorem length_le (D : Diagram M) (f : Flag M) (hM : 16 * r ≤ M) (hr : r ≤ n) (c : Fin 4) :
    ((group D f hM c).length : ℝ) ≤ (log 2)⁻¹ * log n := by
  have h : (group D f hM c).length ≤ Nat.log 2 r := by
    simp only [group]
    omega
  refine (Nat.cast_le.mpr (h.trans (Nat.log_mono_right hr))).trans ?_
  simpa only [logb, Nat.cast_ofNat, div_eq_mul_inv, mul_comm] using natLog_le_logb n 2

/-- Exterior-conditional tail for flag-disjoint passages on the bank's buffered squares.
The same constants must apply to every level and every exterior trace. -/
def Tails (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (r : ℕ) (f : Flag M) (t C : ℝ) : Prop :=
  ∀ j < Nat.log 2 r - 1, ∀ k : ℕ, D.TraceBound lam cap σ (exterior f j)
    (fun τ ↦ if D.rawPassages (patch f j) τ k then 1 else 0) (C * exp (-(t * k)))

/-- The tail estimate with a spare `log 2` of decay supplies the conditional moments
for all four classes. -/
theorem Tails.moment (ht : Tails D lam cap σ r f (t + log 2) C)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C) (hM : 16 * r ≤ M) (c : Fin 4) :
    (group D f hM c).Moment D lam cap σ t (2 * C) := by
  intro i hi
  have hj : 4 * i + c.val < Nat.log 2 r - 1 := by
    simp only [group] at hi
    omega
  refine TraceBound.exp_of_tail h₀ h₁ hC (rawCount D f (4 * i + c.val)) fun k ↦ ?_
  simpa only [group, le_rawCount] using ht _ hj k

end BankShell

/-- **Polynomial upper moment at one bank.** For a fixed real order `p`, only one tail rate
is required. With uniform passage constants the polynomial is independent of the diagram,
bank, exterior completion and cutoff `r ≤ n`. -/
theorem bondMean_bank_le_of_tails (hD : D.Regular r) (hr : r ≤ n)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hp : 0 ≤ p) (hC : 1 ≤ C)
    (ht : BankShell.Tails D lam cap σ r f (p * log (2 / sin lam) * 4 + log 2) C) :
    D.bondMean lam cap σ (fun τ ↦ D.siteFactor lam r (.inl f) τ ^ p) ≤
      exp ((log 2)⁻¹ * log (2 * C) * log n + (p * log (2 / sin lam) * 3 + log 4)) := by
  have hm := BankShell.Tails.moment ht h₀ h₁ (zero_le_one.trans hC) hD.size
  have hz (τ : Tile M → Bool) : D.arcsOver r τ f ≤
      3 + 1 * ∑ c, (BankShell.group D f hD.size c).total τ := by
    rw [one_mul, BankShell.sum_total]
    exact arcsOver_le_rawCounts hD τ f
  have hb := bondMean_siteFactor_le_of_shells (b := 3) (d := 1) (B := 0) (r := r)
    (L := 2 * C) h₀ h₁ hp (by linarith) (by decide) (BankShell.group D f hD.size)
    (fun c ↦ by simpa using BankShell.length_le D f hD.size hr c)
    (by simpa using hm) (.inl f) hz
  simpa using hb

/-- Natural powers for all marked banks at once, in particular the order `2 * J` used
in the second moment estimate for the product of the local factors. -/
theorem bondMean_mark_le_of_tails {q : ℕ} (hD : D.Regular r) (hr : r ≤ n)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C)
    (ht : ∀ g, D.Mark g →
      BankShell.Tails D lam cap σ r g (q * log (2 / sin lam) * 4 + log 2) C)
    (hf : D.Mark f) :
    D.bondMean lam cap σ (fun τ ↦ D.siteFactor lam r (.inl f) τ ^ q) ≤
      exp ((log 2)⁻¹ * log (2 * C) * log n + (q * log (2 / sin lam) * 3 + log 4)) := by
  simpa only [rpow_natCast] using
    bondMean_bank_le_of_tails hD hr h₀ h₁ (Nat.cast_nonneg q) hC (ht f hf)

end StatMech.Tiles.Diagram
