module

public import StatMech.Potts.Cubic.Defs
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# The periodic cube and its walk operator

Edges are indexed by a direction and a lower endpoint, so each nearest-neighbour edge
appears once when the side is at least three. `Leaves` records a family of open paths,
pairwise far apart on a dyadic scale, extracted from a long crossing.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic

abbrev Torus (d N : ℕ) := Fin d → ZMod N

variable {d N : ℕ}

scoped instance (priority := 10000) : DecidableEq (Torus d N) :=
  fun a b ↦ Classical.propDecidable (a = b)

def shift (N : ℕ) (i : Fin d) : Torus d N := Pi.single i 1

def torusNet (d N : ℕ) : Network (Torus d N) (Fin d × Torus d N) where
  src := Prod.snd
  dst e := e.2 + shift N e.1

/-- Graph distance on the periodic cube. -/
def torusDist (x y : Torus d N) : ℕ := ∑ i, (x i - y i).valMinAbs.natAbs

theorem torusDist_comm (x y : Torus d N) : torusDist x y = torusDist y x := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

theorem torusDist_triangle (x y z : Torus d N) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  rw [torusDist, torusDist, torusDist, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sub_add_sub_cancel (x i) (y i) (z i)]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem torusDist_shift [NeZero N] (x : Torus d N) (i : Fin d) :
    torusDist (x + shift N i) x ≤ 1 := by
  have h (j : Fin d) : ((x + shift N i) j - x j).valMinAbs.natAbs ≤ if j = i then 1 else 0 := by
    rw [Pi.add_apply, add_sub_cancel_left, shift]
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, ZMod.valMinAbs_natAbs_eq_min, ite_eq_left rfl]
      refine (min_le_left _ _).trans ?_
      rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
    · simp [hj]
  exact (sum_le_sum fun j _ ↦ h j).trans (by simp)

/-- One step of simple random walk. -/
def avg (f : Torus d N → ℝ) (x : Torus d N) : ℝ :=
  (2 * d : ℝ)⁻¹ * ∑ i, (f (x + shift N i) + f (x - shift N i))

variable [NeZero N]

def dot (f g : Torus d N → ℝ) : ℝ := ∑ x, f x * g x

/-- The truncated Green energy of a test function. -/
def green (K : ℕ) (f : Torus d N → ℝ) : ℝ := ∑ j ∈ range (K + 1), dot f (avg^[j] f)

/-- Indicator that a site has the first color. -/
def first {q : ℕ} [NeZero q] (σ : Torus d N → Fin q) (x : Torus d N) : ℝ :=
  if σ x = 0 then 1 else 0

variable (d N) (q : ℕ) [NeZero q] (β : ℝ)

def torusSpin : Weight (Torus d N → Fin q) :=
  (torusNet d N).potts (fun _ ↦ act β) (fun _ ↦ act_nonneg β) (Fin q)

def torusLaw : Weight (Finset (Fin d × Torus d N)) :=
  (torusNet d N).fk (fun _ ↦ act β) (fun _ ↦ act_nonneg β) q (Nat.cast_pos.mpr (NeZero.pos q))

def Reaches (A : Finset (Fin d × Torus d N)) (r : ℕ) : Prop :=
  ∃ y, r ≤ torusDist 0 y ∧ (torusNet d N).Linked A 0 y

def torusArm (r : ℕ) : ℝ :=
  (torusLaw d N q β).expect fun A ↦ if Reaches d N A r then (1 : ℝ) else 0

variable {d N}

def OpenAdj (A : Finset (Fin d × Torus d N)) (x y : Torus d N) : Prop :=
  ∃ i, ((i, x) ∈ A ∧ y = x + shift N i) ∨ ((i, y) ∈ A ∧ x = y + shift N i)

/-- Paths of `n` sites indexed by `2 ^ k` leaves. Two leaves whose indices first agree after
division by `2 ^ (j + 1)` are at distance at least `n * (3 / 2) ^ j`. -/
structure Leaves (d N n k : ℕ) [NeZero N] where
  site : Fin (2 ^ k) → Fin n → Torus d N
  adj : ∀ a (i i' : Fin n), i'.val = i.val + 1 → OpenAdj univ (site a i) (site a i')
  inj : ∀ a, Function.Injective (site a)
  far : ∀ (a b : Fin (2 ^ k)) (j : ℕ), a.val / 2 ^ (j + 1) = b.val / 2 ^ (j + 1) →
    a.val / 2 ^ j ≠ b.val / 2 ^ j → ∀ i i', (n : ℝ) * (3 / 2) ^ j ≤ torusDist (site a i) (site b i')

namespace Leaves
variable {n k : ℕ} (Γ : Leaves d N n k)

def sites : Finset (Torus d N) := univ.image fun e : Fin (2 ^ k) × Fin n ↦ Γ.site e.1 e.2

/-- Each leaf is open, has no open chord, meets each outside site in at most two open edges,
two steps apart, and is connected to the origin. -/
def Follows (A : Finset (Fin d × Torus d N)) : Prop :=
  (∀ a (i i' : Fin n), i'.val = i.val + 1 → OpenAdj A (Γ.site a i) (Γ.site a i')) ∧
  (∀ a (i i' : Fin n), i.val + 1 < i'.val → ¬OpenAdj A (Γ.site a i) (Γ.site a i')) ∧
  (∀ w ∉ Γ.sites, ∀ a (i i' : Fin n), i < i' → OpenAdj A w (Γ.site a i) →
    OpenAdj A w (Γ.site a i') → i'.val = i.val + 2) ∧
  ∀ a i, (torusNet d N).Linked A 0 (Γ.site a i)

/-- Number of edges from an outside site to the leaves, zero on the leaves. -/
def contacts (w : Torus d N) : ℕ :=
  if w ∈ Γ.sites then 0 else #{x ∈ Γ.sites | OpenAdj univ w x}

/-- Logarithmic weight of the open contacts allowed at a site. -/
def charge (β : ℝ) (w : Torus d N) : ℝ :=
  if Γ.contacts w = 0 then 0
  else Real.log (1 + Γ.contacts w * act β + (Γ.contacts w - 1) * act β ^ 2)

end Leaves
end StatMech.Cubic
