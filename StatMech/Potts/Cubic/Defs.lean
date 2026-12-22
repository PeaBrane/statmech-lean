module

public import StatMech.Potts.Coupling
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Nearest-neighbour Potts and random-cluster models on cubes of the integer lattice

The Potts weight is `exp β` for each matching edge, at zero field. The random-cluster weight is
`(exp β - 1) ^ #open * q ^ #clusters`, so the bond parameter is `p = 1 - exp (-β)`. A convention
that weights the scalar product of simplex vectors uses `(q - 1) / q` times this `β`.
Free cubes keep all their sites. Wired cubes identify the sites on the faces with one vertex.
The order parameter is the infimum over cubes of the wired probability that the origin is
connected to the faces, and the threshold is the infimum of the couplings where it is positive.
All quantities are limits or infima over finite cubes. No infinite-volume measure is constructed.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

abbrev Site (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

/-- Compare sites as in the network sums, so that all configuration sums share one instance. -/
scoped instance (priority := 10000) : DecidableEq (Site d) :=
  fun a b ↦ Classical.propDecidable (a = b)

scoped instance (priority := 10000) (s : Finset (Site d)) : DecidableEq s :=
  fun a b ↦ Classical.propDecidable (a = b)

def dir (i : Fin d) : Site d := Pi.single i 1

/-- Graph distance to the origin. -/
def norm1 (x : Site d) : ℕ := ∑ i, (x i).natAbs

/-- The cube of sites with all coordinates between `-l` and `l`. -/
def box (d l : ℕ) : Finset (Site d) := Fintype.piFinset fun _ ↦ Icc (-(l : ℤ)) l

theorem mem_box {l : ℕ} {x : Site d} : x ∈ box d l ↔ ∀ i, (x i).natAbs ≤ l := by
  simp only [box, Fintype.mem_piFinset, mem_Icc]
  exact forall_congr' fun i ↦ by omega

theorem zero_mem_box (d l : ℕ) : (0 : Site d) ∈ box d l := mem_box.mpr fun _ ↦ by simp

/-- Sites of the cube off its faces. -/
def inner (d l : ℕ) : Finset (Site d) := (box d l).filter fun x ↦ ∀ i, (x i).natAbs < l

/-- Each nearest-neighbour edge of the cube once, as a direction and its lower endpoint. -/
def bonds (d l : ℕ) : Finset (Fin d × Site d) :=
  (univ ×ˢ box d l).filter fun e ↦ e.2 + dir e.1 ∈ box d l

theorem mem_bonds {l : ℕ} {e : Fin d × Site d} :
    e ∈ bonds d l ↔ e.2 ∈ box d l ∧ e.2 + dir e.1 ∈ box d l := by
  simp [bonds]

def freeNet (d l : ℕ) : Network (box d l) (bonds d l) where
  src e := ⟨e.1.2, (mem_bonds.mp e.2).1⟩
  dst e := ⟨e.1.2 + dir e.1.1, (mem_bonds.mp e.2).2⟩

/-- Send the faces, and everything outside the cube, to a single vertex `none`. -/
def collapse (d l : ℕ) (x : Site d) : Option (inner d l) :=
  if h : x ∈ inner d l then some ⟨x, h⟩ else none

/-- The cube with its faces identified. Edges between two faces become loops, whose weight cancels
in the law. Edges from one inner site to several faces stay parallel, and each of them counts. -/
def wiredNet (d l : ℕ) : Network (Option (inner d l)) (bonds d l) where
  src e := collapse d l e.1.2
  dst e := collapse d l (e.1.2 + dir e.1.1)

/-- The odds `p / (1 - p) = exp β - 1` of an open bond, set to zero at negative couplings. -/
def act (β : ℝ) : ℝ := max (Real.exp β - 1) 0

theorem act_nonneg (β : ℝ) : 0 ≤ act β := le_max_right _ _

theorem act_of_nonneg {β : ℝ} (h : 0 ≤ β) : act β = Real.exp β - 1 :=
  max_eq_left (sub_nonneg.mpr (Real.one_le_exp h))

variable (d) (q : ℕ) [NeZero q] (β : ℝ)

def freeLaw (l : ℕ) : Weight (Finset (bonds d l)) :=
  (freeNet d l).fk (fun _ ↦ act β) (fun _ ↦ act_nonneg β) q (Nat.cast_pos.mpr (NeZero.pos q))

def wiredLaw (l : ℕ) : Weight (Finset (bonds d l)) :=
  (wiredNet d l).fk (fun _ ↦ act β) (fun _ ↦ act_nonneg β) q (Nat.cast_pos.mpr (NeZero.pos q))

/-- Free probability in the cube that the origin is connected to graph distance at least `r`.
Free laws increase with the cube, so a bound for every `l` is a bound in infinite volume. -/
def freeArm (l r : ℕ) : ℝ :=
  (freeLaw d q β l).expect fun A ↦
    if ∃ y : box d l, r ≤ norm1 y.1 ∧ (freeNet d l).Linked A ⟨0, zero_mem_box d l⟩ y
      then (1 : ℝ) else 0

/-- Wired probability in the cube that the origin is connected to the faces. -/
def wiredArm (l : ℕ) : ℝ :=
  (wiredLaw d q β l).expect fun A ↦
    if (wiredNet d l).Linked A (collapse d l 0) none then (1 : ℝ) else 0

/-- The normalized wired order parameter. Wired laws decrease with the cube, and by the standard
comparison this infimum is the wired probability that the origin lies in an infinite cluster. -/
def order : ℝ := ⨅ l, wiredArm d q β l

/-- The onset of wired order, `-log (1 - p_c)` in terms of the critical bond parameter.
If no coupling gives order the value is zero, so a positive threshold implies that order occurs. -/
def threshold : ℝ := sInf {β | 0 ≤ β ∧ 0 < order d q β}

/-- Logarithm of the free Potts partition sum of the cube, per site. -/
def boxPressure (l : ℕ) : ℝ :=
  Real.log (∑ σ : box d l → Fin q, (freeNet d l).spinMass (fun _ ↦ act β) σ) / #(box d l)

/-- The limiting pressure per site. It is meaningful where the limit exists, which is the field
`Discontinuous.volume`. -/
def pressure : ℝ := limUnder atTop fun l ↦ boxPressure d q β l

/-- A discontinuous transition at the onset of order: the order parameter jumps, free
connections decay exponentially at the threshold, uniformly in the cube, and the pressure
has distinct one-sided derivatives there. The size `1 / 1000` of the jump is the constant obtained
in high dimensions, not part of a general definition. -/
structure Discontinuous : Prop where
  onset : 0 < threshold d q
  jump : 1 / 1000 ≤ order d q (threshold d q)
  decay : ∃ C c : ℝ, 0 < c ∧ ∀ l r : ℕ,
    freeArm d q (threshold d q) l r ≤ C * Real.exp (-c * r)
  volume : ∀ β, 0 ≤ β → Tendsto (fun l ↦ boxPressure d q β l) atTop (𝓝 (pressure d q β))
  latent : ∃ a b : ℝ, a < b ∧
    HasDerivWithinAt (pressure d q) a (Set.Iic (threshold d q)) (threshold d q) ∧
    HasDerivWithinAt (pressure d q) b (Set.Ici (threshold d q)) (threshold d q)

end StatMech.Cubic
