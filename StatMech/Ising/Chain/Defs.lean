module

public import StatMech.RandomCurrent.FKBridge
public import StatMech.Percolation.HeavierKernels.Defs

/-!
# The Ising chain with long-range couplings

Spins on `ℤ` with the coupling `J |x - y|` between `x` and `y`. The spontaneous magnetization is
defined from finite intervals with all spins outside equal to `+1`. The second half of the file has
the quantities used in the proofs. There the inverse temperature is part of the couplings `K`.
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.RandomCurrent (Bit spin)
open StatMech.RandomCurrent.Mixing (isingFK event)
namespace StatMech.IsingChain

/-- The energy of the spins `σ` on `{0, …, N - 1}`, with coupling `J |i - l|` between `i` and `l`
and all spins of `ℤ` outside equal to `+1`. The points on the left of the interval are at the
distances `i + 1, i + 2, …` from `i`, those on the right at the distances `N - i, N - i + 1, …`. -/
def energy (J : ℕ → ℝ≥0) (N : ℕ) (σ : Fin N → Bit) : ℝ :=
  ∑ i : Fin N, ∑ l ∈ Ioi i, (J (l - i) : ℝ) * (spin (σ i) * spin (σ l)) +
    ∑ i : Fin N, (∑' k : ℕ, (J (i + 1 + k) : ℝ) + ∑' k : ℕ, (J (N - i + k) : ℝ)) * spin (σ i)

/-- The mean of the spin in the middle of an interval with `2 n + 1` points at inverse temperature
`β`, with all spins outside the interval equal to `+1`. -/
def plusMean (J : ℕ → ℝ≥0) (β : ℝ) (n : ℕ) : ℝ :=
  (∑ σ : Fin (2 * n + 1) → Bit,
      Real.exp (β * energy J (2 * n + 1) σ) * spin (σ ⟨n, by omega⟩)) /
    ∑ σ : Fin (2 * n + 1) → Bit, Real.exp (β * energy J (2 * n + 1) σ)

/-- The spontaneous magnetization `m*(β)`. By `tendsto_plusMean` it is the limit of `plusMean`. -/
def spontaneous (J : ℕ → ℝ≥0) (β : ℝ) : ℝ := ⨅ n, plusMean J β n

/-- The critical inverse temperature `β_c`, the infimum of the `β ≥ 0` with `m*(β) > 0`. -/
def critical (J : ℕ → ℝ≥0) : ℝ := sInf {β | 0 ≤ β ∧ 0 < spontaneous J β}

/-- The interaction energy of the spins `σ` on `{0, …, N - 1}`. -/
def pairEnergy (K : ℕ → ℝ≥0) (N : ℕ) (σ : Fin N → Bit) : ℝ :=
  ∑ i : Fin N, ∑ l ∈ Ioi i, (K (l - i) : ℝ) * (spin (σ i) * spin (σ l))

/-- The Boltzmann weight of `σ` in the fields `g`. -/
def weight (K : ℕ → ℝ≥0) (N : ℕ) (g : Fin N → ℝ) (σ : Fin N → Bit) : ℝ :=
  Real.exp (pairEnergy K N σ + ∑ i, g i * spin (σ i))

/-- The partition sum on `{0, …, N - 1}` in the fields `g`. -/
def partition (K : ℕ → ℝ≥0) (N : ℕ) (g : Fin N → ℝ) : ℝ := ∑ σ, weight K N g σ

/-- The mean of `f` on `{0, …, N - 1}` in the fields `g`. -/
def mean (K : ℕ → ℝ≥0) (N : ℕ) (g : Fin N → ℝ) (f : (Fin N → Bit) → ℝ) : ℝ :=
  (∑ σ, weight K N g σ * f σ) / partition K N g

/-- The uniform field `h` together with the field of the spins outside the interval, all equal to
`+1`. -/
def plusField (K : ℕ → ℝ≥0) (N : ℕ) (h : ℝ) (i : Fin N) : ℝ :=
  h + (∑' k : ℕ, (K (i + 1 + k) : ℝ) + ∑' k : ℕ, (K (N - i + k) : ℝ))

/-- The magnetization of the plus state in the field `h ≥ 0`. -/
def magnetization (K : ℕ → ℝ≥0) (h : ℝ) : ℝ :=
  ⨅ n : ℕ, mean K (2 * n + 1) (plusField K (2 * n + 1) h) fun σ ↦ spin (σ ⟨n, by omega⟩)

/-- The pressure, the limit of `log Z / N` with free boundary conditions. -/
def pressure (K : ℕ → ℝ≥0) (h : ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ Real.log (partition K N fun _ ↦ h) / N

/-- The deficit `N p - log Z` of the free interval without a field. -/
def deficit (K : ℕ → ℝ≥0) (N : ℕ) : ℝ := N * pressure K 0 - Real.log (partition K N 0)

/-- The sum of the couplings of one spin to the spins on its right. -/
def total (K : ℕ → ℝ≥0) : ℝ := ∑' d : ℕ, (K (d + 1) : ℝ)

/-- The interval `{0, …, N - 1}` as a network with one edge for each ordered pair. -/
def line (N : ℕ) : Network (Fin N) (Fin N × Fin N) := ⟨Prod.fst, Prod.snd⟩

/-- The couplings on `line N`. Only the pairs in increasing order have a coupling. -/
def coupling (K : ℕ → ℝ≥0) (N : ℕ) (e : Fin N × Fin N) : ℝ :=
  if e.1 < e.2 then K (e.2 - e.1) else 0

theorem coupling_nonneg (K : ℕ → ℝ≥0) (N : ℕ) (e : Fin N × Fin N) : 0 ≤ coupling K N e := by
  unfold coupling
  split
  · exact NNReal.coe_nonneg _
  · exact le_rfl

/-- `K` has dense blocks if for some `η > 0` and arbitrarily large `N`, with probability at least
`η` in the free random-cluster measure on `{0, …, N - 1}`, some cluster has at least `η N`
points. -/
def DenseBlocks (K : ℕ → ℝ≥0) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ᶠ N : ℕ in atTop,
    η ≤ event (isingFK (line N) (coupling K N) (coupling_nonneg K N))
      fun A ↦ ∃ x, η * N ≤ {y | (line N).Linked A x y}.ncard

end StatMech.IsingChain
