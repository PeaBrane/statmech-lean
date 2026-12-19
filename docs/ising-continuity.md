# Critical Ising magnetization on the cubic lattice

[Critical.lean](../StatMech/RandomCurrent/Critical.lean) proves the nearest-neighbor
three-dimensional magnetization conclusion of [Aizenman, Duminil-Copin and
Sidoravicius, Corollary 1.4](https://arxiv.org/abs/1311.1937). The proof combines
their infrared argument with the finite-box two-arm method in
[Pei, §§3–8](https://arxiv.org/abs/2612.12311v1).

```lean
import StatMech.RandomCurrent.Critical
open StatMech.RandomCurrent.Box

#check critical_ising
#check critical_magnetization
#check continuousAt_critical
#check critical_center
```

These statements have no model assumptions to supply. In particular, Lean proves
$0 < \beta_c$, $m^+(\beta_c)=0$, continuity of $m^+$ at $\beta_c$, and
$m^+(\beta)>0$ exactly for $\beta>\beta_c$ among positive inverse temperatures.

## Which magnetization?

[Box.lean](../StatMech/RandomCurrent/Box.lean) uses $\{0,\ldots,n-1\}^3$.
Each interior nearest-neighbor pair contributes $\beta\sigma_x\sigma_y$ once to the
exponent of the Gibbs weight. Each missing neighbor contributes $\beta\sigma_x$
for plus boundary conditions. A one-site box has field $6\beta$.
The network implementation fills unused edge slots with loops. The spin-independent
factors cancel in `magnetization_eq_expectation`.

The definition of `spontaneous` takes an infimum over all finite cubes and observation
sites. [Pinning](../StatMech/RandomCurrent/PinBox.lean) proves volume comparison.
[Center.lean](../StatMech/RandomCurrent/Center.lean) identifies this infimum with the
limit at the center of odd cubes and with the limit along any sequence of sites
receding from all six faces. The definition of `criticalBeta` takes the infimum of
positive inverse temperatures with positive spontaneous magnetization. The proof
establishes that this set is nonempty and bounded away from zero.

## How the proof fits together

| Step | Result and implementation |
| --- | --- |
| Currents | [Integer sums](../StatMech/RandomCurrent/Series.lean) recover the parity and occupancy weights from $J^k/k!$. [Switching](../StatMech/RandomCurrent/Switching.lean) adds a supported parity flow to both currents, keeping their joint support fixed. [Spin.lean](../StatMech/RandomCurrent/Spin.lean) identifies normalized source sums with Gibbs correlations. |
| Two arms | [Adaptive exploration](../StatMech/RandomCurrent/Exploration.lean) and [boundary counting](../StatMech/RandomCurrent/GGRBound.lean) control the number of edges between distinct boundary clusters. Conditioning on parities transfers this to [double currents](../StatMech/RandomCurrent/GGRCurrent.lean). The [cubic estimate](../StatMech/RandomCurrent/BoxArms.lean) is sublinear in the volume. |
| A small window | [GoodBox.lean](../StatMech/RandomCurrent/GoodBox.lean) finds a translate of any fixed finite window in which the sum of split probabilities is arbitrarily small. [LatticeWalk.lean](../StatMech/RandomCurrent/LatticeWalk.lean) transports this to pairs and bounds the plus/free discrepancy by the probability of reaching the ghost. |
| Vanishing criterion | [Averaged.lean](../StatMech/RandomCurrent/Averaged.lean) takes the supremum of free two-point functions over all placements of each displacement in finite boxes. If this envelope has arbitrarily small finite-set averages, the magnetization vanishes. |
| Infrared bound | [Gaussian domination](../StatMech/RandomCurrent/TorusReflection.lean) on every even torus follows by reflecting a maximizing field across a bond. [The variance estimate](../StatMech/RandomCurrent/TorusVariance.lean), [discrete Green identity](../StatMech/RandomCurrent/GreenLap.lean) and [torus bound](../StatMech/RandomCurrent/TorusBound.lean) give the quadratic correlation estimate. |
| Removing the constant mode | [TorusZero.lean](../StatMech/RandomCurrent/TorusZero.lean) bounds the spatial average by a fixed-box plus magnetization and a volume ratio. Thus it tends to zero below the transition. [InfraredGrid.lean](../StatMech/RandomCurrent/InfraredGrid.lean) takes the singular Green sum to its integral. |
| Critical limit | [TorusLimit.lean](../StatMech/RandomCurrent/TorusLimit.lean) takes the periodic limit below the transition and then uses finite-volume continuity. [Envelope.lean](../StatMech/RandomCurrent/Envelope.lean) allows different boxes for every pair. [Transition.lean](../StatMech/RandomCurrent/Transition.lean) obtains the ordered phase from the diagonal test and vanishing averages from Green decay. [HighTempBox.lean](../StatMech/RandomCurrent/HighTempBox.lean) gives a disordered interval. |

The key order of choices in the finite proof is worth spelling out. Write $C(x,y)$
for the envelope. If $m^2>C(x,y)$ at one displacement, switching along a fixed path
gives a uniform positive lower bound on the ghost probability at copies of its
first endpoint. Choose a finite set with average correlation below the square of
that lower bound. After placing all the paths in a common window, translate the
window to make the split terms as small as needed. The second-moment bound on
the number of ghost connections now gives a contradiction. The cost of a path
can grow exponentially in its length because the window is fixed before the
outer cube grows.

The infrared estimate used here is the sufficient upper bound
$\sum_{x,y\in B} C(x,y) \le (2/\beta_c)\sum_{x,y\in B}G(x-y)$ with the
library's Laplacian normalization. The envelope formulation avoids constructing
an infinite-volume current law or proving uniqueness of its infinite cluster.
[Exhaustion.lean](../StatMech/RandomCurrent/Exhaustion.lean) also provides the
probabilistic route with explicit convergence and uniqueness hypotheses.

## Reusable consequences and remaining inputs

- [Finite FK two arms](../StatMech/RandomCurrent/GGRLocal.lean) gives the free
  cubic-box expectation bound and convergence to zero after division by volume.
  The directional infinite-volume transfer takes local limits as inputs.
- [Rates.critical_of_windows](../StatMech/RandomCurrent/RatesCritical.lean)
  gives exponents below $1/68$ for the free arm, $1/216$ for energy, and
  $1/44280$ for the wired arm **conditional on the stated window estimates**.
  The last number uses direct local comparison of the arm event. To apply it
  to the lattice one still needs the polynomial cost for separated pairs and
  the local correlation and domain comparisons in `FreePair`, `BulkWindow` and
  `SpinWindow`. The continuity proof uses a weaker path estimate.
- [Field moments](../StatMech/RandomCurrent/FieldMoment.lean) bound the increase
  under nonnegative fields by a sum of products of lower moments.
  [Block spins](../StatMech/RandomCurrent/FieldBlock.lean) transfer this to
  convergent moment approximations. Construction of a $\phi^4$ approximation
  remains separate. [FieldFour.lean](../StatMech/RandomCurrent/FieldFour.lean)
  proves the zero-field four-spin Lebowitz inequality.
- [Poisson Boolean failure comparison](../StatMech/Percolation/Boolean/Failure.lean)
  proves the fixed and marked-ball comparison of [Pei, §§3 and 8](https://zenodo.org/records/24263990).
  The void formula in a totally bounded window suffices. Cells are joined if
  any representatives could be adjacent, so touching balls cause no ambiguity.
  [SharedBits.lean](../StatMech/Percolation/Boolean/SharedBits.lean) proves the
  four-vertex counterexample for dependent edges. The Boolean critical
  nonpercolation theorem requires the subsequent geometric and exploration steps.
