![Blue and silver lattice spins turning into a vortex with a vivid pink core](docs/spin-vortex.png)

# StatMech

**A mathematical physics library for Lean 4.**

[Get started](#get-started) · [Explore the library](#explore-the-library) · [Checked results](#checked-results) · [Contribute](#contribute)

How does a probability about random bonds become a spin correlation? What changes when you draw the disorder first and the spins second? Which steps of a continuum argument survive if you weaken the regularity assumptions?

StatMech is a collection of definitions and machine-checked proofs for questions like these. The aim is to make the mathematics reusable across models. Bring a theorem, a counterexample, a better abstraction, or a question about the physics.

## One identity, two pictures

Give every connected component of a random bond configuration an independent color. Two sites in the same component agree with certainty. Two sites in different components agree with probability $1/q$. For the Potts and random-cluster models, [`Network.spin_pair`](StatMech/Potts/TwoPoint.lean) proves

$$
\Pr(\sigma_x = \sigma_y)
= \frac{1}{q} + \left(1 - \frac{1}{q}\right)\Pr(x\leftrightarrow y).
$$

The interesting part is showing the coloring procedure gives the right spin distribution. Follow [the coupling proof](StatMech/Potts/Coupling.lean), or [play with four bonds](https://peabrane.github.io/post/statmech-lean/) to see what changes when there are four marked sites.

## Explore the library

| I want to work with… | Start here |
| --- | --- |
| Finite probability and observables | [Weights and marginal transfer](StatMech/Finite/Weight.lean) · [Gibbs laws, quenched averages and gauge symmetry](StatMech/Finite/Gibbs.lean) |
| Graphs and random clusters | [Bond configurations and connected components](StatMech/Finite/Bonds.lean) · [Edwards–Sokal coupling](StatMech/Potts/Coupling.lean) |
| Correlation inequalities | [FK positive association and stochastic monotonicity](StatMech/Potts/Association.lean) |
| Infinite-volume states | [Resampling and DLR existence](StatMech/Gibbs/Existence.lean) · [Borel conditional laws](StatMech/Gibbs/Events.lean) · [Ising and Potts interactions](StatMech/Gibbs/Lattice.lean) |
| Spin correlations | [Two points](StatMech/Potts/TwoPoint.lean) · [Character averages](StatMech/Potts/Charges.lean) · [Three- and four-state examples](StatMech/Potts/LowPoints.lean) |
| Disordered systems | [Exact four-cycle Ising calculation](StatMech/Ising/FourCycle.lean) · [Nishimori comparisons](StatMech/Ising/Nishimori.lean) · [Bond interpolation](StatMech/Ising/Interpolation.lean) |
| Two replicas and blue clusters | [Blue bonds](StatMech/CMR/Blue.lean) · [Cluster conditioning](StatMech/CMR/Cluster.lean) · [Selected limits](StatMech/CMR/Transfer.lean) |
| Spatial averages | [Følner windows and the mean ergodic theorem](StatMech/Analysis/Ergodic.lean) · [Stationary limits](StatMech/CMR/Stationary.lean) |
| Special functions | [Gauss equation and Wronskian](StatMech/Analysis/Gauss.lean) · [Local uniqueness](StatMech/Analysis/GaussUnique.lean) · [Pfaff transformation](StatMech/Analysis/Pfaff.lean) · [Quadratic transformation](StatMech/Analysis/Quadratic.lean) · [ODE bases](StatMech/Analysis/ODEBasis.lean) |
| Complex analysis | [Growth and the maximum principle](StatMech/Analysis/NormGrowth.lean) · [Bounded singularities](StatMech/Analysis/Punctured.lean) · [Signed orders](StatMech/Analysis/Divisor.lean) |
| Analytic germs | [Polarization](StatMech/Analysis/Polarization.lean) · [Independent right factors](StatMech/Analysis/MinimalTensor.lean) · [Coefficient extraction](StatMech/Analysis/Coefficients.lean) |
| Two-dimensional conformal field theory | [Three-state degree bounds](StatMech/CFT/ThreeState.lean) · [Unitary charts](StatMech/CFT/Atlas.lean) · [Fusion and uniqueness](StatMech/CFT/Fusion.lean) |

### Conventions

- A `Weight` has nonnegative masses and strictly positive total. Normalization happens when taking an expectation.
- A `Network` uses indexed edges, so loops, parallel edges and isolated vertices make sense. The finite coupling uses free boundary conditions.
- A configuration of open bonds $A$ has weight $q^{k(A)}\prod_{e\in A} v_e$. The FK law accepts any positive real $q$ and nonnegative activities. In the spin coupling $q$ counts the colors, and an equal-spin edge contributes $1+v_e$.
- Gibbs weights use $\exp(\beta\,\mathrm{score})$, with the score equal to minus the Hamiltonian.

## Checked results

**Finite models.** Both Edwards–Sokal marginals, partition equality and expectation transfer are proved. Clusterwise charge neutrality determines multipoint character averages, even with repeated marks. In the three-state four-point example the all-connected event contributes once.

**Random clusters.** On any finite network, increasing real observables are positively correlated for $q\geq 1$. Raising the edge activities and lowering $q$ within that range increases their expectations. Zero activities are allowed.

**Infinite volume.** Every locally finite interaction of finite support terms on countably many sites with nonempty finite spins admits a Gibbs state. The library constructs the resampling kernels, proves consistency and takes a compact intersection of weakly closed constraints. Examples include the nearest-neighbor three-state model on the whole square lattice. Existence leaves uniqueness and convergence of any particular sequence of volumes open.

### From papers to Lean

[Theorem 2, equations (2) and (3)](https://peabrane.github.io/files/papers/25026035.pdf#page=2) of *Failure of Nishimori domination for cut energies in the fair ±J Ising model* is [`FourCycle.checkerboard_cut`](StatMech/Ising/FourCycle.lean#L134-L159). It derives both exact, strictly positive differences from the Gibbs experiment for every $\beta>0$. [Proposition 3](StatMech/Ising/NestedCuts.lean#L137-L164) gives nested cuts for which the comparison holds on every upper orthant and reverses on a union of two of them.

[Theorem 1, equations (1) and (2)](https://peabrane.github.io/files/papers/25042583.pdf#page=2) of *Exponential and extremal Nishimori comparisons for binary Ising disorder* is [`Tilt.nishimori_comparisons`](StatMech/Ising/Nishimori.lean#L46-L93). The [comparison predicate](StatMech/Ising/Tilt.lean#L27-L34) spells out the direction, equality at tilt one and exact strictness criteria. The result concerns simultaneous satisfaction and joint exponential tests. The four-cycle example shows why the choice of test matters.

[Lemmas 2 and 3](https://peabrane.github.io/files/papers/24455534.pdf#page=2) of *Blue-Cluster Density Imbalance Characterizes Overlap Order in the Edwards–Anderson Spin Glass* start with a graph split at a proposed cluster. [Closing the cut](StatMech/CMR/Cluster.lean#L114-L132) makes the exterior overlap a negative ratio of sums of squares. For a [singleton](StatMech/CMR/Root.lean#L88-L107), the bound has an explicit coefficient. Both statements allow several edges to meet the same exterior spin.

For the infinite-volume problem, [`Periodic.order`](StatMech/CMR/Comparison.lean#L164-L170) proves both directions of the order equivalence and a strict moment comparison. It takes a weak limit, finite-model identities, spatial averages and a local expansion with centered errors as inputs. Applying it to Theorem 1 still requires constructing those data together for the periodic two-replica experiment.

### What can a half-turn see?

A full loop around a collision gives the same phase to weights $0$ and $3$. Exchanging the points once distinguishes them. The [four-spin guide](docs/four-spin.md) follows six explicit functions from their leading powers through [both exchanges](StatMech/CFT/UnitaryCrossing.lean). One normalization makes the crossing matrix a unitary reflection involving the golden ratio. The [three scalar pairings](StatMech/CFT/FourPointModel.lean) are then fixed by symmetry and their collision behavior.

### When do two spin theories agree?

Three-state Potts theory gives a useful test case. Suppose two hierarchies agree through two spins and have the same normalized three-point coupling. With [unitary local charts](StatMech/CFT/Atlas.lean), the dilation law and the specified convergent [pair expansions](StatMech/CFT/Fusion.lean#L39-L68), [`correlations_unique_of_fusion`](StatMech/CFT/Fusion.lean#L84-L97) proves agreement at every order on separated configurations.

The proof cancels a whole family of [descendants](StatMech/CFT/Descendants.lean) and uses [polarization](StatMech/Analysis/Coefficients.lean) to separate the remaining factors. On a [generic complex line](StatMech/Analysis/GenericLine.lean), the resulting collision bounds force a first difference to vanish. [Spin reconstruction](StatMech/CFT/SpinReconstruction.lean#L84-L107) starts with limits of finite clock-spin expectations. Given the analytic forms at three and four points and fusion data for higher neutral words, it proves agreement of all separated moments. Constructing those inputs for the critical lattice remains open in Lean.

Why are there six candidate weights? A [level-six null relation](StatMech/CFT/SpinNull.lean) constrains spin insertions between primary states. Given Ward transfer and the ten-label unitary classification, [three more endpoint tests](docs/four-spin.md#which-channels-survive-a-spin-insertion) narrow the allowed transitions in the spin-generated space.

A separate [spectrum theorem](StatMech/CFT/Multiplicity.lean#L286-L323) derives the twelve primary lines within a given list of candidate weights. Its inputs include a radial spin space, a rule for inserting another spin, analytic triple charts, and a dictionary relating pair projections to the braid matrices. The [color calculation](StatMech/CFT/NeutralCharge.lean) tracks how the three color characters act.

## Get started

Install [Elan](https://github.com/leanprover/elan), Git, Bash and ripgrep. The toolchain and mathlib revision are pinned.

```sh
git clone https://github.com/PeaBrane/statmech-lean.git
cd statmech-lean
lake exe cache get
./check.sh
```

Here is a first proof. In a compatible coloring, an open bond forces equal colors at its ends.

```lean
import StatMech

open StatMech

example {V E : Type} (G : Network V E) (A : Finset E)
    (σ : V → Bool) (h : G.Compatible A σ) (e : E) (he : e ∈ A) :
    σ (G.src e) = σ (G.dst e) :=
  G.eq_of_compatible A h (G.edge_linked A he)
```

Try [Examples.lean](Examples.lean) next. It includes a disconnected configuration whose total charge is zero, a four-point counting trap and a discontinuous value at a puncture.

## Contribute

**Contributions are welcome.** You can start with a small example, a clearer statement of a convention, or a proof about a model you care about. New areas of mathematical physics are welcome too.

1. Open an issue for a larger proposal. Include the mathematical statement, a reference when available, and a small case where the definitions matter.
2. Keep model-independent lemmas in a reusable module. State physical inputs explicitly and give new public declarations a short mathematical description.
3. Import the module in [StatMech.lean](StatMech.lean), list the theorem in [Axioms.lean](Axioms.lean), and add an example that would catch a mistake.
4. Run `./check.sh` and open a pull request. The script builds the library, runs the examples and checks for admissions and nonstandard axiom dependencies. Use `./check.sh --fresh` for an additional Lean kernel replay.

Created by Yan Ru Pei with AI-assisted proof development. Built on [mathlib](https://github.com/leanprover-community/mathlib4). Distributed under the [Apache License 2.0](LICENSE).
