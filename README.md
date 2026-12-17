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
| Disordered systems | [Exact four-cycle Ising calculation](StatMech/Ising/FourCycle.lean) · [Nishimori comparisons](StatMech/Ising/Nishimori.lean) |
| Complex analysis | [Growth and the maximum principle](StatMech/Analysis/NormGrowth.lean) · [Bounded singularities](StatMech/Analysis/Punctured.lean) · [Signed orders](StatMech/Analysis/Divisor.lean) |
| Two-dimensional conformal field theory | [Three-state degree bounds](StatMech/CFT/ThreeState.lean) · [Correlation uniqueness](StatMech/CFT/Correlations.lean) |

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

[Theorem 2, equations (2) and (3)](https://peabrane.github.io/files/papers/25026035.pdf#page=2) of *Failure of Nishimori domination for cut energies in the fair ±J Ising model* is [`FourCycle.checkerboard_cut`](StatMech/Ising/FourCycle.lean#L134-L159). It derives both exact, strictly positive differences from the Gibbs experiment for every $\beta>0$.

[Theorem 1, equations (1) and (2)](https://peabrane.github.io/files/papers/25042583.pdf#page=2) of *Exponential and extremal Nishimori comparisons for binary Ising disorder* is [`Tilt.nishimori_comparisons`](StatMech/Ising/Nishimori.lean#L46-L93). The [comparison predicate](StatMech/Ising/Tilt.lean#L27-L34) spells out the direction, equality at tilt one and exact strictness criteria. The result concerns simultaneous satisfaction and joint exponential tests. The four-cycle example shows why the choice of test matters.

### An application with open inputs
 For three-state Potts correlations, one criterion gives a ten-spin cutoff under stated growth and weight bounds. A second, [`ThreeState.correlations_unique`](StatMech/CFT/Correlations.lean#L126), compares complex correlation functions at all separated configurations. It constructs a [generic line](StatMech/Analysis/GenericLine.lean), clears the fractional pair powers and rules out a first difference.

The latter result needs matching data through two spins and an implication from agreement at lower orders to local holomorphic factorization, pair estimates and growth at infinity. Deriving these inputs for the lattice scaling limit and identifying the full CFT are still open formalization tasks.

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
