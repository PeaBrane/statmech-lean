# StatMech in Lean

Lean 4 proofs for spin systems and random clusters, by Yan Ru Pei.

Start with [four spins on two sites](Examples.lean). A single cluster satisfies
both possible opposite-charge pairings. Its contribution to the three-state
spin average is one. [The general theorem](StatMech/Potts/LowPoints.lean) works
on any finite network, including loops, repeated edges and isolated vertices.

The finite Potts and FK identities are proved directly. The three-state CFT
application is a conditional uniqueness criterion. See [its precise scope](#where-the-cft-argument-stops).

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan), Git, ripgrep and Bash.
The toolchain file pins Lean 4.36.0 and the Lake manifest pins mathlib
and its dependencies. From a terminal with Elan on your PATH, run

```sh
git clone https://github.com/PeaBrane/statmech-lean.git
cd statmech-lean
lake exe cache get
./check.sh
```

Use `./check.sh --fresh` to add a full replay.

The script builds the library, runs [examples](Examples.lean), scans for
admissions and checks the [axiom reports](Axioms.lean). The optional fresh replay
also rechecks the imported declarations in an empty Lean kernel environment.
It takes several minutes. After adding a named theorem, add it to the axiom file.
For a quick file check use `lake env lean StatMech/Potts/LowPoints.lean` after
building its imports. Use `lake build StatMech.Potts.LowPoints` after changing a dependency.

## Reusable interfaces

| Module | Main declarations and use |
| --- | --- |
| [Finite.Weight](StatMech/Finite/Weight.lean) | `Weight` stores nonnegative masses with positive total. Use `Weight.expect` for observables in a real module and `marginal_transfer` to compare two laws. |
| [Finite.Bonds](StatMech/Finite/Bonds.lean) | `Network` records edge endpoints. `block` maps every vertex, including isolated ones, to its component. `colorEquiv` and `count_compatible` identify all compatible assignments. |
| [Potts.Coupling](StatMech/Potts/Coupling.lean) | `sum_bonds`, `sum_spins`, `partition`, `edwards_sokal` prove the two marginals, partition identity and transfer for any observable. |
| [Potts.TwoPoint](StatMech/Potts/TwoPoint.lean) | `Network.spin_pair` proves the normalized spin-agreement formula. |
| [Potts.Charges](StatMech/Potts/Charges.lean) | `multipoint` computes arbitrary primitive-character words, allowing repeated marks. `nonneutral_vanishes` proves a global selection rule. |
| [Potts.LowPoints](StatMech/Potts/LowPoints.lean) | `potts3_four` and `potts4_xyz` specialize to a four-spin pairing union and a three-site connectivity. |
| [Analysis.NormGrowth](StatMech/Analysis/NormGrowth.lean) | Two sufficient conditions for a scalar profile to have nonnegative growth exponent. One uses open charts and local vector-valued holomorphic lifts. The other uses circle sub-means. |
| [Analysis.Punctured](StatMech/Analysis/Punctured.lean) | `punctured_exponent_nonneg` allows a finite set of bounded singularities. Local holomorphic vector norms give scalar supports by Hahn–Banach. |
| [CFT.ThreeState](StatMech/CFT/ThreeState.lean) | `cost_identity`, `weight_bound`, `first_appearance`, `no_vacuum_difference` and `hierarchy_unique` give the conditional affine-line argument. |

All declarations are in `StatMech` or its subnamespaces. Import `StatMech` for
the full suite or a single module for just its dependencies.

## Conventions

Edges are indexed separately from vertices. Loops and parallel edges are permitted.
A bond configuration is a finite set of open edges. No boundary identifications
are imposed. With nonnegative activity v(e), the weight at an equal-spin edge
is 1 + v(e), and at an unequal edge it is 1. The corresponding bond weight is
q to the number of clusters times the product of open-edge activities.
One may set v(e) = exp(β J(e)) − 1 for ferromagnetic interactions.
The FK law accepts any positive real q. Coupling to spins uses the cardinality
of a finite nonempty color set. The Fourier identities take a finite commutative
ring of colors with a primitive additive character.

For q = 3 the charges (+,+,−,−) select the **union** of the two opposite-charge
pairings. All four sites connected contribute once. At q = 4 the three different
nontrivial signs on the Klein group select exactly the all-connected event.
These statements are finite-volume identities, before any scaling limit.

## Where the CFT argument stops

For a word of n charges, a pair costs 4 for equal signs at first appearance,
8 after cancellation of the leading spin channel, and −2 for opposite signs.
These numbers use units of 1/15. `LineWitness s t b` requires a positive value
somewhere and an upper growth bound with exponent b − cost/15. Three routes
are available for the normalized profile.

- Away from a finite set, the profile is locally the Euclidean norm of a
  holomorphic vector. It is nonnegative, bounded near each excluded point
  and positive at some regular point. No value at a collision needs to be a limit.
- The scalar profile satisfies the circle sub-mean inequality everywhere,
  with integrable restrictions to circles.
- The profile is continuous and descends from holomorphic vectors in open
  charts covering all points, including the collisions.

The first route uses a barrier. If the exponent d were negative, we could
choose a natural number m with 1 + md < 0. Multiplying the m-th power
of the profile by the distance to one puncture gives a new profile
that vanishes continuously there and still decays. Repeat for each puncture.

This proves the cutoff n ≤ 10 under the stated first-appearance hypotheses and
rules out a vacuum difference at n > 2 given its line witness. The induction
compares two hierarchies with common data through degree two. At each later
degree k, the caller must derive a witness from equality at k − 1 and
disagreement at k. The theorem does not build the lattice
scaling limit, the Virasoro blocks, the channel cancellation, the line witnesses
or the identification with the D₄ theory. Those are explicit mathematical
obligations. There are no admissions standing in for them.

Proof development used AI assistance. The finite coupling follows the classical
Edwards–Sokal construction. See [Duminil-Copin's lectures, §1.2.2](https://www.unige.ch/~duminil/publi/2017PIMS.pdf)
and [the three-state lattice paper](https://peabrane.github.io/post/potts-three-state-cft/)
for mathematical background.

## License

[Apache License 2.0](LICENSE).
