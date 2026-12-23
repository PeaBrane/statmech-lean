# Lean upstream and derivation ledger

Scouted 19 December 2026. This is a map of sources to check before building
new statistical-mechanics infrastructure. Links pin the versions inspected
where possible. Coverage comes from public declarations, scope notes, and
manifests. A use proposed here is a candidate until a focused build checks it
on the StatMech toolchain.

## Code already used in StatMech

| Source | How StatMech uses it | Local record |
| --- | --- | --- |
| Mathlib | Lake dependency pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. | [Lake configuration](../lakefile.toml) |
| OpenAI Math | Selected critical-percolation and KLS modules adapted from `4eaee875` to Lean 4.36. | [Port provenance and scope](../OAI/README.md) |
| Long-range percolation companion proof | Integrated from `lr-continuity-lean` at `89e3984`, retaining the `Peapods.LongRange` namespace. | [Main theorem](../StatMech/Percolation/LongRange/Main.lean) |
| Negative-Riesz companion proof | Integrated from `negative-riesz-lean` at `360b826`, retaining the `Peapods.NegativeRiesz` namespace. | [Main theorem](../StatMech/Riesz/Main.lean) |

When a scouted theorem is used, add its upstream revision, declaration, and local proof link here.

## Ising, random currents, and percolation

| Source | What to use it for | Lean at the inspected revision |
| --- | --- | --- |
| **OpenAI Math** | Already in use for selected cubic-percolation and KLS modules. For further work, check the scope note for the exact result. Family 213 covers critical percolation and family 218 supplies a finite-graph buffered Ising likelihood comparison. The latter is a concrete candidate for boundary comparison estimates. [Local provenance](../OAI/README.md) · [Family 213](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/213.md) · [Family 218](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/218.md) | 4.34.1 upstream, with selected local ports on 4.36.0 |
| **ATLAS** | Compare its finite-multigraph switching theorem with the local occupied-support proof. ATLAS uses labeled edge copies and a connectivity indicator. Its separate weighted splitting theorem uses an odd-multiplicity path. Start by aligning source sets, the event, and the weight before trying to reuse either statement. [Multigraph theorem](https://github.com/Deicyde/atlas-lean/blob/6d86aab7c69a0732e0ad29311296212110873806/PhyslibExt/CondensedMatter/IsingModel/Sharpness/Switching.lean#L387-L401) · [Weighted theorem](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/PhyslibExt/CondensedMatter/IsingModel/TwoReplicaWeighted.lean#L107-L136) | 4.36.0, same Mathlib commit as StatMech, with additional CSLib and Physlib dependencies |
| **Leder's bond percolation** | Reference for additive gluing, critical bond percolation on `ℤᵈ`, and the separate planar RSW argument. The long-range percolation paper already cites the gluing comparison. The scope and audit are particularly useful when matching a finite-graph lemma. [Pinned project and audit](https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation) | 4.32.0 |
| **Zhuang's planar random-cluster continuity** | Proof of the critical point $\sqrt q/(1+\sqrt q)$ for real $q\ge1$, and of continuity with uniform box crossings for $1\le q\le4$. We built it at the pinned commit and checked there that it implies [`FreeCrossings`](../StatMech/Potts/FreeCrossings.lean), which this library assumes, and $\beta_c=\log(1+\sqrt q)$ for [`Cubic.threshold`](../StatMech/Potts/Cubic/Defs.lean) in dimension two. The proof has about 315,000 lines, plus 80,000 of vendored topology, and is not a dependency. [Pinned project](https://github.com/zijie123123/PottsContinuity-lean/tree/f458b1980a1a41ef5d7febc670fd16bdaadb48bf) | 4.35.0-rc3 |
| **Bou-Rabee's Kozma–Nitzan and site percolation formalization** | Candidate source for finite connection inequalities, independent-hyperedge gluing, and the exploration proof for site percolation in dimensions at least three. Start with `hyperedgeGluing` and compare the boundary event and independence assumptions with the model in use. [Theorem map](https://github.com/nitromannitol/percolation-after-anthropic/blob/d1d539ec0fa3ccd4b288ae0d79d0c655837470d7/README.md#the-main-theorems-in-lean) | 4.32.0 |
| **phasetr/ising-model** | Reference for the Glimm–Jaffe development, especially Simon–Lieb decay, high-temperature expansions, cluster expansion, and infinite-volume correlations. Its finite-spin and Gibbs definitions are worth comparing before recasting a proof. Check reuse terms for any selected file. [Scope and theorem index](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/README.md#formalization-status) | 4.29.0 |
| **Square-lattice site percolation bounds** | Reference for how finite rational crossing certificates connect to an infinite-volume threshold, with a small Mathlib-only statement file and separate proof. Useful for certificate design and site-model definitions. Check reuse terms for any selected file. [Statement and audit](https://github.com/dsnsgithub/percolation-lean/blob/7934673fdbbd13e39759fefd0dd9d856df0b5efe/README.md#auditing-the-proof) | 4.36.0, same Mathlib commit as StatMech |

## Probability, scaling limits, and field theory

| Source | What to use it for | Lean at the inspected revision |
| --- | --- | --- |
| **Lattice-Probability** | First place to look for reusable lattice infrastructure. It collects walk and Green-function estimates, electrical-network variational principles, planar topology, percolation, and GFF tools. The network conductance and killed Green-function API is a useful comparison for the infrared bound and arboreal gas. Its companion percolation-cluster project shows how large-scale regularity is assembled. [Library map](https://github.com/nitromannitol/Lattice-Probability/blob/22677ece398a7f064de9d76424a64e118ff97f79/README.md#what-the-library-contains) · [Percolation-cluster homogenization](https://github.com/nitromannitol/Percolation-Cluster-Homogenization/tree/8ca9642993d5c973521dd67bd441cf3bbee00f1f) | 4.35.0-rc2 for Lattice-Probability |
| **GibbsMeasure** | Compare Georgii-style specifications, consistency, and conditional kernels with the finite-valued resampling and DLR interfaces in StatMech. Start with the specification type and its consistency law. The upstream README describes construction and uniqueness as project goals. [Specification](https://github.com/YaelDillies/gibbs-measure/blob/8543dfaa222304a9e7f33601a587ccb46da225bc/GibbsMeasure/Specification.lean) · [Scope](https://github.com/YaelDillies/gibbs-measure/blob/8543dfaa222304a9e7f33601a587ccb46da225bc/README.md#content) | 4.37.0-rc1 |
| **Brownian motion and OpenAI SLE** | For continuum-process inputs, use Degenne and collaborators' Gaussian extension and path-regularity work as a starting point and look for migrated lemmas in Mathlib. OpenAI's chordal SLE Brownian generators are a separate analytic entry point for interface observables. Check the lattice-to-continuum step in the paper independently. [Brownian motion roadmap](https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/README.md) · [SLE generators](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Probability/SLE/BrownianGenerators.lean) | 4.36.0-rc2 and 4.34.1, respectively |
| **OSforGFF and Phi4** | Reference for how a constructive field proof organizes reflection positivity, Gaussian laws, and continuum limits. OSforGFF is the free-field example. Phi4 is useful as a blueprint with explicit analytic inputs. For Potts, use these as proof-organization references when translating a finite reflection inequality into a continuum positivity statement. [OSforGFF](https://github.com/mrdouglasny/OSforGFF/tree/fef84a82937dfd2bb7f672108a72da329d3ef0fd) · [Phi4](https://github.com/xiyin137/Phi4/tree/6d4ae2cb60646cb195a0e00a346567624cbb6482) | 4.33.0-rc1 and 4.28.0, respectively |

## Tensors and quantum information

| Source | What to use it for | Lean at the inspected revision |
| --- | --- | --- |
| **OpenAI Math, Euclidean tensor geometry** | Use the pinned finite-dimensional statement as a reference when matching the pricing lemmas behind tensor-crossing arguments. Its chart, convexity, and finite-dimension assumptions are worth aligning before reusing the result. [Family 379 scope](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md#euclidean-tensor-geometry) | 4.34.1 |
| **TNLean and QICLean** | TNLean supplies matrix product states, gauge equivalence, and parent Hamiltonians. QICLean supplies partial trace, channel, entropy, and operator tools. Compare them first for transfer-matrix or reduced-state calculations. TNLean actually requires QICLean at a fixed commit, making the two a practical example of cross-repository reuse. Their paper-gap notes are a useful model for recording exact statement differences. [TNLean proof map](https://github.com/LionSR/TNLean/blob/e489e675b2520700d3a10f6e9da2a002393590f0/README.md#what-is-formalized) · [Lake dependency](https://github.com/LionSR/TNLean/blob/e489e675b2520700d3a10f6e9da2a002393590f0/lakefile.toml#L38-L41) · [QICLean](https://github.com/LionSR/QICLean/tree/126599d8cadc4d6956d700011d321188772946dc) | 4.37.0-rc2 |
| **Physlib and QuantumInfo** | Check for shared physics definitions and operator inequalities before creating new APIs. Physlib's `QuantumInfo/ForMathlib/HayataGroup` contains ports of operator-inequality work from lean-quantum. Start there for trace inequalities that cut across the standalone quantum packages. [Physlib organization](https://github.com/leanprover-community/physlib/blob/77df206755b5bb3e631f2d59d7ad2127ff4a9881/README.md) · [Trace inequality ports](https://github.com/leanprover-community/physlib/tree/77df206755b5bb3e631f2d59d7ad2127ff4a9881/QuantumInfo/ForMathlib/HayataGroup) | 4.37.0 |

## Where to look first

- **Mathlib** is the existing dependency. Check the pinned graph, probability, and
  measure APIs before importing a downstream package for a general lemma.
  [StatMech's Lake configuration](../lakefile.toml) · [Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/)
- **Trough** maps papers and individual declarations in large libraries such as
  ATLAS and OpenAI Math. **Palomar** is useful for checking a specific theorem's
  statement and dependencies at the revision it reviewed. **Reservoir** helps
  discover packages and candidate toolchain versions. [Trough](https://trough.jackmccarthy.org/) · [Palomar](https://palomar-registry.org/) · [Reservoir](https://reservoir.lean-lang.org/)

## Choosing how to reuse a theorem

A direct import makes sense when two projects share a compatible Lean toolchain
and Mathlib revision, and the source theorem already applies to the types in
use. Two projects can share the same Mathlib pin while their definitions of a
finite network, source set, or Gibbs specification still require an equivalence
and a proof that it preserves the observable. Even the two 4.36.0 sources above
need that statement check.

For each concrete reuse, record the pinned declaration, the target statement,
and what the bridge preserves. A small import that checks the target on the
local toolchain gives evidence for adding a dependency. A focused port is useful
when the main argument transfers but the surrounding definitions differ.
Preserve the source revision and attribution for ports. Use proof architectures
as references when the useful part is the decomposition into lemmas and
hypotheses. [Lake package dependencies](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
