![Blue and silver lattice spins turning into a vortex with a vivid pink core](docs/spin-vortex.png)

# StatMech

**A mathematical physics library for Lean 4.**

[Get started](#get-started) · [Explore the library](#explore-the-library) · [Checked results](#checked-results) · [Theorem index](docs/theorems.md) · [Contribute](#contribute)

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
| Independent random variables | [Finite product laws and coordinate comparison](StatMech/Finite/Product.lean) · [Indicator count bounds](StatMech/Probability/Trials.lean) · [McDiarmid's inequality](StatMech/Probability/BoundedDifferences.lean) · [Bond activation](StatMech/Probability/Activation.lean) |
| Graphs and random clusters | [Bond configurations and connected components](StatMech/Finite/Bonds.lean) · [Edwards–Sokal coupling](StatMech/Potts/Coupling.lean) |
| Random forests | [Forests of a multigraph](StatMech/Finite/Forest/Basic.lean) · [Effective conductance](StatMech/Finite/Conductance.lean) · [Arboreal gas bound](StatMech/Finite/ArborealGas.lean) |
| Correlation inequalities | [FK positive association and stochastic monotonicity](StatMech/Potts/Association.lean) · [Character correlations at all orders](StatMech/Potts/Correlation.lean) |
| Critical FK estimates | [Fixed-ratio annuli](StatMech/Analysis/Annuli.lean) · [One-arm transfer](StatMech/FK/OneArm.lean) · [Reflection estimates](StatMech/FK/Reflection.lean) · [Tile diagrams](StatMech/FK/Tiles/MixedDifference.lean) · [Separation inequality for q < 2](StatMech/FK/Separation.lean) · [Continuity for q < 2, d ≥ 3](StatMech/FK/Continuity/Critical.lean) · [Gluing for q ≥ 1](StatMech/FK/Gluing/Bound.lean) |
| Infinite-volume states | [Resampling and DLR existence](StatMech/Gibbs/Existence.lean) · [Borel conditional laws](StatMech/Gibbs/Events.lean) · [Ising and Potts interactions](StatMech/Gibbs/Lattice.lean) |
| Spin correlations | [Two points](StatMech/Potts/TwoPoint.lean) · [Character averages](StatMech/Potts/Charges.lean) · [Three- and four-state examples](StatMech/Potts/LowPoints.lean) |
| Disordered systems | [One sample of the Edwards–Anderson model](StatMech/SpinGlass/Main.lean) · [Random signs and weighted forests](StatMech/Finite/Forest.lean) · [Strips with stiff columns](StatMech/Ising/StiffColumns.lean) · [Exact four-cycle Ising calculation](StatMech/Ising/FourCycle.lean) · [Nishimori comparisons](StatMech/Ising/Nishimori.lean) · [Bond interpolation](StatMech/Ising/Interpolation.lean) |
| Long-range percolation | [Kernel and critical point](StatMech/Percolation/LongRange/Model.lean) · [Finite network bridge](StatMech/Percolation/Network.lean) · [Critical clusters](StatMech/Percolation/LongRange/Clusters.lean) · [One-dimensional site-bond ordering](StatMech/Percolation/SiteBond.lean) · [Excess per vertex on the line](StatMech/Percolation/Excess.lean) · [Critical density of inverse-square percolation](StatMech/Percolation/CriticalDensity.lean) · [Criterion for a discontinuous transition](StatMech/Percolation/JumpCriterion.lean) · [Continuity for heavier kernels](StatMech/Percolation/HeavierKernels.lean) · [Two large clusters](StatMech/Percolation/PowersOfTwo/TwoClusters.lean) · [Isoperimetry on the cube](StatMech/Percolation/PowersOfTwo/Cube.lean) · [Percolation from one good block](StatMech/Percolation/PowersOfTwo/Renormalization.lean) · [Continuity for couplings at the powers of two](StatMech/Percolation/PowersOfTwo/Main.lean) · [Random sites on the cube](StatMech/Percolation/SparseTail/CubeSites.lean) · [Continuity for a heavy tail on few distances](StatMech/Percolation/SparseTail/Main.lean) · [Continuity for irregular couplings](StatMech/Percolation/Irregular/General.lean) · [Couplings with sparse spikes](StatMech/Percolation/Irregular/SparseSpikes.lean) · [Minimal cuts and spanning trees of the lattice](StatMech/Percolation/CutCount.lean) · [Infinite cuts](StatMech/Percolation/InfiniteCuts.lean) |
| Disordered XY | [One-edge interpolation and independent disorder](StatMech/XY/Comparison.lean) · [Bond dilution](StatMech/XY/Dilution.lean) |
| Glauber dynamics | [Heat-bath chain and spectral gap](StatMech/Ising/GlauberGap/Basic.lean) · [A stronger coupling can speed it up](StatMech/Ising/GlauberGap.lean) |
| Ising phase transition | [3D critical magnetization](StatMech/RandomCurrent/Critical.lean) · [Lee–Yang zeros](StatMech/Ising/LeeYang.lean) · [Chain with couplings heavier than the inverse square](StatMech/Ising/Chain.lean) · [Switching](StatMech/RandomCurrent/Switching.lean) · [Periodic infrared bound](StatMech/RandomCurrent/TorusBound.lean) |
| Potts phase transition | [Discontinuity for d ≥ 100, q ≥ 3](StatMech/Potts/Cubic/Main.lean) · [Gaussian domination for vector spins](StatMech/Potts/Cubic/Domination/Gaussian.lean) · [Pressure and order on cubes](StatMech/Potts/Cubic/Volume.lean) |
| Boolean percolation | [Poisson failure comparison](StatMech/Percolation/Boolean/Failure.lean) · [Shared-bit counterexample](StatMech/Percolation/Boolean/SharedBits.lean) |
| Periodic negative-Riesz gases | [Palm law](StatMech/Riesz/Statement.lean) · [Log-concave tails](StatMech/Probability/LogConcaveTails.lean) · [Fourier intensity](StatMech/Probability/Fourier.lean) |
| Two replicas and blue clusters | [Blue bonds](StatMech/CMR/Blue.lean) · [Cluster conditioning](StatMech/CMR/Cluster.lean) · [Exactly two infinite clusters](StatMech/CMR/BlueInterval.lean) |
| Dependent percolation | [One-attempt coupling](StatMech/Percolation/OneAttempt.lean) · [Encounter counting](StatMech/Percolation/Encounter.lean) · [Uniqueness without invariance in one direction](StatMech/Percolation/HalfSpace/Uniqueness.lean) · [Mass transport](StatMech/Percolation/MassTransport.lean) |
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

**Critical Ising magnetization.** For the nearest-neighbor model on $\mathbb Z^3$, the [critical theorem](StatMech/RandomCurrent/Critical.lean) proves $m^+(\beta_c)=0$ and continuity at $\beta_c$. The [proof guide](docs/ising-continuity.md) connects the finite-box two-arm argument to Gaussian domination and describes the additional inputs for polynomial decay.

**Discontinuous Potts transition.** For the nearest-neighbor $q$-state model on $\mathbb Z^d$ with $d\geq 100$ and $q\geq 3$, the [discontinuity theorem](StatMech/Potts/Cubic/Main.lean) gives order at least $1/1000$ at the threshold, exponential decay of free connections there and a corner of the pressure. For $q\ge10^{20}$ the transition is discontinuous in [every dimension $d\ge3$](StatMech/Potts/Cubic/Sparse.lean#L32). The [proof guide](docs/potts-discontinuity.md) explains the finite-cube definitions and the steps.

**Finite models.** Both Edwards–Sokal marginals, partition equality and expectation transfer are proved. Clusterwise charge neutrality determines multipoint character averages, even with repeated marks. In the three-state four-point example the all-connected event contributes once.

**Random signs.** On any finite multigraph, give each coupling $K_e$ an independent fair sign. The average of the log partition function, normalized by $2^{-|V|}$, is at least [half the log of the forest polynomial](StatMech/Finite/Forest.lean#L137) at the edge weights $\sinh^2K_e$. The two sides are equal [exactly when no two cycles of nonzero couplings share an edge](StatMech/Finite/Forest/Equality.lean#L335).

**Random clusters.** On any finite network, increasing real observables are positively correlated for $q\geq 1$. Raising the edge activities and lowering $q$ within that range increases their expectations. Zero activities are allowed. [Character moments](StatMech/Potts/Correlation.lean) increase with the activities. The moment of a product of two character words is at least the product of the moments, even for overlapping sites. The key observation is that merging neutral clusters preserves neutrality.

**Infinite volume.** Every locally finite interaction of finite support terms on countably many sites with nonempty finite spins admits a Gibbs state. The library constructs the resampling kernels, proves consistency and takes a compact intersection of weakly closed constraints. Examples include the nearest-neighbor three-state model on the whole square lattice. When every finite set lies in a finite region with no crossing interactions, [`unique_dlr_of_closed`](StatMech/Gibbs/FiniteComponents.lean) also proves uniqueness. This includes interactions supported on finite components. General existence alone gives no convergence assertion for a chosen sequence of volumes.

### From papers to Lean

**Long-range percolation.** For independent bonds on $\mathbb Z^d$, $d\ge 2$, assume a nonnegative summable kernel invariant under signed coordinate permutations, positive on nearest neighbors, with $\liminf_n n^d T(n)=0$ for the tail outside the radius-$n$ cube. [`Kernel.main`](StatMech/Percolation/LongRange/Main.lean) proves a positive critical point, a finite supercritical parameter and $\theta(\beta_c)=0$. [`Kernel.critical_finite_clusters_ae`](StatMech/Percolation/LongRange/Clusters.lean) then rules out infinite clusters at every vertex simultaneously almost surely. The original [companion proof](https://github.com/PeaBrane/lr-continuity-lean/tree/89e39848c07382de6da96c9742d50f5f5d42fdf4) supplies the main theorem.

**Random clusters with $1\le q<2$.** [`rc_separation`](StatMech/FK/Separation.lean) is Theorem 1.2 of W. Wu and S. Yang, [*Continuity of the phase transition for the random-cluster model with 1 < q < 2*](https://arxiv.org/abs/2612.37386). Give the vertices of a finite graph nonnegative weights, and call a cluster large if its weight is at least $n>0$. Let $D$ be the event that two distinct large clusters meet $P$ and $M$, and $V$ the event that no large cluster meets $S$. Then $\mathbb P(D\cap V)\le\mathbb P(D)\,\mathbb P(V)^{t^2}$ with $t=(2-q)/500$. By their Lemma 2.1, [`rc_joined_ge`](StatMech/FK/Separation.lean), wiring a set $T$ increases the probability that $S$ and $T$ are joined at most by the factor $t^{-2}$. The theorem and its proof are theirs, and the module text says where the formal proof differs. For summable couplings on any vertex set, [`wiredTheta_le`](StatMech/FK/Separation/Volume.lean) deduces $t^2\,\theta^1\le\theta^0$ for the probabilities of an infinite cluster in the wired and the free measure, both defined through finite volumes. For nearest-neighbor couplings on $\mathbb Z^d$ this comparison is also due to Wu and Yang. Their main theorem is [`edgeTheta_critical`](StatMech/FK/Continuity/Nearest.lean): in dimension $d\ge3$ the wired measure has no infinite cluster at $p_c$, and $\theta^1$ is continuous there. [`wiredTheta_critical_eq_zero`](StatMech/FK/Continuity/Critical.lean) proves this for all translation-invariant couplings of finite range that connect $\mathbb Z^d$. The method is theirs, but the formal proof runs on finite tori, as the [proof guide](docs/theorems.md#random-clusters-with-cluster-weight-below-two) explains. In dimension two [`wiredTheta_critical_eq_zero_two`](StatMech/FK/Plane/Critical.lean) proves the same, without a reflection or rotation symmetry. This is the case of $\mathbb Z^2$ in the paper [*The critical random-cluster model on transitive graphs with cluster weight below two*](https://doi.org/10.5281/zenodo.25620835), and the [proof guide](docs/theorems.md#two-dimensions) gives the steps.

**Diluted spins.** [`Kernel.critical_unique_dlr_ae`](StatMech/Percolation/Gibbs.lean) combines these results. At the critical bond parameter, almost every configuration admits a unique Gibbs state for every locally finite finite-spin interaction whose terms stay inside the realized open components, at every thermal inverse temperature. Arbitrary signs are allowed. The support restriction applies to each realized configuration.

**Negative-Riesz gas.** For $0<a<1$, $N\ge2$ and $\beta>0$, [`uniform_particle_displacements`](StatMech/Riesz/Main.lean) gives the exact means, a second moment bound of $96/(a^2(1-a)\beta)$ for displacements, exponential tails and an exponential moment bound. [`fourier_intensity_lower`](StatMech/Riesz/Fourier.lean) deduces a uniform first-harmonic lower bound. Both statements concern the finite periodic Palm density with the image kernel. The [companion proof](https://github.com/PeaBrane/negative-riesz-lean/tree/360b82637451a521f5f6e202d9a015ca675f02a1) starts from that density. The labeled-ensemble reduction and infinite-volume Gibbs limit are outside this formalization.

**Disordered XY.** [`XY.independent_comparison`](StatMech/XY/Comparison.lean) compares the quenched response for independent, finitely supported nonnegative couplings to its value at $-\tfrac12\log\mathbb E e^{-2K_e}$ on each edge. [`XY.dilution_comparison`](StatMech/XY/Dilution.lean) compares densities $0\le p\le q\le1$ with $q>0$ by reducing the coupling at density $q$. Both proofs assume the derivative identities, the two Ginibre covariance signs and the bound on the bond mean in `XY.Response`. Deriving these inputs from the XY spin integrals is a separate step.

[Theorem 2, equations (2) and (3)](https://peabrane.github.io/files/papers/25026035.pdf#page=2) of *Failure of Nishimori domination for cut energies in the fair ±J Ising model* is [`FourCycle.checkerboard_cut`](StatMech/Ising/FourCycle.lean#L134-L159). It derives both exact, strictly positive differences from the Gibbs experiment for every $\beta>0$. [Proposition 3](StatMech/Ising/NestedCuts.lean#L137-L164) gives nested cuts for which the comparison holds on every upper orthant and reverses on a union of two of them.

[Theorem 1, equations (1) and (2)](https://peabrane.github.io/files/papers/25042583.pdf#page=2) of *Exponential and extremal Nishimori comparisons for binary Ising disorder* is [`Tilt.nishimori_comparisons`](StatMech/Ising/Nishimori.lean#L46-L93). The [comparison predicate](StatMech/Ising/Tilt.lean#L27-L34) spells out the direction, equality at tilt one and exact strictness criteria. The result concerns simultaneous satisfaction and joint exponential tests. The four-cycle example shows why the choice of test matters.

**Nishimori cut comparisons.** [Theorem 2](StatMech/Ising/CutComparison.lean) treats simultaneous maximal absolute energies and products of cosh ratios on edge-disjoint cuts. [Flipping a shore](StatMech/Ising/CutFlip.lean) averages the two orientations exactly and allows overlapping shores. With unit couplings and at most three edges per cut, [every upper orthant](StatMech/Ising/CutOrthant.lean) reduces to an alignment event or the empty event.

[Lemmas 2 and 3](https://peabrane.github.io/files/papers/24455534.pdf#page=2) of *Blue-Cluster Density Imbalance Characterizes Overlap Order in the Edwards–Anderson Spin Glass* start with a graph split at a proposed cluster. [Closing the cut](StatMech/CMR/Cluster.lean#L114-L132) makes the exterior overlap a negative ratio of sums of squares. For a [singleton](StatMech/CMR/Root.lean#L88-L107), the bound has an explicit coefficient. Both statements allow several edges to meet the same exterior spin.

For the infinite-volume problem, [`Periodic.order`](StatMech/CMR/Comparison.lean#L164-L170) proves both directions of the order equivalence and a strict moment comparison. It takes a weak limit, finite-model identities, spatial averages and a local expansion with centered errors as inputs. For periodic tori with fair signs, [these data are constructed](StatMech/CMR/OrderImbalance.lean#L27) for the direction from overlap order to density imbalance, which gives [`order_imbalance`](StatMech/CMR/OrderImbalance.lean#L41) in every dimension at every finite positive inverse temperature. The converse still requires the local expansion on the tori.

### When are there exactly two infinite blue clusters?

For independent fair $\pm1$ couplings and $d\ge768$, [`Torus.PeriodicLimit.exactly_two_interval`](StatMech/CMR/BlueInterval.lean#L101-L106) gives exactly one infinite blue cluster of each overlap sign almost surely whenever $6/d\le\beta\le1/\sqrt{21d}$. Each vertex has [probability at least $1/6$](StatMech/CMR/BlueInterval.lean#L93-L97) of belonging to the infinite cluster of a specified sign. Lean constructs a periodic limit and proves the result for every such limit of the joint overlap and blue graph. At every positive inverse temperature, [uniqueness within a sign](StatMech/CMR/TwoClusters.lean#L48-L50) holds in every dimension.

The [proof guide](docs/theorems.md#blue-clusters-on-the-integer-lattice) separates the finite comparison, the passage to infinite volume and the counting argument. These results concern percolation. The density imbalance and overlap-order comparison above has separate hypotheses.

### What does one spin-glass sample determine?

[*A unique stationary law for the couplings and one spin sample in the Edwards–Anderson model*](https://doi.org/10.5281/zenodo.25126003) proves uniqueness and spatial concentration for a single sample. Both are checked here at every finite temperature. With Gaussian couplings on $\mathbb Z^d$, [`existsUnique_stationary`](StatMech/SpinGlass/Main.lean#L158) gives exactly one translation-invariant joint law of the couplings and one spin configuration. [`spatial_concentration`](StatMech/SpinGlass/Main.lean#L174) bounds the error of a spatial average by $C/\sqrt L$ for the worst boundary condition. Neither decides whether the Gibbs measure at fixed couplings is unique, or whether two replicas show spin-glass order. The paper's zero-temperature, spin-flip and almost-sure statements are not formalized.

### Which FK estimates are conditional?

Three separate pieces of [OpenAI 223a](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/Square-lattice-FK-interfaces-and-nested-loops-for-1-leq-q-lt-4-September-23-2026/paper.pdf) are available through `StatMech.FK`.

- In §§16.1 and 16.3, [`one_arm_exponent`](StatMech/FK/OneArm.lean) takes weak convergence, open and closed rim comparisons, continuum power bounds and quasi-multiplicativity as hypotheses. It derives the lattice exponent without assuming a uniform rate of convergence across radius ratios. For square-bond percolation the continuum input is $5/48$. [`arm_exponent`](StatMech/FK/Arms.lean) also works directly with logarithmic envelopes.
- In §9.3, [`ReflectionBound`](StatMech/FK/Reflection.lean) records the split multiplicities and the cost bound for each terminal diagram. Given such a tree and the inequalities (3.6) and (3.8), the proof derives (9.7) and an explicit power saving. With just two s-marks, the scalar inequalities allow zero saving. The formalization leaves the geometric construction of the tree and the third mark's charge as inputs.
- The estimate of §9.3 for a mixed difference is derived in [a separate note](https://doi.org/10.5281/zenodo.25583534) from other statements of the paper, which the note does not prove. [`StatMech.Tiles`](StatMech/FK/Tiles/Defs.lean) defines its diagrams on a finite torus. For them [`stencil_le_of_geometry`](StatMech/FK/Tiles/MixedDifference.lean) derives the power saving $n^{-2-c_0/4}$ from the same statements, taken on the torus. They are [visible hypotheses](StatMech/FK/Tiles/Inputs.lean) and are not proved here: the scheme of reflections and extractions with its extraction estimate, the near independence of the local factors, the moments for large strands, the means of single marks and distant points, the baselines, and the inequalities (3.4), (3.6) and (3.8). The steps between them are proved. In the [mixed difference](StatMech/FK/Tiles/Paths.lean) all but eight terms cancel, and in these the strings before the marked step are complete. A path may be [moved across a tile](StatMech/FK/Tiles/Move.lean). At an axis cut there is a [Cauchy–Schwarz inequality](StatMech/FK/Tiles/Cut.lean) with mirror images, and [reflections](StatMech/FK/Tiles/JoinRegular.lean) keep the strings at the marks complete. The [bound for one diagram](StatMech/FK/Tiles/Leaf.lean) counts its loops and gives each small arc its [exact weight](StatMech/FK/Tiles/Weights.lean). [`le_value_join_reflect`](StatMech/FK/Tiles/Cut.lean) shows why differences are needed: for the function itself, the diagram made of one half and its mirror image is at least the square of the function's lower bound.

The [tile diagram proof guide](docs/tile-diagrams.md) follows the two extraction counts on one tree, the finite-slit comparison and the winding correction. [TreeSample](StatMech/FK/Tiles/TreeSample.lean) fixes all reflected sums on one subsequence of tori at fixed mesh. [LeafThreshold](StatMech/FK/Tiles/LeafThreshold.lean) gives a common power saving for the resulting samples. The remaining tasks include constructing the physical family uniformly, proving its local and angular estimates and identifying its plane normalization.

### What can a half-turn see?

A full loop around a collision gives the same phase to weights $0$ and $3$. Exchanging the points once distinguishes them. The [four-spin guide](docs/four-spin.md) follows six explicit functions from their leading powers through [both exchanges](StatMech/CFT/UnitaryCrossing.lean). One normalization makes the crossing matrix a unitary reflection involving the golden ratio. The [three scalar pairings](StatMech/CFT/FourPointModel.lean) are then fixed by symmetry and their collision behavior.

### How does a thermal field emerge from spins?

In the three-state Potts model, [reflection across a lattice row](StatMech/Potts/RowReflection.lean) gives a positive form on spin words. Given the point-spin limits and covariance, Lean [constructs the reflected Hilbert space](StatMech/CFT/Reflection/Hilbert.lean#L22-L28) and its three orthogonal charge sectors. [`ArmInput.radial`](StatMech/CFT/SpinRadial.lean) constructs positive radial contractions and spectral cutoffs on the entire space, with a unit origin spin of dimension $2/15$ in each charged sector. Under [finite geometric estimates](StatMech/CFT/SpinCharged.lean), each of those spins spans the lowest energy line in its sector. The gap gives a power bound for fusion of two spins of equal charge.

[Summing both charge orientations](StatMech/Potts/PairLower/Symmetric.lean#L143) expresses a centered four-spin observable exactly as a gain in FK connectivity after wiring the spectators. The [reflected lower estimate](StatMech/CFT/PairLower.lean#L55) uses that gain without subtracting a four-arm error. With the [upper mixing and lower wiring estimates](docs/potts-sphere.md#3-reflection-and-radial-dilation), [`ArmInput.thermal_line`](StatMech/CFT/Reflection/Thermal.lean) constructs the disk action and proves that the centered pair space has a unique thermal line at dimension $4/5$. It also gives the positive amplitude, spin zero and norm convergence for separated pair shapes. Given compatible contour and Ward data, [`ArmInput.stress_charge`](StatMech/CFT/SpinStress.lean) uses that scalar to force central charge $4/5$.

### When do two spin theories agree?

The [three-state Potts guide](docs/potts-sphere.md) follows [Pei's sphere theorem](https://peabrane.github.io/post/potts-three-state-cft/) from the point-spin inputs of §2 through the comparison in §12. Lean proves the free square-box limit at fixed mesh. Given the continuum point limits, neutral-pair estimate, common path frames and separate scalar expansions, [the comparison](StatMech/CFT/SphereIdentification.lean) matches both reference triples and every separated spin moment. With normalized probes, generated Virasoro modules and Ward identities, [the product theorem](StatMech/CFT/SphereWard.lean) extends the match to every finite-energy grade. The construction of these inputs for the critical model remains incomplete.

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

For a focused build, use the same module name in Lean and Lake. For example,
`import StatMech.XY` corresponds to `lake build StatMech.XY`. The subject roots are
`Finite`, `Gibbs`, `Ising`, `RandomCurrent`, `Potts`, `FK`, `CMR`, `Analysis`, `CFT`, `Percolation`, `Riesz` and `XY`.
`StatMech.Potts` covers finite models. The scaling interface is available through
`StatMech.Potts.Exhaustion` and `StatMech.CFT`. Import individual
[probability modules](StatMech/Probability) for model-independent estimates.
The optional `StatMech.Percolation.Gibbs` application imports both the cluster and Gibbs results.
The two imported paper proofs keep their `Peapods.LongRange` and
`Peapods.NegativeRiesz` declaration namespaces. See the [source notes](OAI/README.md)
for the shared upstream dependencies.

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

The [upstream and derivation ledger](docs/upstream-ledger.md) tracks external Lean repos to consult and records where StatMech has incorporated their work.

1. Open an issue for a larger proposal. Include the mathematical statement, a reference when available, and a small case where the definitions matter.
2. Keep model-independent lemmas in a reusable module. State physical inputs explicitly and give new public declarations a short mathematical description.
3. Import the module through its subject root and add an example that would catch a mistake. [Axioms.lean](Axioms.lean) checks imported declarations and flags missing source modules automatically.
4. Run `./check.sh` and open a pull request. The script builds the library, runs the examples and checks for admissions and nonstandard axiom dependencies. Use `./check.sh --fresh` for an additional Lean kernel replay.

Created by Yan Ru Pei with AI-assisted proof development. Built on [mathlib](https://github.com/leanprover-community/mathlib4). Distributed under the [Apache License 2.0](LICENSE).
