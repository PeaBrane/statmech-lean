# Three-state Potts from spins to sphere products

This guide follows Yan Ru Pei, [*The spin-generated conformal field theory of the critical three-state Potts model*](https://peabrane.github.io/post/potts-three-state-cft/), revised December 16, 2026. The target is Theorem 1.1. For the extension $W=L(4/5,0)\oplus L(4/5,3)$ the reference is the charge-conjugation sum $\bigoplus_M M\otimes M'$. The paper takes the mesh limit before extracting coefficients in disjoint disks.

**Lean constructs the reflected Hilbert space and its radial spectrum from the point-spin input.** The comparison with the reference theory remains conditional. The continuum path expansions and reference full field algebra still enter as hypotheses.

## Start with the comparison

Import `StatMech.CFT.SphereWard` and open `StatMech.ThreeState`.

| Result | What Lean derives |
| --- | --- |
| [`SquareBox.ArmInput.spin_identification`](../StatMech/CFT/SphereIdentification.lean) | The reference triple product is $b_+b_-=K^2$. A single reciprocal rescaling matches all ordered, separated spin moments. |
| [`SquareBox.ArmInput.square_to_reference`](../StatMech/CFT/SphereIdentification.lean) | One lower bound on the box radius as a function of mesh suffices for **all** orders, words and separated points. All three choices of cube root give the same moments. |
| [`SquareBox.ArmInput.sphere_identification`](../StatMech/CFT/SphereIdentification.lean) | The same spin probes recover equal norms and primary tensors of every arity. The signed primary coefficients agree. |
| [`GradeTransfer.sphere_products`](../StatMech/CFT/SphereWard.lean) | Three-point forms agree between all finite-energy vectors under the intertwining map. The grade-wise product tests are equivalent. |
| [`GradeTransfer.product_of_reference`](../StatMech/CFT/SphereWard.lean) | A reference output satisfying the tests gives a unique output on the spin side in the same grade. |
| [`SquareBox.ArmInput.product_support`](../StatMech/CFT/SphereIdentification.lean) | Given the Ward, symmetry and sewing data, the signed coefficients have the charge-resolved support of §13. |

## Proof and remaining hypotheses

### §2. Point spins and the neutral pair

[SquareBox](../StatMech/Potts/SquareBox.lean) uses a free square of integer radius $r$, mesh $1/(k+1)$ and FK activity $\sqrt{3}$. Each nearest-neighbor edge occurs once. The code fixes this parameter without proving criticality. [VolumeLimit](../StatMech/Potts/VolumeLimit.lean) proves convergence at fixed mesh by monotonicity under network extension. [UnitPair](../StatMech/Potts/UnitPair.lean) fixes the positive normalization making the unit-distance pair exactly one at every mesh.

[ArmInput](../StatMech/Potts/ArmNormalization.lean) represents the point-spin input cited in §2. It takes a positive arm scale $\pi$, raw convergence along moving lattice approximations, Möbius covariance and positive unit pair and triple amplitudes. It derives continuity, the equivalence of the two normalizations and $K=C_3/C_2^{3/2}$. The input does not derive $\pi$ from an infinite FK law or prove the cited loop and point convergence theorems.

[NeutralPair](../StatMech/Potts/NeutralPair.lean) proves the finite FK covariance decomposition, the nonnegative sign and the two spectator connections forced by the remainder. [PairMixing](../StatMech/CFT/PairMixing.lean) passes bounds on the separate increments and remainder to the upper estimate of Proposition 2.1. The [dyadic sum](../StatMech/Analysis/DyadicMixing.lean) is uniform in the number of scales. The separated and overlapping arm estimates and the normalization bound remain inputs. [VacuumPair](../StatMech/CFT/VacuumPair.lean) turns the real upper estimate into the vacuum coefficient.

#### A finite identity for the reflected lower bound

Let $A$ be connection of the inner pair, $J$ connection of the two spectators and $A'$ connection of the pair after wiring the spectators together. For opposite spectator charges, write $C_+,C_-$ for the two orientations of the centered FK observable. With spin normalization $m$, [`centeredFK_add_eq`](../StatMech/Potts/PairLower/Symmetric.lean#L143) gives

$$
C_+ + C_- = m^4 (1 + 2\,\mathbb P(J))
  \bigl(\mathbb P_{\rm wired}(A') - \mathbb P(A)\bigr).
$$

This is an identity on a finite mesh. The extra connections in $A'\setminus A$ contribute to exactly one of the two remainders. The factor $1+2\mathbb P(J)$ comes from the [change of FK weights](../StatMech/Potts/WiringTilt.lean) when the two vertices are identified.

For the quantitative lower bound, [stopped exploration](../StatMech/Potts/StoppedCovariance.lean) retains the covariance contributed by successful histories. A [boosting coupling](../StatMech/Potts/Boosting.lean) gives a gain on histories where the two marked sites attach separately. [`centeredFK_add_lower`](../StatMech/Potts/PairLower.lean#L65) retains the full gain. The single-orientation estimate [`centeredFK_lower`](../StatMech/Potts/PairLower.lean#L36) deducts an error for disjoint attachments.

The reflected witness uses the inner pair at $\pm r/2$ and the spectators at $\pm 2$. The [mesh argument](../StatMech/CFT/PairLower.lean) first fixes the separation ratio $r$ and then takes $r\downarrow0$. Comparing a single bare pair at two scales gives the [one-arm ratio](../StatMech/CFT/PairLower/ArmRatio.lean#L87) $r^{-2/15}$ from `ArmInput`. For the summed estimate, positivity of the reflected form on the difference of orientations and charge reversal [bound the cross term by the diagonal](../StatMech/CFT/ThermalPair.lean#L287). This yields the reflected lower estimate without a separate four-arm error bound.

The [finite hypotheses](../StatMech/CFT/PairLower/Transfer.lean#L86-L117) still require a quantitative lower bound for fixed-ratio mixing and successful exploration trees with conditional attachment and coupling estimates in sufficiently large boxes. The construction of the planar explorations and their geometric probability bounds remain inputs.

### §3. Reflection and radial dilation

[Row reflection](../StatMech/Potts/RowReflection.lean) holds in every free square for any finite nonempty set of colors and constant nonnegative bond activity. Fixing the spins on the middle row makes the sum over the two halves a squared modulus. For the three-state spin words, [finite Gram positivity](../StatMech/CFT/Reflection/Finite.lean) includes coincident lattice marks. Snap each upper site first and then reflect it exactly. The [two limits](../StatMech/CFT/Reflection/Plane.lean) take the box radius to infinity before the mesh goes to zero.

[`ArmInput.reflectedSpace`](../StatMech/CFT/Reflection/Hilbert.lean#L22-L28) takes the [separated completion](../StatMech/Analysis/GramSpace.lean) of that positive form. The vacuum is a unit vector. The [three charge sectors](../StatMech/CFT/Reflection/Charge.lean) are mutually orthogonal and their projections sum to the identity. [Disk words](../StatMech/CFT/Reflection/Disk.lean) vary continuously at distinct sites, including the origin, and [span a dense subspace](../StatMech/CFT/Reflection/DiskTotal.lean). For reflected sites away from zero, [`diskVec_inner`](../StatMech/CFT/Reflection/DiskGram.lean) gives the circle-reflection formula with one factor $|x|^{-4/15}$ per reflected site. The Cayley chart covers the case where reflection would send a site to infinity.

[`ArmInput.radial`](../StatMech/CFT/SpinRadial.lean) acts on every spin word. The key estimate comes before the mesh limit. [Translation by whole lattice rows](../StatMech/CFT/Reflection/ShiftMesh.lean) and the reflection midpoint inequality bound each vertical translate by the original norm. In the half-plane, [inversion and scaling](../StatMech/CFT/Reflection/UpperIsometry.lean) preserve the form. Their [factorization with vertical translations](../StatMech/CFT/Reflection/WordFactor.lean) gives positive self-adjoint radial contractions on the disk. [Continuous functional calculus](../StatMech/CFT/RadialCalculus.lean) constructs the energy cutoffs, including the projections at atoms.

The vacuum is fixed. Each [origin spin](../StatMech/CFT/Reflection/Origin.lean) has norm one and dimension $2/15$. The [overlap with an equal-charge pair](../StatMech/CFT/Reflection/SpinOverlap.lean) is $K|x-y|^{-2/15}$.

#### Charged fusion from finite geometry

[`SquareBox.ChargedData`](../StatMech/CFT/SpinCharged.lean) asks for [path and one-arm estimates](../StatMech/CFT/Reflection/CrossGeometry.lean) at fixed ratio, for sufficiently fine meshes and then sufficiently large boxes. Fix one charge sign. Compare each word of that sign with a single spin at zero, first as the inner word and then as the reflected spectator.

The [interior test](../StatMech/Potts/ExteriorTarget.lean) asks for neutrality on every trapped component. The exterior target is the unique charged exterior cluster when it exists. Connection to that target uses every open edge. Both tests increase under opening edges. [Inner](../StatMech/Potts/InnerCircuit.lean) and [outer](../StatMech/Potts/OuterCircuit.lean) joining conditions compare their intersection with neutrality on the whole graph. [Positive association](../StatMech/Potts/CircuitRatio.lean) controls the circuit failure error relative to the event of interest. [Cross multiplication](../StatMech/CFT/Reflection/FiniteCross.lean) cancels the unknown factors even if an entry vanishes.

The [two limits](../StatMech/CFT/Reflection/CrossLimit.lean) and [origin eigenvalue](../StatMech/CFT/Reflection/CrossGram.lean) give the reflected diagonal estimate `ChargedCross`. Charge reversal supplies the other sign. For each charge, [the first spectral line](../StatMech/CFT/Reflection/ChargedFloor.lean) is simple. Every cutoff at $2/15\le b<2/15+\eta$ is the origin-spin projection on that sector. The [operator norm error](../StatMech/CFT/Reflection/ChargedGap.lean) after rescaling is at most $r^\eta$. The construction of the planar cuts, high-probability circuit events and target-independent one-arm estimate remains an input.

[Vacuum subtraction](../StatMech/CFT/Reflection/Pairs.lean) gives the complete centered pair space inside charge zero. With the upper mixing estimate, [radial dilations](../StatMech/CFT/Reflection/Dilation.lean) on this space form a semigroup of positive self-adjoint contractions. [Strong continuity](../StatMech/CFT/Reflection/Strong.lean) includes the limit to the identity as $r\uparrow 1$. Each operator has trivial kernel and dense range. The [restriction theorem](../StatMech/CFT/Reflection/Restriction.lean) identifies this action with the restriction of the full radial semigroup.

### §§3–7. Thermal and stress sectors

[`ArmInput.thermal_line`](../StatMech/CFT/Reflection/Thermal.lean) takes the point data, upper estimate `MixingData`, pair scale and lower estimate `SumData`. The [pair kernel](../StatMech/CFT/Reflection/PairKernel.lean) and [disk automorphisms](../StatMech/CFT/Reflection/Automorphisms.lean) yield a compatible action with contractive affine maps and the adjoint law. The proof supplies both this action and the spectral cutoffs to [`ArmInput.thermal_field`](../StatMech/CFT/Reflection.lean#L50). It excludes energy below $4/5$ on the centered pair span and proves that the projection at $4/5$ has rank one. The positive choice of amplitude fixes a unique unit vector $\varepsilon$. For every disk center $p$ and every distinct $x,y$,

$$
t^{-8/15} W(p+tx,p+ty) \longrightarrow
C |x-y|^{8/15}\varepsilon(p),\qquad C>0.
$$

The limit is in norm. Continuity of the centered pair and contractivity of the affine maps give uniform convergence on compact sets of centers and separated shapes. The proof of spin zero uses [Gram positivity at three points](../StatMech/CFT/ThermalHarmonic.lean#L114-L155) and [Fourier completeness](../StatMech/CFT/ThermalHarmonic/Circle.lean). [Independent contraction rates](../StatMech/CFT/Thermal.lean#L99) are allowed for two pairs. Reflection gives the plane two-point function $|p-q|^{-8/5}$ across the unit circle. The mixed three-point formula additionally uses the transformation of a centered pair under maps fixing zero.

The [primary transformation law](../StatMech/CFT/ThermalAction/Primary.lean#L71) follows by shrinking a pair through a map with nonzero derivative at its center. Under the same continuity and contraction conditions, a map acting on pairs by the spin distance ratio acts on the scalar by $|f'(p)|^{4/5}$. The proof includes affine maps and, given the corresponding pair law, maps fixing zero.

[StressRigidity](../StatMech/CFT/StressRigidity.lean) gives the single-sector conclusion $c=4/5$, $T=6U$, $\|T\|^2=2/5$ and the thermal null relation from calibrated Ward data, the radial hypotheses and unitarity. The contour core turns a scalar two-contour identity and graph approximation into a Virasoro representation.

[`ArmInput.stress_charge`](../StatMech/CFT/SpinStress.lean) uses the actual thermal limit and the vacuum. Assume both lie in the image of the contour domain. The scalar zero-mode derivative and covariance of positive modes at radius $1/2$ [give highest weights](../StatMech/CFT/ContourDilation.lean) $2/5$ and $0$. The calibrated vacuum Ward test then forces $c=4/5$, $\|T\|^2=2/5$ and the thermal null relation even before identifying the angular pair limit. With two cores, [a simultaneous approximation and vanishing mixed residue](../StatMech/CFT/ContourPair.lean) imply commutation. Orthonormal generating primary lines then give the spin frame for grade transfer.

The remaining construction includes the angular mode, the joint loop and field limit of Lemma 5.2, disintegration under loop counting in Proposition 5.3, detector calibration and the contour identities on a common domain.

### §§8–12. Matching the fields

[SphereComparison](../StatMech/CFT/SphereIdentification.lean) takes the reference vacuum, low-point forms and selection laws. Each side supplies **its own** regular factorization and convergent collision expansions in common right frames. The frames include analytic independence and unitary changes of coordinates. The scalar expansions use the same Ward operators. There is no input equality of correlations.

For $++--$, [FourComparison](../StatMech/CFT/FourComparison.lean) forms $K^2 H-b_+b_- F$. The [normalization lemma](../StatMech/CFT/ReferenceGauge.lean) cancels the whole spin channel at both equal pairs. The degree bound forces the difference to vanish. Testing an opposite pair fixes $b_+b_-$. [RephaseFusion](../StatMech/CFT/RephaseFusion.lean) transports the original reference expansion at every descendant level. [FusionComparison](../StatMech/CFT/FusionComparison.lean) and the uniqueness induction then match all higher neutral words. Charge selection handles the rest.

The [spectrum argument](../StatMech/CFT/Multiplicity.lean) uses two-spin generation, cuts and the braid dictionary. [GradeTransfer](../StatMech/CFT/GradeTransfer.lean) starts with two generated, reduced, commuting Virasoro modules with these twelve tops and dual tests. It constructs the unique linear equivalence and proves that three successive proper-descendant corrections vanish. Instantiating these modules from the actual spin and reference theories remains necessary.

[ProbeSewing](../StatMech/CFT/ProbeSewing.lean) uses independent joint blocks and common probe charts. A forbidden channel has no slot. Four-spin cuts give nonzero norms, and six spins suffice for a three-leg coefficient. [IncomingDual](../StatMech/CFT/IncomingDual.lean) proves the incoming sign $(-1)^{b-\tilde b}$, negative exactly on the two weight-three currents and the two off-diagonal thermal fields. Interpreting these numbers as coordinates uses the reflected metric. [SphereWard](../StatMech/CFT/SphereWard.lean) requires the two three-point forms to obey the same contour relations in the same local coordinates. It moves negative modes off one insertion at a time and tests products only in the matching joint grade.

### §13. Channel support

[ProbeProducts](../StatMech/CFT/ProbeProducts.lean) takes compatible cuts, transport of the coefficient vector under recutting, three-leg Ward tests, color and permutation laws, vacuum insertion and spin-probe reduction. [ProductSupport](../StatMech/CFT/ProductSupport.lean) deduces 46 unordered triples, 210 ordered triples and 102 ordered pairs with just one possible output. For example, the thermal primary times itself can produce only the vacuum and the $(7/5,7/5)$ primary. This determines support. Numerical couplings still require evaluation of the probe coefficients.

### Circuits, the vacuum and four spins

The [published crossing bound](../StatMech/Potts/FreeCrossings.lean) for free boxes at $q=3$ is stated as `FreeCrossings` and assumed. Four crossed strips [surround the inner box](../StatMech/Potts/RingsOfCrossings/Barrier.lean): each open crossing gives the faces a parity that closed dual bonds cannot change. This proves `UniformRings` with aspect ratio 46 and threshold 400.

Given such circuits, [two nested ones](../StatMech/Potts/PairDecoupling.lean) separate a close pair from distant sites. The outer circuit makes the remote connection a condition on the exterior, and the inner one compares the two interiors. The [limit](../StatMech/CFT/VacuumRings.lean) is `UnitVacuum`, which the comparison above used to take from an upper mixing estimate. The versions ending in `_of_vacuum` need only this coefficient.

The same circuits fuse two equal spins to the opposite one. Changing the distant sites changes the [response of the close pair](../StatMech/Potts/PairFusion/Response.lean) by a factor that tends to one with the number of dyadic shells between them. [Exchanging the distant sites](../StatMech/Potts/PairFusion.lean) then factors the correlation, and the [limit](../StatMech/CFT/SpinRay.lean) has coefficient $K^2$.

[FourSpinPotts](../StatMech/CFT/FourSpinPotts.lean) combines both with the hypergeometric solution. The remaining hypotheses are the point-spin limits, analyticity and the second-order equation.

## Other ways to reuse the results

* [PlaneLimit](../StatMech/CFT/PlaneLimit.lean) gives a separate convergence criterion. Pointwise bounds and small limiting oscillation give a common subsequence. Translation invariance and vanishing inversion error give Möbius covariance. A local four-spin ODE kernel, analyticity, two ray limits and higher scalar realizations give uniqueness. This route does not enter the §12 comparison.
* [PartitionLimit](../StatMech/Potts/PartitionLimit.lean) recovers exact FK partitions from increasing connectivity tests and passes their limits to spin moments. Recovering arbitrary geometric FK observables from spin moments is outside the comparison.
* [Dilation](../StatMech/Potts/Dilation.lean) derives a common power law for a continuous normalized limit. A single doubling ratio fixes the exponent.

Run `./check.sh --fresh` to build the library, check examples, audit every imported declaration and replay the kernel proofs.
