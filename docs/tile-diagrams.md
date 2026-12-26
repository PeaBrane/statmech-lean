# Mixed differences on tile diagrams

The target is the mixed difference in §9.3 of [Square-lattice FK interfaces and nested loops](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/Square-lattice-FK-interfaces-and-nested-loops-for-1-leq-q-lt-4-September-23-2026/paper.pdf).
The input numbers below follow the [leaf estimate and its Corollary 2](https://doi.org/10.5281/zenodo.25583534).
Write $0<\lambda\le\pi/3$, $d=2\cos\lambda$ and $\rho=\lambda/\pi$.
The finite model has an even torus of side $M$ and mesh $1/n$.

[Placement.supported](../StatMech/FK/Tiles/UniformReduction.lean) assembles the hypotheses of
[stencil_le_of_geometry](../StatMech/FK/Tiles/MixedDifference.lean) for one stencil.
It takes a placement of a finite schedule and local estimates. The open formalization task is to supply
these data for the intended family, uniformly over the mesh and the eligible probes.

## How the tree is built

1. [The two-label fold](../StatMech/FK/Tiles/TwoLabels.lean) bounds the expected number of minority
   cells. [SlabPlan](../StatMech/FK/Tiles/SlabSchedule.lean) fixes the schedule before the mesh.
   At a terminal word, [CandidateLabels](../StatMech/FK/Tiles/CandidateLabels.lean) counts the product
   of deep rows and good columns, with multiplicity. Two histories still count twice if their
   coordinates coincide. They must separate before the diagonal step.
2. [BoxFrame](../StatMech/FK/Tiles/BoxFrame.lean) starts with four choices at one path end and two at
   the other. An axis seam with the specified margin and clearance gives both mirror products and
   their new boxes. The next seam can use those boxes directly. [LiftSeams](../StatMech/FK/Tiles/LiftSeams.lean)
   gives the integer tests, including the opposite periodic seam. The construction preserves
   complex coefficients and multiplicities.
3. [FoldIntervals](../StatMech/FK/Tiles/FoldIntervals.lean) proves the triangular wave formula on
   deep runs. [BranchCuts](../StatMech/FK/Tiles/BranchCuts.lean) gives a shared perturbation with
   separated intercepts and avoidance of specified forbidden levels.
   [FiniteCover](../StatMech/FK/Tiles/FiniteCover.lean) handles compactness and rounding given
   open feasibility. [ProjectedCopies](../StatMech/FK/Tiles/ProjectedCopies.lean) proves that both
   median children keep the spacing and the order required for the next pivot.
4. [PlacedSchedule](../StatMech/FK/Tiles/PlacedSchedule.lean) connects clear cuts and admissible
   discarded halves to the inventories. [CountExtraction](../StatMech/FK/Tiles/CountExtraction.lean)
   tests one tree with weights $1+t$ and $1-t$. At $t=1$ and $t=-1$ it extracts each marker with
   expected count at least $1-c_0/4$. At $t=\rho$ the total logarithmic cost is at most
   $K-(2-c_0/2)\log n$. If the word tree has height $s$, the final folds have depth at most
   $H$ and the median horizon is $m$, the tree has at most $2^{s+H+m}$ leaves.

These are the numerical guarantees of (I7) for a placed schedule. One still has to choose the
primary and secondary gaps, place the cuts on the lattice, route the strings and identify the
counted histories with intact stencils in clear bands. The real-coordinate lemmas alone do not
construct that placement.

## What is checked at a leaf

| Step | Checked reduction | Input still needed |
| --- | --- | --- |
| Geometry and baseline | [Polygon](../StatMech/FK/Tiles/Polygon.lean) derives charges, regularity and mark counts. [TagTransport](../StatMech/FK/Tiles/TagTransport.lean) carries original log costs on unused off-wall bases. This leaves the stencil unchanged. [PlacedBand](../StatMech/FK/Tiles/PlacedBand.lean) uses the same diagonals for the physical walls and the labels. | Polygon, paths, intact string patches, matching costs on the actual fragments and the lower bound on the root normalization. |
| (I1) | [SiteBoxes](../StatMech/FK/Tiles/SiteBoxes.lean) separates the two banks and the distant points from each other and from tip arcs. [SlitComparison](../StatMech/FK/Tiles/SlitComparison.lean) compares both laws with exponent $2+\#\mathrm{tips}+\lfloor\#\mathrm{marked\ banks}/2\rfloor$, independent of wall length. | The requisite conditional density estimate on the induced FK network and its identification with the intended boundary law. |
| (I2) | [BoxSupport](../StatMech/FK/Tiles/BoxSupport.lean) propagates support through axis cuts. [PatchGrid](../StatMech/FK/Tiles/PatchGrid.lean) covers $J$ boxes of radius $Br$ with $J(12B+1)^2+12$ buffered patches, including both winding directions. | Initial support, control of any rerouting in norm children and uniform crossing tails. |
| (I3)–(I5) | [LeafData](../StatMech/FK/Tiles/LeafData.lean) transfers FK means to the capped law. [FeatureBudget](../StatMech/FK/Tiles/FeatureBudget.lean) chooses constants for the two fixed charge lists and [SignedCopies](../StatMech/FK/Tiles/SignedCopies.lean) tracks both signs. | The one-site, moment, tip and surface estimates and the scalar rectangle, cylinder and strict arm bounds. |
| (I6) | [AngleBound](../StatMech/FK/Tiles/AngleBound.lean) derives the squared inequality from Gram data and a bound on the combined operator. [PlaneTransfer](../StatMech/FK/Tiles/PlaneTransfer.lean) transfers finitely many reachable steps with slack. | Physical kernel identities, the angular norm estimate and the fixed-mesh limits used by the transfer. |

The direct sum of current point costs fails as a general solution to the unrestricted cut
condition. [Baseline](../StatMech/FK/Tiles/Baseline.lean) exhibits a seam with incompatible
currents. The additive labels give an exact cut identity even for that interface. At actual
leaves their sum must still match the surface and point costs.

## Passage to the plane

An essential loop has weight $2$ in the empty arrow sum and $d$ in the capped sum.
[VacuumWinding](../StatMech/FK/Tiles/VacuumWinding.lean) proves the exact ratio of these empty
partitions in the unprojected model, $Z_{\rm cap}/Z_{\rm arrow}=1/\mathbb E_{\rm cap}[(\sec\lambda)^W]<1$,
where $W$ counts winding loops.

[PlaneDomination](../StatMech/FK/Tiles/PlaneDomination.lean) only needs an eventual upper comparison
$B_M\le D B_g$ with one constant $D$ across the family. For fixed mesh it suffices to have
convergence of the six arrow probes, together with placements and this comparison on the
relevant large tori. With the stated uniform budgets the conclusion is
$C D n^{-2-c_0/4}$ for the magnitude of the normalized mixed difference, hence uniform decay
after multiplication by $n^2$.

Identifying the plane probes, their sectors and their normalization requires further work.
The scope ends before removing the gaps or deducing convergence of the interfaces.
