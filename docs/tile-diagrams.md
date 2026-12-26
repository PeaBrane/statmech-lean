# Mixed differences on tile diagrams

The target is the mixed difference in §9.3 of [Square-lattice FK interfaces and nested loops](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/Square-lattice-FK-interfaces-and-nested-loops-for-1-leq-q-lt-4-September-23-2026/paper.pdf).
The input numbers below follow the [leaf estimate and its Corollary 2](https://doi.org/10.5281/zenodo.25583534).
Write $0<\lambda\le\pi/3$, $d=2\cos\lambda$ and $\rho=\lambda/\pi$.
The finite model has an even torus of side $M$ and mesh $1/n$.

[TorusStencil.uniform_lattice_tests](../StatMech/FK/Tiles/LeafThreshold.lean) gives a common
power saving for a finite family of patterns. Its conclusion is about **supplied lattice
samples**. For the eight marked plane readings divided by a positive baseline $b$, it gives
$|V|\le c n^{-2-c_0/4}$ and uniform decay of $n^2|V|$. To apply this to §9.3 one still needs
a sample for every eligible pair and direction at all sufficiently fine meshes, with the
prescribed plane law and $b=B_g$. The sections below separate the checked constructions
from the physical estimates and identifications they use.

## The order of choices

1. Fix the charges, compact set of probe pairs, wall data, primary openings and error in
   the marker counts. [ProbeBands](../StatMech/FK/Tiles/ProbeBands.lean) obtains uniform
   clearance from distinct heights and the finite forbidden levels and abscissas. The
   vertical walls lie on one progression. [MarkerChart](../StatMech/FK/Tiles/MarkerChart.lean)
   uses two orders of the probes in a five-cell word. The additional diagonal exclusion
   enters when separating the reflected copies.
2. [FrozenMenus](../StatMech/FK/Tiles/FrozenMenus.lean) chooses margins, depths and
   perturbed cuts at each nominal pair **before** taking a finite subcover. This gives
   a positive common reserve for moving the endpoints without requiring the column
   margin to vary continuously. A cut shared by two branches receives one coordinate.
   `FrozenAtlas.exists_gaps` gives finitely many secondary levels and a rounding allowance
   for sufficiently small positive secondary radii. These statements concern the specified
   runs and guards. They do not certify all the wall and string tests below.
3. For the uniform bound, fix the test ranges, angular allowance, number of straight
   runs and positive rounding reserve. Choose the moment exponent $A$ and then the
   loss $\delta$. After the local test costs are specified, one sufficiently large $K$
   covers the root, angular and terminal tests. The mesh threshold is common to all
   samples with those parameters. None of these constants depends on a later choice
   of torus period.
4. At fixed mesh the period can grow separately for each pair.
   [FrozenAtlas.project](../StatMech/FK/Tiles/FrozenPlacement.lean) uses the two actual
   path prefixes. If their scaled endpoints lie within the reserve it picks one menu
   for the entire tail. Its remaining tests concern clearance, permissible discarded
   halves and the states realized at the ends of the retained paths.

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

## What (I7) gives on the lattice

[RouteRuns](../StatMech/FK/Tiles/RouteRuns.lean) bounds the initial number of forbidden
lines per axis by $(N+6)k+2$ for $N$ distant charges and at most $k$ straight runs per
route. [RoundTree](../StatMech/FK/Tiles/RoundTree.lean) and
[RoundPath](../StatMech/FK/Tiles/RoundPath.lean) avoid strings at both periodic seams.
[LatticeReadout](../StatMech/FK/Tiles/LatticeReadout.lean) injects the selected grid into
the surviving histories, preserving the original marker and both reflection words.
All survivors have integer lifts with each coordinate of absolute value below $M/8$.
[RowRoom](../StatMech/FK/Tiles/RowRoom.lean) also budgets for the diagonal collars.
If the signed rows have magnitude at most $J$ and the half-width is $w$, a reflected
row has magnitude at most $3J+2w$. The period bound iterates this recurrence to
the fixed depth. It supplies the chart for the centers, including both children.
The separate support tests still apply to walls, points and strings.
The error in the selected diagonal time is at most $(2+2(d_r+d_c))\eta$ for row and
column depths $d_r,d_c$ and coordinate error $\eta$.

[PivotTypes](../StatMech/FK/Tiles/PivotTypes.lean) identifies the four or two choices
and the phase at the selected index, including conjugation on reflection.
[PivotSources](../StatMech/FK/Tiles/PivotSources.lean) uses the source-free background,
path exits and separation to prove that changing a choice can move an actual source.
This property passes to the two types of child. At a median, every pivot choice has
a source edge outside both exterior products. [ProjectedBand](../StatMech/FK/Tiles/ProjectedBand.lean)
matches the signed row and order on each side to the factors of the norm product.
The diagonal model requires regularity, the signed chart, wall and point clearance,
matching flux and the other seam conditions. The source and coefficient statements
alone do not identify the angular operator.

[CutAddresses](../StatMech/FK/Tiles/CutAddresses.lean) indexes the cut graph by
bounded words and seed labels. [ScheduleScale](../StatMech/FK/Tiles/ScheduleScale.lean)
rounds the band width at each mesh before making the diagonal products. It leaves
the axis entries unchanged. [PhysicalTree](../StatMech/FK/Tiles/PhysicalTree.lean)
constructs the frame and original price labels at every address. Clearance at
enabled prefixes and the tests at the entries suffice for all the median descendants.
[SiteCount](../StatMech/FK/Tiles/SiteCount.lean) bounds sites plus one and the number
of tips by $\max((8+N)2^{h+d}+1,2k2^{h+d})$ for $N$ distant points, $k$ initial
slits and depth limits $h,d$.

[TestBudget.scheduledData](../StatMech/FK/Tiles/ScheduledData.lean) combines that
construction with the polygon exits, the lower comparison and the terminal tests.
This construction uses a graph that covers the discarded halves too.

There is a second route through (I7).
[EntryPaths.table](../StatMech/FK/Tiles/EntryPaths.lean) needs only one retained
path per terminal job. It uses shared row cuts, clear splits, bounded encodings of
the cuts and an ordered readout with the diagonal tests at each chosen entry.
Each discarded sibling needs its own leaf bound. An empty list of active copies
does not make the underlying diagram empty.
[FiniteGuards](../StatMech/FK/Tiles/FiniteGuards.lean) trims the guard set while
preserving the selected copies and the diagonal tests. For signed rows bounded by
$L$, [GridCode](../StatMech/FK/Tiles/FiniteInventories.lean) has at most
$4^{2L+1}$ labels. The alphabet can grow with the mesh index but must work across
periods. Existence of these paths and readouts with uniform geometric and cost
bounds for the intended probes remains to be shown in Lean.

## What is checked at a leaf

| Step | Checked reduction | Input still needed |
| --- | --- | --- |
| Geometry and baseline | [Polygon](../StatMech/FK/Tiles/Polygon.lean) derives charges, regularity and mark counts. [TagTransport](../StatMech/FK/Tiles/TagTransport.lean) carries original log costs on unused off-wall bases. This leaves the stencil unchanged. [PlacedBand](../StatMech/FK/Tiles/PlacedBand.lean) uses the same diagonals for the physical walls and the labels. | Polygon, paths, intact string patches, matching costs on the actual fragments and the lower bound on the root normalization. |
| (I1) | [SiteBoxes](../StatMech/FK/Tiles/SiteBoxes.lean) separates the two banks and the distant points from each other and from tip arcs. [SlitComparison](../StatMech/FK/Tiles/SlitComparison.lean) compares both laws with exponent $2+\#\mathrm{tips}+\lfloor\#\mathrm{marked\ banks}/2\rfloor$, independent of wall length. | Bulk, wall and slit-sector crossing estimates and identification of the original law. See below. |
| (I2) | [BoxSupport](../StatMech/FK/Tiles/BoxSupport.lean) propagates support through axis cuts. [PatchGrid](../StatMech/FK/Tiles/PatchGrid.lean) covers $J$ boxes of radius $Br$ with $J(12B+1)^2+12$ buffered patches, including both winding directions. | Initial support, control of any rerouting in norm children and uniform crossing tails. |
| (I3)–(I5) | [LeafData](../StatMech/FK/Tiles/LeafData.lean) transfers FK means to the capped law. [FeatureBudget](../StatMech/FK/Tiles/FeatureBudget.lean) chooses constants for the two fixed charge lists and [SignedCopies](../StatMech/FK/Tiles/SignedCopies.lean) tracks both signs. | The one-site, moment, tip and surface estimates and the scalar rectangle, cylinder and strict arm bounds. |
| (I6) | [AngleBound](../StatMech/FK/Tiles/AngleBound.lean) derives the squared inequality from Gram data and a bound on the combined operator. [PlaneTransfer](../StatMech/FK/Tiles/PlaneTransfer.lean) transfers finitely many reachable steps with slack. | Physical kernel identities, the angular norm estimate and the fixed-mesh limits used by the transfer. |

[LatticeData.drawing](../StatMech/FK/Tiles/LatticeRoot.lean) and
[Drawing.supported](../StatMech/FK/Tiles/DirectPlane.lean) assemble the geometric
and analytic hypotheses on the same labeled stencil. For the joint use of (I1)–(I5),
[LeafTests](../StatMech/FK/Tiles/LeafAssembly.lean) chooses one cap per summand before
the supporting boxes. Its tests include collar densities, shell and buffered passage
tails, mark and point bounds, and the tip and fragment prices.
[JointMoments](../StatMech/FK/Tiles/JointMoments.lean) obtains both the square moment
and the lower tip estimate from the shell tails, with exponent $\log(2C)/\log 2$
for shell prefactor $C\ge1$. The raw uniform FK estimates remain inputs.

[SlitCosts](../StatMech/FK/Tiles/SlitCosts.lean) uses the transported census of
intervals, both tips per interval and the original prices. One budget covers the
two product inequalities even if their separate losses have different signs.
This still uses the isolated slit estimates and comparison of the total surface.

### From crossings to density

[OccupationCorners](../StatMech/FK/Tiles/OccupationCorners.lean) applies the
[extreme odds argument](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/556d5061f6ba8ddf87e684cc077620ae24f5ca06/UniqueCFT/Analysis/OddsExtreme.lean#L46-L73)
to the table of **occupied bonds**. Positive association for the FK mass gives
ordered minors after marginalization. The four extreme entries control all pairs
of patterns, including incomparable pairs. Only then are occupations converted
to switches. The argument works for real cluster weights $q=d^2\ge1$.

[ScreenHub](../StatMech/FK/Tiles/ScreenHub.lean) permits one shared vertex between
the separated parts. Only the path test detaches its incidences. The masses
keep all their wires. [BankAnnuli](../StatMech/FK/Tiles/BankAnnuli.lean) gives
a simultaneous upper comparison at all points and marks of a regular capped
diagram. The two inputs bound the probability of **no ordinary occupied crossing**
from below by $1/C$ in a checker square annulus and $1/W$ in a half-annulus.
The mass wires the indicated boundary, including the floor for the half-annulus.
The cost is at most $\log\max(W,3^{276},C^{68})$. These crossing inputs are
outside the current Lean proof. For the related critical planar quad estimate
see [Duminil-Copin, Manolescu and Tassion, Theorem 1.2](https://arxiv.org/pdf/2007.14707v2#page=4).

[PointDensity](../StatMech/FK/Tiles/PointDensity.lean) gives the opposite
comparison at an original point for $r\ge36$ and cutoffs at most $r$. Passing
to the cap measure costs three changes of law, giving $d^{3m}C^{68}$ for
reference exponent $m$. [TipAnnuli](../StatMech/FK/Tiles/TipAnnuli.lean) handles the slit tips for every
admissible cap. The comparison uses an annulus slit along the negative horizontal
radius. The law wires both rims and both banks together. The path test uses
ordinary occupied edges between radii $r+2$ and $2r-2$. A uniform lower bound
$1/S$ on the probability of no such path, for both parities and $r\ge8$,
gives an upper comparison with factor $d^{2m}S$ and a lower one with $d^{3m}S$.

[CapCompact](../StatMech/FK/Tiles/CapCompact.lean) extracts one subsequence for
all finite switch readings. Given growing regular capped slit volumes with a
common reference bound, matching sites and enough room for the window,
[RootWindow](../StatMech/FK/Tiles/RootWindow.lean) obtains a simultaneous
lower comparison with factor $d^{3m}\max(C^{68},S)$ for $r\ge36$. Every site in
the cutoff product reads a switch in the window. The limit still needs the
prescribed slit connections and normalization. [RootEvents.of_window](../StatMech/FK/Tiles/RootWindow.lean)
uses the single-site lower bounds and surface comparison for that same law.

The direct sum of current point costs fails as a general solution to the unrestricted cut
condition. [Baseline](../StatMech/FK/Tiles/Baseline.lean) exhibits a seam with incompatible
currents. The additive labels give an exact cut identity even for that interface. At actual
leaves their sum must still match the surface and point costs.

## Passage to the plane

An essential loop has weight $2$ in the empty arrow sum and $d$ in the capped sum.
[VacuumWinding](../StatMech/FK/Tiles/VacuumWinding.lean) proves the exact ratio of these empty
partitions in the unprojected model, $Z_{\rm cap}/Z_{\rm arrow}=1/\mathbb E_{\rm cap}[(\sec\lambda)^W]<1$,
where $W$ counts winding loops.

[DirectPlane](../StatMech/FK/Tiles/DirectPlane.lean) uses the sign of this correction.
It suffices to bound the exponential of the original sum of costs by $b\,e^K$ with the
same positive $b$ at every period. This route avoids taking a limit of the capped
denominator. [PlaneDomination](../StatMech/FK/Tiles/PlaneDomination.lean) gives a
separate route by an eventual upper comparison.

[ArrowLimit](../StatMech/FK/Tiles/ArrowLimit.lean) proves convergence of each fixed
sum divided by the empty arrow partition to integrals of local readings. The
[reference law](../StatMech/FK/Tiles/UniformLattice.lean) can be obtained from agreement
of the free and wired checkerboard limits, uniform seam tails and almost sure finiteness
of plane components. These are assumptions on a probability law. The proof concerns
unprojected even square tori. In particular the eight-term root has a full-sequence
limit for fixed background data and projected paths.

A fixed list of parent terms can forget how the coefficients split across boxes.
[TreeSums](../StatMech/FK/Tiles/TreeSums.lean) uses the actual histories instead.
The default coefficient at each box is one, so every exterior choice extends by zero
without changing its weight. At fixed mesh a finite collection of bounded integer cuts
can be fixed within their rounding windows on a common subsequence. The remaining possible summands form finite
sets with bounded list lengths. A second subsequence fixes all lists simultaneously,
including repetitions. [sample_of_tree](../StatMech/FK/Tiles/TreeSample.lean) transfers
the result to the full-sequence root value. It requires a finite graph with the given
cut histories and lattice data. [sample_of_schedule](../StatMech/FK/Tiles/ScheduledSample.lean) uses the actual
products of the cut graph for this step. Only the selected fixed sums need the
angular estimate.

[TestBudget.direct_of_tables](../StatMech/FK/Tiles/OneMesh.lean) combines the
second placement route with this transfer. At fixed mesh, sufficiently large
periods must each admit one valid table with an accepted placement and bounds for
its live terminal products. There is one retained path per terminal job, so the
number of paths need not be two. A subsequence fixes the table, cut coordinates
and actual sums. The proof uses validity, acceptance and terminal bounds
internally. Callers needing those witnesses for the angular step must retain
them during selection. The angular inequalities for the selected sums then
suffice for the original eight plane readings. This uses the square reference law, fixed projected
routes and one common upper bound $b$ on the normalized cutoff expression
$Z\,\mathbb E_\nu[\mathrm{tilt}]$. The positive law $\nu$ and $Z$ must work across
periods. Compactness alone does not prove this comparison for $b=B_g$.

For (I6), [AngularOperator](../StatMech/FK/Tiles/AngularOperator.lean) derives that
estimate from the two Gram identities, the grouped kernel, a phase bound, available
rows and operator decay. Identifying the physical path directions, rerouting phases,
norm children and spin sector, or proving the inequalities directly for these plane
readings, remains necessary. No positivity of a general finite-torus diagonal pairing
is used. The mixed-difference reduction ends before removal of the gaps and convergence
of interfaces in the plane.
