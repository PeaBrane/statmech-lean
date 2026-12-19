# Theorem index

## Cubic Ising continuity

[`StatMech.RandomCurrent.Box.critical_ising`](../StatMech/RandomCurrent/Critical.lean#L60)
proves that the nearest-neighbor cubic Ising model with plus boundary conditions
has a positive critical inverse temperature. The spontaneous magnetization is
zero and continuous at the critical point, and the ordered phase starts above it.
The statement also gives the limit of the finite-cube center expectations at criticality.

```lean
import StatMech.RandomCurrent.Critical

#check StatMech.RandomCurrent.Box.critical_ising
```

[Aizenman, Duminil-Copin and Sidoravicius, Corollary 1.4](https://arxiv.org/abs/1311.1937) ·
[Pei, §§3–8](https://arxiv.org/abs/2612.12311v1) · [Proof guide](ising-continuity.md)

## Random-current switching

[`sector_switch`](../StatMech/RandomCurrent/Switching.lean#L70) toggles a pair
of sites in both source sectors while preserving the weight at fixed occupied
support. The two sites must be connected by occupied edges in the smaller
network. [`sector_pair_eq_ite`](../StatMech/RandomCurrent/Switching.lean#L83)
moves the first current's two sources to the second current and gives zero mass
when that connection is absent.

```lean
import StatMech.RandomCurrent.Switching

#check StatMech.RandomCurrent.sector_switch
#check StatMech.RandomCurrent.sector_pair_eq_ite
```

[Aizenman, Duminil-Copin and Sidoravicius, Lemma 2.2](https://arxiv.org/pdf/1311.1937#page=13)

## Poisson Boolean gluing

[`poisson_failure_mul`](../StatMech/Percolation/Boolean/Failure.lean#L30) bounds
the probability of hitting a finite anchor set without hitting a measurable
target. If each anchor hits the target with probability at least $1-b$, the
bound is $b$ times the probability of hitting the anchor set. The setting is a
totally bounded window with finitely many fixed points, a cloud satisfying the
Poisson void formula, and a closed symmetric adjacency relation.
[`ball_failure`](../StatMech/Percolation/Boolean/Failure.lean#L47) specializes
the comparison to balls with continuous centers and radii.

```lean
import StatMech.Percolation.Boolean.Failure

#check StatMech.Boolean.poisson_failure_mul
#check StatMech.Boolean.ball_failure
```

[Pei, Boolean percolation, §§3 and 8](https://zenodo.org/records/24263990)

## Three-state Potts sphere comparison

[`sphere_identification`](../StatMech/CFT/SphereIdentification.lean#L97) identifies
norms and primary tensors of every arity. It assumes continuum point-spin
data, a neutral-pair bound, scalar expansions on both sides in common coordinates, a
probe realization, and nondegenerate four-point cuts.

```lean
import StatMech.CFT.SphereIdentification

#check StatMech.ThreeState.SquareBox.ArmInput.sphere_identification
```

[`sphere_products`](../StatMech/CFT/SphereWard.lean#L271) identifies the
three-point forms and the grade-by-grade product relation when both sides
supply the generated modules and compatible Ward actions.

```lean
import StatMech.CFT.SphereWard

#check StatMech.ThreeState.GradeTransfer.sphere_products
```

[Pei, Potts sphere theorem, §12](https://peabrane.github.io/post/potts-three-state-cft/) ·
[Proof guide and remaining inputs](potts-sphere.md)
