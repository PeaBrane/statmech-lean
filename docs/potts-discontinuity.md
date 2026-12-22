# Discontinuity of the Potts transition in high dimensions

[Main.lean](../StatMech/Potts/Cubic/Main.lean) proves that the zero-field nearest-neighbor
$q$-state Potts model on $\mathbb Z^d$ has a discontinuous transition for all integers
$d\ge100$ and $q\ge3$.

```lean
import StatMech.Potts.Cubic
open StatMech.Cubic

#check discontinuous                       -- 100 ≤ d → 3 ≤ q → Discontinuous d q
#print Discontinuous
#check Discontinuous.not_continuousAt
#check Discontinuous.not_differentiableAt
#check Discontinuous.susceptibility
#check wiredArm_eq_agreement
```

There are no model assumptions to supply. `Discontinuous d q` says, at the threshold $\beta_c$ of wired order:

1. $\beta_c>0$, and the order parameter is at least $1/1000$ there.
2. The free probability that the origin reaches graph distance $r$ is at most $Ce^{-cr}$, with the
   same $C$ and $c>0$ in every cube. They may depend on $d$ and $q$.
3. The pressure per site converges for every $\beta\ge0$ and has distinct left and right
   derivatives at $\beta_c$.

[Consequences.lean](../StatMech/Potts/Cubic/Consequences.lean) deduces that the order parameter is
not continuous at $\beta_c$, that the pressure is not differentiable there, and that the mean free
cluster size of the origin is bounded uniformly in the cube.

## Conventions

- Each matching edge has Boltzmann factor $e^\beta$. The bond parameter is $p=1-e^{-\beta}$.
  Lectures that weight the scalar product of simplex vectors use $\beta(q-1)/q$ for this $\beta$.
- The order parameter is the infimum over cubes $[-l,l]^d$ of the wired probability that the center
  is connected to the faces. `wiredArm_eq_agreement` identifies that probability with the
  normalized magnetization at the center when all faces have one color.
- Everything is stated in finite cubes. By the usual comparison of boundary conditions these are the
  infinite-volume quantities, but Lean constructs no infinite-volume measure and does not prove that identification.

## How the proof fits together

| Step | Lean |
| --- | --- |
| Gaussian domination on the even torus, for any finite set of vectors as spin values | [`shifted_le`](../StatMech/Potts/Cubic/Domination/Gaussian.lean#L167), [`expect_exp_drop`](../StatMech/Potts/Cubic/Domination.lean#L163) |
| Return probabilities of simple random walk, by counting words | [`sum_ret_le`](../StatMech/Potts/Cubic/Walk.lean#L119) |
| Exponential moments of one color against the wired cube | [`expect_exp_tilt`](../StatMech/Potts/Cubic/Tilt.lean#L204) |
| Upper bound on the coupling where order is absent | [`coupling_lt_cap`](../StatMech/Potts/Cubic/Critical.lean#L393) |
| A long shortest path contains $2^k$ well-separated short ones | [`exists_leaves`](../StatMech/Potts/Cubic/Tree.lean#L190) |
| Green energy of those pieces | [`green_le`](../StatMech/Potts/Cubic/Energy.lean#L328) |
| Cost of closing every shortcut | [`follows_le`](../StatMech/Potts/Cubic/Shortcut.lean#L121) |
| The resulting rate is negative for all $d\ge100$, $q\ge3$ | [`rate_lt`](../StatMech/Potts/Cubic/Rate.lean#L359) |
| Decay with order forces a corner of the pressure | [`latent_of_order`](../StatMech/Potts/Cubic/Volume.lean#L76) |

If the order parameter at some coupling were at most $1/1000$, the exponential moment bound would make long
crossings of the torus exponentially unlikely, and free connections would decay there. Decay
and order at one coupling force a corner of the pressure. A convex function has only countably
many, so couplings slightly above could not all be ordered. This gives the jump at the threshold.
Below the threshold the same estimate is uniform in $\beta$, so it passes to $\beta_c$ in each fixed cube.

The proof replaces three infinite-volume steps by finite ones. Word counts replace Fourier
integrals for the lattice Green function. Potentials truncated after finitely many steps replace its limit on
large tori. Bond counts in overlapping windows replace edge densities of infinite-volume measures.

## Sources

The argument is the high-dimensional one of Pei, [*Discontinuity of the Potts transition and decay
of critical connectivities*](https://peabrane.github.io/files/potts-discontinuity.html)
([Zenodo](https://doi.org/10.5281/zenodo.25513787)). That paper covers $d\ge25$ or $q\ge393$, and further
pairs. Only $d\ge100$ is formalized here, by the argument of its [first version](https://doi.org/10.5281/zenodo.25507505).

- The tilt of one color, the crossing tree and the pressure comparison come from
  [Graham](https://hexagonmath.org/2612.03145v1), who treats $d\ge10^9$. The finite-volume comparison
  of bond counts here is a variant of §5 there.
- Reflection positivity and Gaussian domination go back to Fröhlich, Simon and Spencer. For the
  Potts model in high dimensions see [Biskup and Chayes](https://arxiv.org/abs/math/0207242), who prove a
  first-order transition for each $q\ge3$ once $d$ is large enough.
- The torus reflections adapt this library's [three-dimensional Ising proof](ising-continuity.md).
