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

## Discontinuous Potts transition

[`StatMech.Cubic.discontinuous`](../StatMech/Potts/Cubic/Main.lean#L524) proves that the
nearest-neighbor $q$-state Potts model on $\mathbb Z^d$ has a discontinuous transition for all
integers $d\ge100$ and $q\ge3$. At the threshold the order parameter is at least $1/1000$, free
connections decay exponentially, and the pressure has distinct one-sided derivatives.
The statement uses finite cubes throughout.

For $q\ge10^{20}$ the transition is discontinuous in
[every dimension $d\ge3$](../StatMech/Potts/Cubic/Sparse.lean#L32). From
[dimension four on](../StatMech/Potts/Cubic/Sparse.lean#L22) all the conclusions above hold. In dimension three
the bound on free connections is $Ce^{-cr^{1/4}}$.

```lean
import StatMech.Potts.Cubic

#check StatMech.Cubic.discontinuous
#check StatMech.Cubic.discontinuous_of_four_le
#check StatMech.Cubic.stretchedDiscontinuous
#check StatMech.Cubic.Discontinuous.susceptibility
```

[Pei, high-dimensional argument](https://peabrane.github.io/files/potts-discontinuity.html) ·
[Graham](https://hexagonmath.org/2612.03145v1) · [Proof guide](potts-discontinuity.md)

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

## One-dimensional site-bond percolation

Sites of $\mathbb Z$ are present and pairs of sites are open, all independently. Let $a>1$ and
$\varepsilon>0$. [`exists_infinite_cluster`](../StatMech/Percolation/SiteBond.lean#L27) gives $p_*<1$ and
$D$ such that every site lies in an infinite cluster with probability at least $1-\varepsilon$ whenever

- each site is present with probability at least $p_*$,
- each pair of neighbors is open with probability at least $1-e^{-D}$, and
- each pair at distance $d\ge2$ is open with probability at least $1-\exp(-a/(d+1)^2)$.

The probabilities may vary from site to site and from pair to pair. In the
[random-environment form](../StatMech/Percolation/SiteBond.lean#L81) the pair probabilities may also depend on
everything that decides which sites are present, and the lower bounds are needed only between present sites.

The proof is the renormalization of [Duminil-Copin, Garban and Tassion](https://arxiv.org/abs/2011.04642)
(Lemma 2) with absent sites. The [one-step bound](../StatMech/Percolation/SiteBond/Step.lean#L151) holds for all
blocks at once, so it needs no translation invariance.

```lean
import StatMech.Percolation.SiteBond

#check StatMech.SiteBond.exists_infinite_cluster
#check StatMech.SiteBond.exists_infinite_cluster_of_environment
#check StatMech.SiteBond.infinite_cluster_mono
```

This is Proposition 6.1 of
[Pei, The critical density in one-dimensional inverse-square percolation](https://doi.org/10.5281/zenodo.25536532),
with a stronger conclusion. It is one step in the proof of the
[critical density](#critical-density-of-inverse-square-percolation-on-the-line).

## Excess per vertex in one-dimensional percolation

The excess of a finite multigraph is the number of edges minus the number of vertices plus the number of
components. Let $K_1,K_2,\dots\ge0$ be summable, and join the integers $x$ and $y$ by a Poisson number of edges
with mean $K_{|x-y|}$. The mean excess $q_K(N)$ of an interval with $N$ points has
[increments that increase](../StatMech/Percolation/Excess/Density.lean#L48) to a limit $p_K$, and
$q_K(N)/N\to p_K$. The deficit $Np_K-q_K(N)$ is
[at most](../StatMech/Percolation/Excess.lean#L46) $\sum_d\min(d,N)K_d$.

Raising the rates from $H$ to $H+D$ raises the excess per vertex by
[an integral of connection probabilities](../StatMech/Percolation/Excess.lean#L89),

$$
p_{H+D}-p_H=\int_0^1\sum_{d\ge1}D_d\,\Pr_{H+sD}(0\leftrightarrow d)\,ds .
$$

Deleting a small amount of coupling costs at least the square of the density $\theta_K$ of the infinite cluster
before the deletion. [`deletion_response`](../StatMech/Percolation/Excess.lean#L128) proves that for every
$\varepsilon>0$ there is $\delta>0$ such that

$$
p_K-p_{K-D}\ge(\theta_K^2-\varepsilon)\sum_{d\ge1}D_d
\qquad\text{whenever }D\le K\text{ and }\sum_{d\ge1}D_d\le\delta .
$$

This holds even if the infinite cluster disappears after every such deletion, as it may at a critical point.
[At the rates $\beta K$](../StatMech/Percolation/Excess/Defs.lean#L117) the density is that of the library's
long-range model.

```lean
import StatMech.Percolation.Excess

#check StatMech.Excess.tendsto_intervalExcess_div
#check StatMech.Excess.deficit_le
#check StatMech.Excess.density_add_sub
#check StatMech.Excess.deletion_response
```

These are Lemmas 2.1 and 3.1 of
[Pei, The critical density in one-dimensional inverse-square percolation](https://doi.org/10.5281/zenodo.25536532).

## Critical density of inverse-square percolation on the line

Let $J_1,J_2,\dots\ge0$ be summable with $d^2J_d\to B\in(0,\infty)$, and open each pair of integers $x,y$ with
probability $1-\exp(-\beta J_{|x-y|})$. Let $\theta(\beta)$ be the probability that the cluster of $0$ is
infinite and $\beta_c$ the critical point. Finitely many $J_d$ may vanish.
[`critical_mul_theta_sq_eq`](../StatMech/Percolation/CriticalDensity.lean#L39) proves

$$
\beta_c\,B\,\theta(\beta_c)^2=1 .
$$

This is the equality conjectured by Imbrie and Newman (1988). The proof has these parts.

- **Percolation occurs** [for some $\beta$](../StatMech/Percolation/CriticalDensity/Threshold.lean#L132), a result of Newman and Schulman (1986).
- **Lower bound.** If $K$ is summable, $\limsup d^2K_d\le\beta$ and $\theta_K>0$, then
  [$\beta\theta_K^2\ge1$](../StatMech/Percolation/CriticalDensity/Lower.lean#L132). This is a result of Aizenman and Newman
  (1986), and the proof follows [Duminil-Copin, Garban and Tassion](https://arxiv.org/abs/2011.04642). Since $\theta$ is
  [continuous from the right](../StatMech/Percolation/CriticalDensity/RightContinuity.lean#L48), the bound holds at
  $\beta_c$, and the density [jumps](../StatMech/Percolation/CriticalDensity/Lower.lean#L185) there.
- **Few interfaces.** Along suitable scales the clusters formed inside a long interval fill it at density close to
  $\theta$, with a number of [changes from one cluster to the next](../StatMech/Percolation/CriticalDensity/Few.lean#L226) that stays
  bounded at every resolution. This uses the response to a small deletion from the previous section.
- **One cluster.** If $\beta B\,\theta(\beta)^2>1$, then [one internal cluster](../StatMech/Percolation/CriticalDensity/Dense.lean#L322)
  fills the whole interval at density close to $\theta$, with probability tending to $1$ along these scales.
- **Upper bound.** Blocks with one dense cluster [renormalize](../StatMech/Percolation/CriticalDensity/ThresholdRenorm.lean#L268)
  to a supercritical site-bond model. If $\beta_cB\,\theta(\beta_c)^2>1$, such blocks would still be likely
  slightly below $\beta_c$, so [the bound](../StatMech/Percolation/CriticalDensity.lean#L30) $\beta_cB\,\theta(\beta_c)^2\le1$ follows.

```lean
import StatMech.Percolation.CriticalDensity

#check StatMech.Excess.critical_mul_theta_sq_eq
#check StatMech.Excess.critical_mul_theta_sq_le
#check StatMech.Excess.one_le_mul_theta_sq
#check StatMech.Excess.critical_pos_and_theta_pos
#check StatMech.Excess.exists_few_interfaces
#check StatMech.Excess.exists_dense_cluster
```

This is Theorem 1.1 of
[Pei, The critical density in one-dimensional inverse-square percolation](https://doi.org/10.5281/zenodo.25536532).
The Lean proof of the two statements about clusters stays on finite intervals and takes no limits of cluster profiles.

## A criterion for a discontinuous transition on the line

Let $J_1,J_2,\dots\ge0$ be summable, and define $\theta(\beta)$ and $\beta_c$ as in the previous section. Nothing else is
assumed about $J$. Let

$$
\Phi(N)=\sum_{d\ge1}\min(d,N)\,J_d,\qquad C_-=\liminf_{N\to\infty}\frac{\Phi(N)}{\log N}\in[0,\infty] .
$$

$\Phi(N)$ is the total rate between an interval of $N$ points and one side of it. If $d^2J_d\to B$, then
[$C_-=B$](../StatMech/Percolation/JumpCriterion/Growth.lean#L143).

- **Lower bound.** If $\theta(1)>0$, then [$C_-\,\theta(1)^2\ge1$](../StatMech/Percolation/JumpCriterion.lean#L142). So there is no
  infinite cluster [if $C_-<1$](../StatMech/Percolation/JumpCriterion.lean#L157).
- **Jump.** If percolation occurs at some $\beta$ and $C_-<\infty$, then
  [$C_->0$, $\beta_c>0$ and $\theta(\beta_c)\ge(\beta_cC_-)^{-1/2}$](../StatMech/Percolation/JumpCriterion.lean#L198), while $\theta=0$ below $\beta_c$.
- **Continuous transitions.** If percolation occurs at some $\beta$ and $\theta(\beta_c)=0$, then
  [$\Phi(N)/\log N\to\infty$](../StatMech/Percolation/JumpCriterion.lean#L228).

The proof compares scales. Let $p(n)$ be the probability that a block of $6n$ points is not crossed by pairs of length at
most $n$. For $\rho>\theta$, $\varepsilon>0$, $C\ge9$ and large even $n$,
[the recursion](../StatMech/Percolation/JumpCriterion/Recursion.lean#L183) is

$$
p(Cn)\ge\frac C{36}\min\{p(n),1/C\}\,
\exp\Bigl(-(1+\varepsilon)\rho^2\bigl(\Phi(Cn)-\Phi(n)\bigr)-40\bigl(\Phi(n)-\Phi(n/2)\bigr)\Bigr) .
$$

Its costs are increments of $\Phi$. If $C_-\theta^2<1$, they are small on average along suitable scales, so there are
[infinitely many scales](../StatMech/Percolation/JumpCriterion/Scales.lean#L142) at which $p(n)$ is bounded below and few long pairs are open near a
block. At these scales an interval [meets an infinite cluster](../StatMech/Percolation/JumpCriterion.lean#L46) with probability bounded away
from $1$, which contradicts $\theta>0$.

```lean
import StatMech.Percolation.JumpCriterion

#check StatMech.Excess.lowerGrowth
#check StatMech.Excess.one_le_lowerGrowth_mul_theta_sq
#check StatMech.Excess.one_le_mul_theta_sq_of_frequently
#check StatMech.Excess.theta_jump
#check StatMech.Excess.tendsto_of_theta_critical_eq_zero
#check StatMech.Excess.exists_recursion
#check StatMech.Excess.exists_good_scales
```

This is Theorem 1.1, Corollary 1.2 and Proposition 3.1 of
[Pei, A criterion for discontinuous transitions in one-dimensional percolation, Ising and Potts
models](https://doi.org/10.5281/zenodo.25583536), for independent percolation. The paper proves them for the random-cluster
model with any $q\ge1$, with $C/15$ in the recursion. The averaging over scales follows
[Wang, Li, Chen and Yao](https://arxiv.org/abs/2611.41391).

## Continuity for one-dimensional kernels heavier than the inverse square

Let $J_1,J_2,\dots\ge0$ be summable with $d^2J_d\to\infty$, and define $\theta(\beta)$ and $\beta_c$ as
[above](#critical-density-of-inverse-square-percolation-on-the-line). Then [$0<\beta_c<\infty$](../StatMech/Percolation/HeavierKernels/LayerMain.lean#L31). It is conjectured that $\theta(\beta_c)=0$ for all these $J$
([Bäumler and Hutchcroft](https://arxiv.org/abs/2512.12124)). This is proved here in the following cases.

- **Regular kernels.** For some $A$ and $s>1$, [$J_v\le A(u/v)^sJ_u$](../StatMech/Percolation/HeavierKernels.lean#L63) for large $u$ and all $v\ge u$.
- **Regular majorant.** [$J_d\le f_d$](../StatMech/Percolation/HeavierKernels.lean#L52) for large $d$, where $f$ decays in this way, and $J_d\ge cf_d$ with
  $c>0$ on a set of positive lower density.
- **Slowly varying corrections.** The same with [$f_d=Cg(d)/d^2$](../StatMech/Percolation/HeavierKernels.lean#L72) and $g$ slowly varying. Examples of
  such $g$ are $\log\log d$ and $(\log d)^a$, $a>0$.
- **Proportion condition.** Let $\Phi(N)=\sum_d\min(d,N)J_d$ and let $b^\varepsilon_N$ be the
  [$\lceil\varepsilon N\rceil$-th largest](../StatMech/Percolation/HeavierKernels/Defs.lean#L27) of $J_1,\dots,J_N$. It suffices that
  [$\inf_{0<\varepsilon<1}\liminf_k\Phi(2^k)/\bigl(\varepsilon\sum_{j\le k}4^jb^\varepsilon_{2^j}\bigr)=0$](../StatMech/Percolation/HeavierKernels/LayerMain.lean#L172).
  The other cases follow from this one, and so does a condition on the [running minimum](../StatMech/Percolation/HeavierKernels.lean#L40) of $J$.

In all cases $\theta$ is [continuous at $\beta_c$](../StatMech/Percolation/HeavierKernels/LayerMain.lean#L187).

[Slow variation](../StatMech/Percolation/HeavierKernels/Defs.lean#L71) is defined for sequences: $g(\lfloor rn\rfloor)/g(n)\to1$ for every $r>0$. The passage from a slowly
varying function on the reals to its values at the integers is not formalized.

If $\theta(\beta)>0$, then at arbitrarily large lengths an interval has [an internal cluster of positive
density](../StatMech/Percolation/HeavierKernels/LayerMain.lean#L126) with probability bounded below. Deleting the largest couplings, all cut down to $b^\varepsilon_N$, lowers
the mean excess per vertex by a definite amount, and this forces many connected pairs. As $d^2J_d\to\infty$, clusters
of any fixed density in neighboring blocks are joined by many edges, so percolation occurs
[already below $\beta$](../StatMech/Percolation/HeavierKernels/LayerBlocks.lean#L79).

```lean
import StatMech.Percolation.HeavierKernels

#check StatMech.Excess.theta_critical_eq_zero_of_level
#check StatMech.Excess.theta_critical_eq_zero_of_majorant
#check StatMech.Excess.theta_critical_eq_zero_of_regular
#check StatMech.Excess.theta_critical_eq_zero_of_slowlyVarying
#check StatMech.Excess.theta_critical_eq_zero_of_min
#check StatMech.Excess.exists_lt_theta_pos
#check StatMech.Excess.critical_pos_of_heavy
#check StatMech.Excess.continuousAt_theta_critical
```

The cases of regular kernels and of the running minimum are Theorems 1.1 and 1.2 of
[Pei, Continuity at the threshold for one-dimensional percolation heavier than the inverse
square](https://doi.org/10.5281/zenodo.25537922).

## Two large clusters on the line, and isoperimetry on the cube

Open each pair $\{x,y\}$ of integers independently with probability $1-e^{-K_{|x-y|}}$, for any rates $K_1,K_2,\dots\ge0$.
Let $d\ge1$ and $p=1-e^{-K_d}$.

- **Two large clusters.** The probability that $0$ and $d$ lie in different clusters with at least $n$ points each is
  [at most $11/\sqrt{pn}$](../StatMech/Percolation/PowersOfTwo/TwoClusters.lean#L260). Both clusters may be infinite.
- **Two infinite clusters.** If $K_d>0$, then $0$ and $d$ are almost surely
  [not in two different infinite clusters](../StatMech/Percolation/PowersOfTwo/TwoClusters.lean#L275).

The bound is proved for the pairs at distance $d$ in a long interval and averaged over their positions. In any finite network, let
the edges of a set $I$ be open with the same probability $p$, and let no two of them have the same first end or the same second
end. Then [few edges of $I$](../StatMech/Percolation/PowersOfTwo/Separate.lean#L305) join two different large clusters on average. For a cluster $C$ this
compares the number of open edges of $I$ that touch $C$ with $p$ times the number of all edges of $I$ that touch $C$.

- **Cube.** For $A\subseteq\{0,1\}^m$ let $h(x)$ be the number of neighbours of $x$ outside $A$. Then
  [$\sum_{x\in A}\sqrt{h(x)}\ge\sqrt3\,|A|\,(1-|A|/2^m)$](../StatMech/Percolation/PowersOfTwo/Cube.lean#L168).
- **Neighbours.** At least [$\sqrt{3/m}\,|S|\,(1-|S|/2^m)$](../StatMech/Percolation/PowersOfTwo/Cube.lean#L194) points outside $S\subseteq\{0,1\}^m$ have a
  neighbour in $S$, if $m\ge1$.
- **Edges.** At least [$\tfrac{\sqrt3}2\min(|S|,2^m-|S|)$](../StatMech/Percolation/PowersOfTwo/Cube.lean#L221) edges of the cube join $S$ to its complement.

```lean
import StatMech.Percolation.PowersOfTwo.Cube
import StatMech.Percolation.PowersOfTwo.TwoClusters

#check StatMech.Excess.two_clusters_le
#check StatMech.Excess.ae_connected_of_infinite
#check StatMech.Excess.Separate.sum_separate_le
#check StatMech.Excess.sum_sqrt_boundary
#check StatMech.Excess.vertex_boundary
#check StatMech.Excess.edge_boundary
```

These are Lemmas 2.2 and 2.3 of [Pei, Continuity at the threshold for one-dimensional percolation with couplings at the powers of
two](https://doi.org/10.5281/zenodo.25588683). Its Theorem 1.1 is proved in the next two sections. For more general graphs, and if
one of the two clusters is finite, the first bound is part of the two-ghost inequality of
[Hutchcroft](https://doi.org/10.1007/s00440-021-01043-7), whose method goes back to
[Aizenman, Kesten and Newman](https://doi.org/10.1007/BF01219071). The inequality on the cube is due to
[Talagrand](https://doi.org/10.1007/BF01895691) with $\sqrt2$ in place of $\sqrt3$. The constant $\sqrt3$ follows from a result of
[Bobkov and Götze](https://doi.org/10.1007/s004400050225).

## Percolation from one good block, for couplings at the powers of two

Open each pair $\{x,y\}$ of integers independently with probability $1-e^{-K_{|x-y|}}$. For $R,n\ge0$ call $x$ rich if its cluster
inside $[x-R,x+R]$ has at least $n$ points. Fix $c_0,\theta_0>0$ and $Q=2^q$. Then there is a $k_0$ with the following property.
Let $k\ge k_0$ and $k/2<s\le k$, and let $N=2^s$, $L=2^l$ and $D=2^e$ with $Q\le L\le D\le N$ and $k^2L\le4D$. Let $R=\lfloor L/4\rfloor$, and
let $V=\{a+1,\dots,a+D\}$ be such that the points at distance at most $R$ from $V$ lie in $\{1,\dots,N\}$. Suppose that

- $2^jK_{2^j}\,D/N\ge c_0(\log j)^5$ for all $j\ge s$,
- $0$ is rich with probability $\vartheta\ge\theta_0$,
- with probability at least $1-(\log k)^{-1/3}$ some cluster of $\{1,\dots,N\}$ contains all but $\vartheta^2D/(256\,Q)$ of the rich
  multiples of $Q$ in $V$.

Then [there is an infinite cluster](../StatMech/Percolation/PowersOfTwo/Renormalization.lean#L174) with positive probability at $0$. The rates at the other distances are arbitrary.

- **The transition exists.** Let $\sum_nJ_n<\infty$. If $2^jJ_{2^j}\ge c(\log j)^5$ for some $c>0$ and all large $j$, then percolation occurs
  [at the rates $\beta J$ for some $\beta$](../StatMech/Percolation/PowersOfTwo/Renormalization.lean#L329).

A block of $2^{S+r}$ points is made of $2^r$ blocks of $2^S$ points, with $2^r$ at most $(\log S)^2$. The loss of a block is the least
number of rich marked points that a cluster of the block leaves out. If the best clusters of the parts $v$ and $v+2^i$ are joined for
all $v$ and $i$ and at most one part has a large loss, then the loss of the block is
[at most the sum of the losses of its parts and of the marked points in the bad part](../StatMech/Percolation/PowersOfTwo/Merge.lean#L96).
The errors are summable along [suitable levels](../StatMech/Percolation/PowersOfTwo/Scales.lean#L240).

```lean
import StatMech.Percolation.PowersOfTwo.Renormalization

#check StatMech.Excess.theta_pos_of_block
#check StatMech.Excess.exists_theta_pos_of_log_pow
#check StatMech.Excess.Renorm.Base.loss_add_le
#check StatMech.Excess.Renorm.exists_levels
```

These are Lemma 4.2 and Corollary 4.3 of [Pei, Continuity at the threshold for one-dimensional percolation with couplings at the
powers of two](https://doi.org/10.5281/zenodo.25588683). The proof here uses Chebyshev's inequality where the paper uses Hoeffding's.
That percolation occurs for large $\beta$ in the second statement is also contained in a criterion of
[Wang, Li, Chen and Yao](https://arxiv.org/abs/2611.41391).

## Continuity for couplings at the powers of two

Let $J_n\ge0$ with $\sum_nJ_n<\infty$, and open each pair $\{x,y\}$ of integers independently with probability
$1-e^{-\beta J_{|x-y|}}$. Let $\theta(\beta)$ be the probability that the cluster of $0$ is infinite, let $\beta_c$ be the critical
point, and put $\Phi(N)=\sum_{n\ge1}\min(n,N)J_n$. Suppose that for some $\alpha,c>0$

- $2^jJ_{2^j}\ge\alpha j^c$ for all large $j$,
- $\Phi(2^k)\le k^{1+c}/\alpha$ for infinitely many $k$.

Then [$\theta(\beta_c)=0$](../StatMech/Percolation/PowersOfTwo/Main.lean#L76), and $\theta$ is
[continuous at $\beta_c$](../StatMech/Percolation/PowersOfTwo/Main.lean#L89). The first condition alone gives
[$\beta_c>0$ and percolation at some $\beta$](../StatMech/Percolation/PowersOfTwo/Main.lean#L61).

- **Percolation below.** If $\theta(\beta)>0$, then [$\theta(\beta')>0$ for some $\beta'<\beta$](../StatMech/Percolation/PowersOfTwo/Main.lean#L49).
- **Example.** Let $J_{2^j}=(j+1)2^{-j}$, and $J_n=0$ if $n$ is not a power of two. Then
  [$\beta_c>0$, percolation occurs at some $\beta$, and $\theta(\beta_c)=0$](../StatMech/Percolation/PowersOfTwo/Main.lean#L214). Here
  [$n^2J_n$ does not tend to infinity](../StatMech/Percolation/PowersOfTwo/Main.lean#L200), so the results above on kernels heavier than the inverse
  square do not apply.

The proof uses four statements. A point $x$ is rich if its cluster inside $[x-R,x+R]$ has at least $n$ points.

- **Random sites on the cube.** Let $F\subseteq\{0,1\}^m$ contain the points independently, each with probability at least $p_0>0$.
  With probability at least $1-Ce^{-cm}$, for every $B$ with $|B|\le2^m/m^4$
  [some component of $F\setminus B$ contains all but $C2^m/m$ points of $F$](../StatMech/Percolation/PowersOfTwo/CubeSites.lean#L226).
- **One distance.** At rates $K$, the [density of pairs](../StatMech/Percolation/PowersOfTwo/OneDistance.lean#L298) $x,x+d$ in $\{1,\dots,N\}$ that
  are rich, lie in clusters with at least $M_1$ points, and are not joined inside $\{1,\dots,N\}$ is at most
  $4MU+11\sqrt{(2+K_d)/(K_dM)}+n_0/N+(c_K(N)-c_K(n_0))/(NU)$, if $1\le d<N$, $0<U\le K_d/2$, $0<M\le M_1$ and $n_0\le N$. Here
  $c_K(N)=Np_K-q_K(N)$ is the deficit of the excess per vertex, as above.
- **Window.** The point $0$ is rich with probability [at least $\theta-2n\,\Phi(R)/R$](../StatMech/Percolation/PowersOfTwo/Window.lean#L393).
- **Criterion.** If $\theta(\beta)>0$ and there are [good scales](../StatMech/Percolation/PowersOfTwo/Criterion.lean#L32) for infinitely many $k$,
  then [percolation occurs below $\beta$](../StatMech/Percolation/PowersOfTwo/Criterion.lean#L370).

```lean
import StatMech.Percolation.PowersOfTwo.Main

#check StatMech.Excess.theta_critical_eq_zero_of_dyadic
#check StatMech.Excess.continuousAt_theta_critical_of_dyadic
#check StatMech.Excess.critical_pos_of_dyadic
#check StatMech.Excess.exists_lt_theta_pos_of_dyadic
#check StatMech.Excess.theta_critical_twoPowers
#check StatMech.Excess.not_tendsto_twoPowers
#check StatMech.Excess.exists_component_sites
#check StatMech.Excess.splitDensity_le
#check StatMech.Excess.theta_sub_le_rich
#check StatMech.Excess.exists_lt_theta_pos_of_goodScales
```

This is Theorem 1.1 of [Pei, Continuity at the threshold for one-dimensional percolation with couplings at the powers of
two](https://doi.org/10.5281/zenodo.25588683). The four statements are Lemmas 3.1, 5.1 and 5.2 and Proposition 4.1 there.
Theorem 1.2 and Corollary 1.3 of the paper, on regular sequences $2^jJ_{2^j}$, are not formalized.

## Random sites on the cube, with a larger set removed

Let $F\subseteq\{0,1\}^m$ contain the points independently, each with probability at least $p_0>0$, and let $\delta>0$. There are
$\tau>0$ and $m_0$ such that for $m\ge m_0$, with probability at least $1-\exp(-2^{m/2})$, for every $B$ with $|B|\le\tau2^m/m$
[some component of $F\setminus B$ contains all but $\delta2^m$ points of $F$](../StatMech/Percolation/SparseTail/CubeSites.lean#L200).
The set $B$ may depend on $F$, and the probabilities of the points may be different.

A set of a proportion of order $1/m$ cannot cut the cube into two large pieces: about $2^m$ edges have to be destroyed for this, and
a point has only $m$ edges. In the lemma of the last section only $|B|\le2^m/m^4$ is allowed, and the exceptional probability is
$Ce^{-cm}$.

- **McDiarmid's inequality.** Let $x_i$ be independent random variables with values in any measurable spaces, for $i$ in a finite set,
  and let $f(x)$ change by at most $c_i$ if $x_i$ is changed. Then
  [$P(f\ge Ef+t)\le\exp(-2t^2/\sum_ic_i^2)$](../StatMech/Probability/BoundedDifferences.lean#L223) for $t\ge0$. The [exponential moments](../StatMech/Probability/BoundedDifferences.lean#L184) of $f-Ef$ are
  bounded as well.
- **Sets that are not random.** The lemma follows from [a statement about two sets $F$ and $B$](../StatMech/Percolation/SparseTail/CubeCut.lean#L321): it is enough that for all but
  $\tau2^m/m$ points $v$ and all pairs of neighbours of $v$ many paths of length four in $F$ join the two neighbours around $v$.

```lean
import StatMech.Percolation.SparseTail.CubeSites

#check StatMech.Excess.exists_component_sites_of_card_le_div
#check StatMech.Excess.CubeCut.exists_component
#check StatMech.hasSubgaussianMGF_of_bounded_differences
#check StatMech.real_mean_add_le_of_bounded_differences
```

This is Lemma 2.5 of [Pei, Percolation on the integers with regular couplings at the powers of
two](https://doi.org/10.5281/zenodo.25595369). The inequality is due to
[McDiarmid](https://doi.org/10.1017/CBO9781107359949.008).

## Continuity for a heavy tail on few distances

Let $J_n\ge0$ with $\sum_nJ_n<\infty$, and let $\theta(\beta)$, $\beta_c$ and $\Phi(N)=\sum_{n\ge1}\min(n,N)J_n$ be as in the section on
couplings at the powers of two. Let $D_0<D_1<\cdots$ be integers and $J_{D_i}=e^{-g(i)}$ for all large $i$, where $g$ is
nondecreasing. Suppose that [for some $c,A>0$ and all large $i$](../StatMech/Percolation/SparseTail/Parameters.lean#L35)

- $D_{i+1}\ge i^4D_i$,
- $c\sqrt i\le g(i)\le Ai$ and $g(i+1)\le g(i)+A$,
- $\Phi(N)\le i^Ae^{-g(i)}N$ for some integer $N$ with $iD_i\le N\le D_{i+1}/4$.

Then [$\theta(\beta_c)=0$](../StatMech/Percolation/SparseTail/Main.lean#L202), and $\theta$ is
[continuous at $\beta_c$](../StatMech/Percolation/SparseTail/Main.lean#L215). Also
[$\beta_c>0$, and percolation occurs at some $\beta$](../StatMech/Percolation/SparseTail/Main.lean#L188). Except through $\Phi$, nothing is assumed about the
couplings at other distances.

- **Percolation below.** If $\theta(\beta)>0$, then [$\theta(\beta')>0$ for some $\beta'<\beta$](../StatMech/Percolation/SparseTail/Main.lean#L55).
- **Example.** Let $J_n=2^{-i}$ if $n=2^{2^i}$ with $i\ge0$, and $J_n=0$ for all other $n$. Then
  [$\beta_c>0$, percolation occurs at some $\beta$, and $\theta(\beta_c)=0$](../StatMech/Percolation/SparseTail/Main.lean#L381). The results above do not
  apply: $n^2J_n$ [does not tend to infinity](../StatMech/Percolation/SparseTail/Main.lean#L373), and $J_{2^j}=0$
  [for infinitely many $j$](../StatMech/Percolation/SparseTail/Main.lean#L357).

The proof uses four statements. A point $x$ is rich if its cluster inside $[x-R,x+R]$ has at least $n$ points.

- **Renormalization.** Take an interval with a finite list of marked points, each with an event that depends on the pairs inside the
  interval. The marked points may be very few compared with the length. Suppose that, with high probability, one cluster contains
  almost all marked points whose event occurs, and that in two copies of the interval a positive proportion of the events occur in
  both. If the number of marked points times the coupling at $D_{j+t}$ is at least $Ge^{-At}$ for all $t\ge0$, with $G$ large, then
  [there is an infinite cluster](../StatMech/Percolation/SparseTail/Renormalization.lean#L424).
- **One cluster in a cube.** Map $\{0,1\}^k\times\{0,1\}^m$ to $\{1,\dots,N\}$ by $(u,z)\mapsto y+1+\sum_iu_iF_i+\sum_jz_jE_j$. If there are
  few defective points and few split pairs on average, then for some $y$
  [one cluster contains almost all rich points of the cube](../StatMech/Percolation/SparseTail/Cube.lean#L296) with high probability.
- **Split pairs.** Call $x,x+d$ a split pair if both points are rich and lie in clusters with at least $M$ points, and are not joined
  inside $\{1,\dots,N\}$. Let $Q$ be a set of points $x$ for which $x$ and $x+d$ have distance at least $W$ from the ends, and let
  $p$ be the probability that a pair of length $d$ is open. If $pM\ge1$, then the
  [mean number of $x\in Q$ with a split pair](../StatMech/Percolation/SparseTail/SplitPairs.lean#L91) is at most $11N/\sqrt{pM}+4|Q|M\,\Phi(W)/W$.
- **Choice of the scale.** Let $m(r)$ be a certain integer of order $\log\log r$. For every $\kappa>0$ there are arbitrarily large $r$
  such that the size of the cluster of $0$ lies between $r^{-A-1}e^{g(r-m(r))}$ and $r^8e^{g(r)}$
  [with probability at most $\kappa/(\sqrt r\,m(r))$](../StatMech/Percolation/SparseTail/Scales.lean#L330).

```lean
import StatMech.Percolation.SparseTail.Main

#check StatMech.Excess.SparseTail
#check StatMech.Excess.theta_critical_eq_zero_of_sparseTail
#check StatMech.Excess.continuousAt_theta_critical_of_sparseTail
#check StatMech.Excess.critical_pos_of_sparseTail
#check StatMech.Excess.exists_lt_theta_pos_of_sparseTail
#check StatMech.Excess.theta_critical_doublePowers
#check StatMech.Excess.Marks.theta_pos
#check StatMech.Excess.SparseCube.exists_position
#check StatMech.Excess.SplitPairs.sum_split_le
#check StatMech.Excess.TailScales.frequently_scale
```

This is Theorem 1.3 of [Pei, Continuity for one-dimensional percolation with irregular couplings heavier than the inverse
square](https://doi.org/10.5281/zenodo.25610510). The first two statements correspond to Lemma 7.3 and Proposition 7.4 there. The
bound for the pairs is proved with [the bound for two large clusters](../StatMech/Percolation/PowersOfTwo/TwoClusters.lean#L260). The next
section has Theorems 1.1 and 1.2.

## Continuity for irregular couplings

Let $J_n\ge0$ with $\sum_nJ_n<\infty$ and $n^2J_n\to\infty$, and let $\theta(\beta)$, $\beta_c$ and $\Phi(N)=\sum_{n\ge1}\min(n,N)J_n$ be as in the
section on couplings at the powers of two. Suppose that for some $C$ and $\varepsilon>0$ there are integers $1\le D<N$, with $N$ arbitrarily
large, [such that](../StatMech/Percolation/Irregular/Crossing.lean#L391)

- $\sum_{n>D}\min(n,N)J_n\le(\log N)^C$, and
- $D\,\Phi(D)^3\exp\bigl((\log N)^\varepsilon\bigr)\le N$.

Then [$\theta(\beta_c)=0$](../StatMech/Percolation/Irregular/General.lean#L430), and $\theta$ is
[continuous at $\beta_c$](../StatMech/Percolation/Irregular/General.lean#L445). Nothing is assumed about the regularity of $J$. That
$0<\beta_c<\infty$ holds [for all heavier kernels](../StatMech/Percolation/HeavierKernels/LayerMain.lean#L31).

- **Percolation below.** If $\theta(\beta)>0$, then [$\theta(\beta')>0$ for some $\beta'<\beta$](../StatMech/Percolation/Irregular/General.lean#L411).
- **Dense blocks.** If $\theta(\beta)>0$, then at arbitrarily large lengths an interval has
  [an internal cluster of positive density](../StatMech/Percolation/Irregular/General.lean#L193) with probability bounded below.

The two conditions hold in the following cases.

- **Bounded by a power of the logarithm.** $\Phi(N)\le(\log N)^C$ for infinitely many $N$. This is [the case $D=1$](../StatMech/Percolation/Irregular/Crossing.lean#L397). It is enough that
  [$n^2J_n\le(\log n)^c$ for all large $n$](../StatMech/Percolation/Irregular/Sparse.lean#L83).
- **Sparse spikes.** Let $n^2J_n\le(\log n)^C$ for all large $n$ outside a set $S$, and let $J_n\le n^{-1+o(1)}$ on $S$. Suppose that $n\ge m^{1+a}$ for all
  $m<n$ in $S$, with a constant $a>0$. [Then $\theta(\beta_c)=0$](../StatMech/Percolation/Irregular/SparseSpikes.lean#L247).
- **Larger spikes.** For $0<\sigma<1$ with $1+3\sigma<(1+a)(1-\sigma)$ the bound on $S$ can be replaced by
  [$J_n\le n^{-1+\sigma}$](../StatMech/Percolation/Irregular/SparseSpikes.lean#L94).

For example, let $J_n=n^{-2}\log\log n$, except that $J_n=(\log_2n)^c/n$ at the distances $n=2^{2^i}$ with $i\ge1$. Then
[$0<\beta_c<\infty$ and $\theta(\beta_c)=0$](../StatMech/Percolation/Irregular/Examples.lean#L125) for every $c>0$. The same holds for
[$J_n=n^{-1+\sigma}$ at these distances](../StatMech/Percolation/Irregular/Examples.lean#L157) if $0<\sigma<1/5$. In both examples $J_1=J_2=0$.

The proof goes from short blocks to long ones, doubling the length each time. A point $x$ is rich if its cluster inside $[x-R,x+R]$
has at least $n$ points. The loss of a block is the number of its rich points outside its largest cluster, divided by its length.
Here clusters are those inside a longer interval around the block.

- **Regular blocks.** Except with a small probability, [all dyadic parts of a block](../StatMech/Percolation/Irregular/Regularity.lean#L186) contain the right number
  of rich points, up to one percent.
- **Lowest level.** The mean loss of short blocks is small, because [few pairs of points](../StatMech/Percolation/Irregular/Pairs.lean#L83) lie in different large clusters
  and few points have a cluster of intermediate size. [The bound](../StatMech/Percolation/Irregular/Base.lean#L143) averages over the positions of the block.
- **Large couplings.** A small cluster that leaves a long interval by edges of length at most $D$ must pass many places where larger
  clusters have a positive density, and it has [few contacts](../StatMech/Percolation/Irregular/Contacts.lean#L179) with these. Let $\theta(\beta)>0$, and let $D$ be large, $M\ge4D$ and
  $U\ge\max(1,\Phi(4X))$. The probability that $0$ has a cluster of at least $n$ points, but fewer than $n$ of them connected to $0$ inside $[-4X,4X]$, is
  [at most](../StatMech/Percolation/Irregular/Constants.lean#L119)

  $$
  \frac CX\Bigl(MU+n\sum_{d>D}\min(d,4X)J_d+n\,\Phi(D)\sqrt{D/M}\Bigr)
  $$

  if $X\ge Cn$, with a constant $C$ that depends only on $\beta J$.
- **One level.** Let $\delta$ be a bound for the mean loss at the lengths below $2^{i+1}$, except the shortest ones. If $n^2J_n$ is larger than a constant
  $\beta_0(\varepsilon)$, then the mean loss at the length $2^{i+1}$ is
  [at most $(1+\varepsilon)\delta$](../StatMech/Percolation/Irregular/Scale.lean#L184), up to an error that does not matter. Two halves with
  small loss that are not joined give a union of clusters that divides a whole chain of nested blocks, and this is unlikely.
- **Weighted vertices.** Give the vertices $x$ of a finite network weights $\nu(x)\ge0$, and let $I$ be a set of edges for which the
  probabilities of the edges at each $x$ add up to at most $\kappa\nu(x)$. For $0<h\le\kappa$, the edges of $I$ between different clusters
  $A,B$, counted with their probability and the factor $(1-e^{-h\nu(A)})(1-e^{-h\nu(B)})$, have a mean sum
  [of at most $3\sqrt{\kappa h}\sum_x\nu(x)$](../StatMech/Percolation/Irregular/Weighted.lean#L309).

```lean
import StatMech.Percolation.Irregular.Examples

#check StatMech.Excess.GoodStretches
#check StatMech.Excess.theta_critical_eq_zero_of_goodStretches
#check StatMech.Excess.continuousAt_theta_critical_of_goodStretches
#check StatMech.Excess.exists_lt_theta_pos_of_goodStretches
#check StatMech.Excess.theta_critical_eq_zero_of_crossing_le
#check StatMech.Excess.SparseSpikes
#check StatMech.Excess.theta_critical_eq_zero_of_sparseSpikes
#check StatMech.Excess.continuousAt_theta_critical_of_sparseSpikes
#check StatMech.Excess.theta_critical_spikes
#check StatMech.Excess.theta_critical_spikes_log
#check StatMech.Excess.theta_critical_spikes_rpow
#check StatMech.Excess.Weighted.sum_gap_le
#check StatMech.Excess.sum_separate_le_of_degree
```

These are Theorems 1.1 and 1.2 of [Pei, Continuity for one-dimensional percolation with irregular couplings heavier than
the inverse square](https://doi.org/10.5281/zenodo.25610510), with the examples after them. In the paper the lower bound for $n^2J_n$ grows with
the scale. Here it is a constant that depends on $\theta(\beta)$, $C$ and $\varepsilon$. The proof for $D=1$ is
[written out separately](../StatMech/Percolation/Irregular/Crossing.lean#L322).

## One infinite cluster without invariance in one direction

Consider percolation on $\mathbb Z^k\times\mathbb N$ with nearest-neighbour edges, $k\ge1$, and call the last coordinate the
height. The law of the open edges is invariant under horizontal translations. Nothing is assumed about how it depends on the
height. If there is $\delta>0$ such that every edge is open with conditional probability at least $\delta$ given all other
edges, then there is almost surely [at most one infinite cluster](../StatMech/Percolation/HalfSpace/Uniqueness.lean#L156). No assumption is made about closing edges.

- **Weaker condition.** It is enough that every edge can be open whatever happens elsewhere, and that this holds
  [uniformly for the horizontal edges at infinitely many heights](../StatMech/Percolation/HalfSpace/Uniqueness.lean#L142).
- **Independent edges.** Let the edge $e$ be open with probability $p_e>0$, where $p$ is invariant under horizontal
  translations. If $p_e\ge\delta>0$ for the horizontal edges at infinitely many heights, then there is
  [at most one infinite cluster](../StatMech/Percolation/HalfSpace/Uniqueness.lean#L171).
- **Full space.** On $\mathbb Z^k\times\mathbb Z$ the [same holds](../StatMech/Percolation/HalfSpace/TwoSided.lean#L126) if these heights are unbounded above and below,
  for example in [layered media](../StatMech/Percolation/HalfSpace/TwoSided.lean#L156).
- **Colours.** Colour the sites at random, with a law that is invariant under horizontal translations. If every site has the
  colour $a$ with conditional probability at least $\delta>0$ given all other sites, then there is almost surely
  [at most one infinite cluster of the colour $a$](../StatMech/Percolation/HalfSpace/Colour.lean#L24).
- **Half-plane.** Let $k=1$, and let this hold for each of finitely many colours. Then there is almost surely at most one infinite
  one-colour cluster [for all colours together](../StatMech/Percolation/HalfSpace/AllColours.lean#L113). A path of one colour between two bottom sites
  [encloses the sites between them](../StatMech/Percolation/HalfSpace/Parity.lean#L139), which is proved by counting crossings modulo two.
- **Other graphs.** The proof works on $\mathbb Z^k\times Y$ for every countable $Y$ with [infinitely many disjoint cuts of bounded
  size](../StatMech/Percolation/HalfSpace/Cuts.lean#L165),
  and [likewise for one colour](../StatMech/Percolation/HalfSpace/Cuts.lean#L194).

A finite set is a trifurcation set if it is connected by open edges and its removal leaves at least three infinite pieces of one
cluster. The main step shows that there are
[no trifurcation sets](../StatMech/Percolation/HalfSpace/Core.lean#L204), for every random subgraph that is invariant under horizontal translations and in which
horizontal cubes can be opened uniformly. If trifurcation sets exist near the bottom, then their removal leaves
[as many infinite pieces](../StatMech/Percolation/HalfSpace/Pieces.lean#L33) as there are disjoint ones. Most of these pieces reach every height, so at each height
[many cubes meet three of them](../StatMech/Percolation/HalfSpace/Count.lean#L110). After opening, these cubes are trifurcation sets, and over many heights there are more
of them than [the boundary of the region allows](../StatMech/Percolation/HalfSpace/Count.lean#L171).

```lean
import StatMech.Percolation.HalfSpace.AllColours
import StatMech.Percolation.HalfSpace.TwoSided

#check StatMech.HalfSpace.ae_atMostOne
#check StatMech.HalfSpace.ae_atMostOne_of_heights
#check StatMech.HalfSpace.ae_atMostOne_independent
#check StatMech.HalfSpace.TwoSided.ae_atMostOne_of_heights
#check StatMech.HalfSpace.TwoSided.ae_atMostOne_independent
#check StatMech.HalfSpace.ae_atMostOne_colour
#check StatMech.HalfSpace.ae_atMostOne_all_colours
#check StatMech.HalfSpace.not_infiniteAt_between
#check StatMech.HalfSpace.ae_atMostOne_of_cuts
#check StatMech.HalfSpace.ae_atMostOne_colour_of_cuts
#check StatMech.HalfSpace.ae_twoEnds_of_cuts
```

This is Theorem 1 of [Pei, Uniqueness of the infinite cluster without invariance in one
direction](https://doi.org/10.5281/zenodo.25604335), under the condition on single edges or sites stated there, and part (i) of its
Theorem 3 with a uniform lower bound for all colours. The item on other graphs is the nearest-neighbour case of its Theorem 8. Part (ii)
of Theorem 3, on dual clusters, and the example in Theorem 2 are not formalized. With invariance in all
directions the theorem is due to [Burton and Keane](https://doi.org/10.1007/BF01217735). For edges the
theorem here can also be derived from [Hutchcroft and Pan, Theorem 3.1](https://arxiv.org/abs/2409.12283) with an argument of
[Gunaratnam, Panagiotis, Panis and Severo, proof of Lemma 3.7](https://arxiv.org/abs/2501.05353), who count branching boxes at many
heights.

## Minimal cuts and spanning trees of the integer lattice

For $d\ge2$ put

$$
h_d=\int_{[0,1]^d}\log\Bigl(2d-2\sum_{i=1}^d\cos2\pi x_i\Bigr)\,dx,\qquad \kappa_d=\frac{h_d}{d-1} .
$$

Write $\tau(H)$ for the number of spanning trees of a finite connected graph $H$ and $b(H)=|E|-|V|+1$. A finite minimal
cut is a finite set $C$ of edges of $\mathbb Z^d$ that consists of all edges between two connected complementary sets of
vertices.

- **Spanning trees.** Every finite connected subgraph of $\mathbb Z^d$ satisfies
  [$\tau(H)\ge e^{\kappa_db(H)}$](../StatMech/Percolation/CutCount.lean#L37), and
  [no larger constant works](../StatMech/Percolation/CutCount.lean#L42).
- **Cuts.** For every edge $e$ and every finite family of finite minimal cuts $C\ni e$,
  [$\sum_Ce^{-\kappa_d(|C|-1)}\le1/d$](../StatMech/Percolation/CutCount.lean#L62). So at most
  [$d^{-1}e^{\kappa_d(m-1)}<(2d)^{m/(d-1)}$](../StatMech/Percolation/CutCount.lean#L69) of them have $m$ edges. This is the number that
  enters Peierls arguments.
- **Cubes.** The cube with side $n$ has [$e^{h_dn^d+o(n^d)}$](../StatMech/Percolation/CutCount/TreeEntropy.lean#L70) spanning trees.

```lean
import StatMech.Percolation.CutCount

#check StatMech.CutCount.treeBound_slope
#check StatMech.CutCount.TreeBound.le_slope
#check StatMech.CutCount.sum_cuts_le
#check StatMech.CutCount.card_cuts_le
#check StatMech.CutCount.tendsto_log_treeCount_cube
```

The number of spanning trees is the [squared covolume](../StatMech/Percolation/CutCount/TreeGrid.lean#L344) of the lattice of integral cycles, and the
squared covolume is [submodular](../StatMech/Percolation/CutCount/LatticeSubmodular.lean#L80). If the inequality failed, a smallest
space of cycles that violates it, together with its images under translations and permutations of the coordinates,
would violate it by an amount of the order of the volume. [Bounds for such symmetric
spaces](../StatMech/Percolation/CutCount/LatticeInvariant.lean#L151) exclude this. The cut count follows
[from the spanning tree inequality](../StatMech/Percolation/CutCount/CutSum.lean#L192) by removing one side of a cut from each of many
disjoint cubes.

Two general results are proved on the way: the [Cauchy–Binet formula](../StatMech/Percolation/CutCount/TreeCauchyBinet.lean#L44) and the
[matrix-tree theorem](../StatMech/Percolation/CutCount/TreeMatrix.lean#L306) for finite simple graphs.

These are Theorems 1.1 and 1.2 of
[Pei, Counting cuts of the cubic lattice with spanning trees](https://doi.org/10.5281/zenodo.25537665), which proves them
with torus determinants and Mahler measures. For the vertices and edges on and inside a closed loop in
$\mathbb Z^2$ the spanning tree inequality is a theorem of [Tapp](https://arxiv.org/abs/2109.05987).

### Infinite cuts

An infinite cut consists of the edges between a set $A\subset\mathbb Z^d$ and its complement, both connected, when there
are infinitely many of them. Let $c>0$ and let $X$ be a random subset of $\mathbb Z^d$. Suppose that for every finite set $L$
of oriented edges, on distinct underlying edges, all tails lie in $X$ and all heads outside $X$ with probability at most
$e^{-(\kappa_d+c)|L|}$. Then [almost surely there is no infinite cut](../StatMech/Percolation/InfiniteCuts.lean#L34) whose edges all lead
from a point of $X$ in $A$ to a point outside $X$ in $A^c$.

The proof counts the possible parts of $A$ in a cube. Fix the part in the outer layer, with $\ell$ boundary edges there.
[At most $2^\ell e^{\kappa_dm}$](../StatMech/Percolation/InfiniteCuts/FoldCount.lean#L115) sets in the cube have this part, $m$ boundary edges in the cube, and
each point of the cube joined to the outer layer on its own side. To see this, reflect one such set into each cell of a
large cube and apply the spanning tree inequality to the
[edges that the glued set does not split](../StatMech/Percolation/InfiniteCuts/FoldGraph.lean#L84), together with those in the outer layers. For
every infinite cut, [infinitely many cubes](../StatMech/Percolation/InfiniteCuts/ScaleGood.lean#L173) of side $2n+1$ have $\ell\le(d+1)m/n$, so the factor $2^\ell$ is
negligible and a union bound applies.

```lean
import StatMech.Percolation.InfiniteCuts

#check StatMech.CutCount.ncard_sides_le
#check StatMech.CutCount.ae_no_infinite_cut
```

This is Theorem 6.1 of the same paper, whose proof uses the uniform spanning tree of large tori.

## Arboreal gas and effective conductance

The arboreal gas on a finite multigraph is the random forest $F$ with probability proportional
to $\prod_{e\in F}y_e$. For any weights $y_e\ge0$ and distinct vertices $u$ and $v$,
[`forestLinkProb_le`](../StatMech/Finite/ArborealGas.lean#L315) proves

$$
\Pr(u\text{ and }v\text{ lie in the same tree})\le\frac{1}{1+R_y(u,v)},
$$

where $R_y$ is the [effective resistance](../StatMech/Finite/Conductance.lean#L37) of the same edges with
conductances $y$. Loops and parallel edges are allowed.
[Equality](../StatMech/Finite/ArborealGas.lean#L360) holds exactly when every path of positive weight from $u$ to $v$ is
a single edge.

The bound follows from an [exact identity](../StatMech/Finite/ArborealGas.lean#L270): the odds are the
conditional mean, given that $u$ and $v$ lie in different trees, of the effective conductance inside the
union of those two trees. It also holds at each fixed number of edges. The proof moves one edge of the
path from $u$ to $v$ out of the forest, so it needs no matrix-tree theorem.

```lean
import StatMech.Finite.ArborealGas

open StatMech.Network
#check forestLinkProb_le
#check forestLinkProb_eq_iff
#check sum_linked_eq
#check sum_linked_card_eq
```

[Pei, An effective-conductance bound for the arboreal gas](https://doi.org/10.5281/zenodo.24047743)

## Blue clusters on the integer lattice

Sample independent fair signs on the edges of a periodic torus. At fixed signs,
draw two independent zero-field replicas. An edge satisfied in both replicas turns
blue with probability $1-e^{-4\beta}$, independently conditional on the replicas
and signs. The [finite law](../StatMech/CMR/Annealed.lean) normalizes the replicas
separately for each disorder realization. The [limit](../StatMech/CMR/TwoClusters.lean#L24-L31)
retains the overlap signs and blue graph, with the period tending to infinity.

* **Existence.** [The one-attempt coupling](../StatMech/Percolation/OneAttempt.lean)
  uses a conditional lower bound only off the star of a fresh target. The
  [CMR bound](../StatMech/CMR/BlueExploration.lean) permits exterior observations
  and prescribing the root sign. [Walk collisions](../StatMech/Percolation/WalkCollision.lean)
  and a [second moment estimate](../StatMech/Percolation/PathMoment.lean#L310)
  give a finite path with probability at least $1/2$. For any observation window,
  a fixed forward orthant avoids it. The [escape estimate](../StatMech/CMR/Existence.lean)
  in that orthant passes to the limit and gives almost-sure percolation of each sign.
* **Uniqueness.** [Filling a box](../StatMech/CMR/BoxFilling.lean) joins the exterior
  arms of the chosen sign. [Counting disjoint encounters](../StatMech/Percolation/Encounter.lean)
  and [stationarity](../StatMech/CMR/TorusStationary.lean) rule out three arms
  that remain separated after removing a filled box. The
  [label-class argument](../StatMech/CMR/Coalescence/Lattice.lean) also rules
  out two infinite components of one label, without assuming ergodicity.

This proves a fair-sign case of the high-dimensional existence result in
[Theorem 1.1(i)](https://arxiv.org/abs/2609.22301) and the blue component
count in [Theorem 1.9(b)](https://arxiv.org/abs/2605.17338).
For $d\ge768$, the [sufficient inverse-temperature interval](../StatMech/CMR/BlueInterval.lean#L93-L116)
$[6/d,1/\sqrt{21d}]$ has positive length. At every point of the interval the
probability for a given vertex and a prescribed sign is at least $1/6$.
The sharp asymptotic threshold and the grey and red conclusions are outside
these declarations.

```lean
import StatMech.CMR.BlueInterval

open StatMech.CMR.Torus
#check exists_periodicLimit
#check PeriodicLimit.unique
#check PeriodicLimit.percolation_interval
#check PeriodicLimit.exactly_two_interval
#check exists_exactly_two_interval
```

### Overlap order and the two densities

Let $Q$ be the spatial average of the overlap and $D$ the density of positive minus the density
of negative infinite blue clusters. In every periodic limit, for $d\ge1$ and $0<\beta<\infty$,
[`order_imbalance`](../StatMech/CMR/OrderImbalance.lean#L41) proves
$\mathbb E[QD]\ge\coth(2d\beta)\,\mathbb E[Q^2]$ and
$\mathbb E[D^2]\ge\coth^2(2d\beta)\,\mathbb E[Q^2]$. So overlap order
[forces the two densities to differ](../StatMech/CMR/OrderImbalance.lean#L59) with positive probability.
Both averages are [mean-square limits over cubes](../StatMech/CMR/OrderImbalance/Averages.lean#L203) and may be random.

This compares two second moments. It does not show overlap order at any temperature. The converse
direction is proved only from [abstract data](../StatMech/CMR/Comparison.lean).

```lean
import StatMech.CMR.OrderImbalance

open StatMech.CMR.OrderImbalance
#check order_imbalance
#check imbalance_pos
#check order_imbalance_of_tendsto
```

### Mass transport

[`StatMech.MassTransport.balance`](../StatMech/Percolation/MassTransport.lean#L46)
equates expected outgoing and incoming mass for a stationary action of a
countable additive group. It allows infinite expectations. The same module
rules out a finite, nonempty equivariant set of marks in an infinite class.
The CMR uniqueness proof uses the encounter count directly, so this tool
is available independently.

## Random clusters with cluster weight below two

Let $d\ge3$ and $1\le q<2$. Let the couplings $J(x,y)\ge0$ on $\mathbb Z^d$ be invariant under translations and of finite range, and
suppose that they connect the lattice. In the random-cluster measure at $\beta$ the edge $xy$ has the activity $e^{\beta J(x,y)}-1$. Let
$\theta^1(\beta)$ and $\theta^0(\beta)$ be the probabilities of an infinite cluster at a given vertex in the wired and in the free measure,
and let $\beta_c$ be [the infimum of all $\beta$ with $\theta^1(\beta)>0$](../StatMech/FK/Continuity/Critical.lean#L33).

- **Critical point.** [$\theta^1(\beta_c)=0$](../StatMech/FK/Continuity/Critical.lean#L124), and therefore [$\theta^0(\beta_c)=0$](../StatMech/FK/Continuity/Critical.lean#L135).
- **Continuity.** $\theta^1$ is [continuous at $\beta_c$](../StatMech/FK/Continuity/Critical.lean#L147).
- **Existence of the transition.** For every $q\ge1$ and $d\ge2$ the critical point is [positive](../StatMech/FK/Continuity/Interval.lean#L133) and [finite](../StatMech/FK/Continuity/Interval.lean#L114), and
  $\theta^1(\beta)>0$ [for every $\beta>\beta_c$](../StatMech/FK/Continuity/Interval.lean#L153). The proof compares with independent percolation. Couplings that connect the
  lattice are positive for [two linearly independent vectors](../StatMech/FK/Continuity/Interval.lean#L55), and the edges along them
  [contain a planar percolation](../StatMech/Percolation/LongRange/Directions.lean#L118).
- **From below.** If $\theta^1(\beta')=0$ for all $\beta'<\beta$, then [$\theta^1(\beta)=0$](../StatMech/FK/Continuity/Critical.lean#L49).
- **Nearest neighbors.** For the edge parameter $p=1-e^{-\beta}$ the critical value satisfies $0<p_c<1$, and $\theta^1$
  [vanishes and is continuous at $p_c$](../StatMech/FK/Continuity/Nearest.lean#L274). For every $q\ge1$ and $d\ge2$ the critical point is
  [positive and finite](../StatMech/FK/Continuity/Nearest.lean#L207).

For nearest neighbors and $1<q<2$ this is Theorem 1.1 of W. Wu and S. Yang, [*Continuity of the phase transition for the
random-cluster model with 1 < q < 2*](https://arxiv.org/abs/2612.37386), and the method is theirs. For independent percolation, $q=1$,
[`Kernel.main`](../StatMech/Percolation/LongRange/Main.lean#L53) gives $\theta(\beta_c)=0$ for nearest neighbors in every dimension $d\ge2$ by a different
method.

Both probabilities are [defined through finite volumes](../StatMech/FK/Separation/Volume.lean#L76). That they equal the probabilities in the infinite-volume
measures is standard. It is proved here only [for $q=1$](../StatMech/FK/Continuity/Independent.lean#L222), where $\theta^1(\beta)$ is the probability of an infinite cluster in
independent percolation, for every summable kernel.

Wu and Yang work with the free measure in infinite volume below the critical point. The proof here runs on the tori
$(\mathbb Z/N)^d$, so no infinite-volume measure occurs.

- **Tori and boxes.** For large $N$ the law on the torus [dominates the free law on a given box](../StatMech/FK/Continuity/Torus.lean#L190). An arm from $x$ to the
  outside of the box is on the torus [at most as likely as in the wired box](../StatMech/FK/Continuity/Torus.lean#L179).
- **Two large clusters in one tile.** Let $H_1,\dots,H_m$ be disjoint sets of vertices of a finite graph $(V,E)$, each connected by a set $T_i$ of
  edges inside it. Let $v_e$ be the activities, $n\ge1$, and let $D_i$ be the event that two distinct clusters with at least $n$ vertices
  meet $H_i$. For every $q\ge1$,

  $$
  \sum_i\mathbb P(D_i)\prod_{e\in T_i}\frac{v_e}{v_e+q}\le\frac{2|V|}{\sqrt n} .
  $$

  [This](../StatMech/FK/Continuity/TwoLarge.lean#L271) is a form of their Lemma 3.1 for all tiles at once. Its proof replaces the conditional FKG inequality by an
  [exact identity](../StatMech/FK/Continuity/Resample.lean#L198) for the effect of opening all edges of $T_i$.
- **Scales.** The [separation inequality](../StatMech/FK/Separation.lean#L317) carries this bound from neighboring tiles to tiles
  [at distances up to $2^j$](../StatMech/FK/Continuity/Scales.lean#L154). In dimension $d\ge3$ the errors are summable over the scales. So below $\beta_c$ the probability that a cluster with $n_0$
  vertices meets a given set is [at most $1-\delta/2$](../StatMech/FK/Continuity/Scales.lean#L368), where $\delta$ depends only on $q$, and $n_0$ does not
  depend on $\beta\in[\beta_c/2,\beta_c)$. This holds for all large $N$.
- **The critical point.** This passes to $\beta_c$ in finite boxes by continuity. A cluster that reaches the outside of a large box
  [first leaves a smaller one](../StatMech/FK/Continuity/Boxes.lean#L193). This gives $\theta^1(\beta_c)\le(1-\eta)\,\theta^1(\beta_c)$ with $\eta>0$.

```lean
import StatMech.FK.Continuity.Interval

open StatMech.Network
#check wiredTheta_critical_eq_zero
#check freeTheta_critical_eq_zero
#check continuousAt_wiredTheta_critical
#check wiredTheta_eq_zero_of_forall_lt
#check edgeTheta_critical
#check wiredCritical_nearest_pos
#check wiredCritical_pos
#check wiredTheta_pos_of_critical_lt
#check wiredTheta_one
#check sum_twoLarge_le
#check wiredArm_le_mul
```

Couplings of infinite range are not treated, and neither is uniqueness of the infinite-volume measure at $\beta_c$.

### Two dimensions

For $d=2$ and $1\le q<2$ the same holds for all couplings on $\mathbb Z^2$ that are invariant under translations, of finite range, and connect the
lattice. No reflection or rotation symmetry is assumed.

- **Critical point.** [$\theta^1(\beta_c)=0$](../StatMech/FK/Plane/Critical.lean#L53), and therefore [$\theta^0(\beta_c)=0$](../StatMech/FK/Plane/Critical.lean#L67).
- **Continuity.** $\theta^1$ is [continuous at $\beta_c$](../StatMech/FK/Plane/Critical.lean#L79).
- **Percolation below.** If $\theta^1(\beta)>0$, then [$\theta^0(\beta')>0$ for some $\beta'<\beta$](../StatMech/FK/Plane/Critical.lean#L31).

For the lattice $\mathbb Z^2$, the first item is part of Theorem 2 of [*The critical random-cluster model on transitive graphs with cluster weight below
two*](https://doi.org/10.5281/zenodo.25620835), and the last item is Theorem 21 there. Theorem 2 also says that $0<\beta_c<\infty$ and that the free and the
wired measure are equal at $\beta_c$. The first is [proved here too](../StatMech/FK/Continuity/Interval.lean#L133), and the second is not. The proof starts from
$\theta^1(\beta)>0$ and finds an infinite cluster at a smaller parameter. It uses probabilities in finite volumes only.

- **Arms and uniqueness.** By an inequality of Wu and Yang, a large box is likely to be joined to [the boundary of every finite domain around
  it](../StatMech/FK/Plane/Arm.lean#L151). Two clusters that leave a much larger box around it are [likely to be joined inside](../StatMech/FK/Plane/Unique.lean#L242).
- **Domains of polynomial size.** The [separation inequality](../StatMech/FK/Plane/Chain.lean#L43) and the bound for two large clusters near one point give
  [connections over a distance of at least $2n$](../StatMech/FK/Plane/Chain.lean#L227) in a box of radius $54n^3$. So a large box is likely to be joined to
  [the left or the right side](../StatMech/FK/Plane/Side.lean#L55) of a rectangle of width $2n$ and height $108n^3$.
- **Two directions.** Comparing the places of these exits at two scales gives a connection to [a point at a horizontal distance of order
  $n$](../StatMech/FK/Plane/Direction.lean#L287). Many copies of a domain [amplify](../StatMech/FK/Plane/Amplify.lean#L200) the vertical connections. At infinitely many scales this gives
  [connections in both directions](../StatMech/FK/Plane/Two.lean#L342).
- **Crossings.** They give the [crossings of long rectangles](../StatMech/FK/Plane/Start.lean#L169) at one scale. If the crossings at a scale $U$ fail with a small probability
  $\chi$, then those at the scale $mU$ fail with probability [of order $\chi^2$](../StatMech/FK/Plane/Growth.lean#L162). The crossings at all larger scales form
  [an infinite staircase](../StatMech/FK/Plane/Staircase.lean#L315).
- **A smaller parameter.** The condition at the first scale concerns finite graphs, so it [still holds at some
  $\beta'<\beta$](../StatMech/FK/Plane/Start.lean#L197).

Paths that cross in the plane need not meet, since the edges can be long. The [gluing lemma](../StatMech/FK/Domains/Glue.lean#L162) below joins them.

```lean
import StatMech.FK.Plane.Critical

open StatMech.Network
#check exists_lt_freeTheta_pos_two
#check wiredTheta_critical_eq_zero_two
#check freeTheta_critical_eq_zero_two
#check continuousAt_wiredTheta_critical_two
```

### Gluing

Let the vertices of a finite graph lie in a metric space. Let $A_0\subseteq D_A$, $B_1\subseteq D_B$ and $B_2$ be sets of vertices, and let
$D\supseteq D_A\cup D_B$. Suppose that an event $P$ forces the cluster of $A_0$ in $D_A$ to come within one edge length of every connected set in $D_B$
that meets $B_1$ and $B_2$. Under [local conditions on the graph](../StatMech/FK/Gluing/Few.lean#L25), for every $q\ge1$,

$$
\mathbb P\bigl(B_1\leftrightarrow B_2\text{ in }D_B,\ A_0\not\leftrightarrow B_1\text{ in }D\bigr)\le4\,\mathbb P(P^c)^{\kappa} .
$$

[This](../StatMech/FK/Gluing/Bound.lean#L127) is Lemma 5 of [*The critical random-cluster model on transitive graphs with cluster weight below
two*](https://doi.org/10.5281/zenodo.25620835). The exponent $\kappa>0$ depends only on $q$, on two bounds for the activities, and on the number of edges
near a vertex.

- **Random order.** Every vertex gets an independent random order of its neighbors. This order selects [one smallest open path](../StatMech/FK/Gluing/Least.lean#L104) from $B_1$ to
  $B_2$. Let $K$ be the set of the vertices that are joined to $A_0$ in $D_A$ without coming close to this path.
- **Few links.** If only $n$ vertices of the path can be linked to $K$ nearby, then closing a bounded number of edges for each of them
  [destroys $P$](../StatMech/FK/Gluing/Few.lean#L325).
- **Many links.** Otherwise we open $s$ of the links. The smallest path [stays the same](../StatMech/FK/Gluing/Rewire.lean#L207) if we exchange two
  numbers in the order at some of its vertices. The new configuration [determines the choice of the links](../StatMech/FK/Gluing/Rewire.lean#L226), so
  [many links are unlikely](../StatMech/FK/Gluing/Many.lean#L145).

## Zeros of the Ising partition function

Take an Ising model on a finite network with couplings $J_e\ge0$ and complex magnetic fields $h_v$. The partition function
[has no zero](../StatMech/Ising/LeeYang/Partition.lean#L131) if $\operatorname{Re}h_v>0$ for every site. In a uniform field
[all zeros are purely imaginary](../StatMech/Ising/LeeYang/Partition.lean#L140). These are the theorems of Lee and Yang (1952).

They follow from a statement about polynomials. Let $A$ be a Hermitian matrix with $|A_{xy}|\le1$. Then
[$\sum_X\prod_{x\in X}z_x\prod_{x\in X,\,y\notin X}A_{xy}$ has no zero](../StatMech/Ising/LeeYang/Polydisc.lean#L162) with $|z_x|<1$ for all $x$, and with equal arguments
[all zeros lie on the unit circle](../StatMech/Ising/LeeYang/Circle.lean#L47). The proof adds one pair of variables at a time. The step is
[an inequality for four complex numbers](../StatMech/Ising/LeeYang/Polydisc.lean#L43): if $p+qu+rv+suv\ne0$ for $|u|,|v|\le1$, then $p+aq+\bar ar+s\ne0$ for $|a|\le1$.

For a network with sites $V$ and couplings $J_e\ge0$ there are [numbers $s_v\in(0,1]$](../StatMech/Ising/LeeYang/Magnetization.lean#L160), independent of the field, such that the
mean total spin in the real field $h$ is $\sum_v T/(s_v+T^2(1-s_v))$ with $T=\tanh h$. Here $s_v=\sin^2(\theta_v/2)$ for the zeros
$e^{i\theta_v}$ in the variable $e^{-2h}$.

```lean
import StatMech.Ising.LeeYang

open StatMech.LeeYang
#check sum_prod_ne_zero
#check norm_eq_one_of_sum_eq_zero
#check partition_ne_zero
#check re_eq_zero_of_partition_eq_zero
#check exists_totalSpin_eq
```

The Lee–Yang theorem was formalized in Lean before, and the proof here was written independently:
[RealRooted](https://github.com/PerAlexandersson/RealRooted) has the statement for real symmetric matrices and the circle theorem, by Asano contraction, and
[ising-model](https://github.com/phasetr/ising-model) has the circle theorem for ferromagnetic couplings.

## Ising chains heavier than the inverse square

Let $J_1,J_2,\dots\ge0$ be summable with $d^2J_d\to\infty$. Take the Ising model on $\mathbb Z$ at inverse temperature $\beta$ with the
coupling $J_{|x-y|}$ between $x$ and $y$. The [spontaneous magnetization](../StatMech/Ising/Chain/Defs.lean#L36) $m^*(\beta)$ is the
[limit](../StatMech/Ising/Chain/Volume.lean#L230) of the mean of the middle spin of an interval with all spins outside equal to $+1$, and
$\beta_c=\inf\lbrace\beta\ge0:m^*(\beta)>0\rbrace$. No infinite-volume measure is constructed. Then
[$0<\beta_c<\infty$](../StatMech/Ising/Chain/JoiningMain.lean#L97), and $m^*(\beta_c)=0$ in the following cases, the same as for independent percolation
[above](#continuity-for-one-dimensional-kernels-heavier-than-the-inverse-square).

- **Regular majorant.** [$J_d\le f_d$](../StatMech/Ising/Chain.lean#L140) for large $d$, where $f_v\le A(u/v)^sf_u$ for large $u$ and all $v\ge u$, with some
  $s>1$, and $J_d\ge cf_d$ with $c>0$ on a set of positive lower density.
- **Slowly varying corrections.** The same with [$f_d=Cg(d)/d^2$](../StatMech/Ising/Chain.lean#L152) and $g$ slowly varying, for example $J_d=d^{-2}\log\log d$
  for large $d$.
- **Proportion condition.** With $\Phi$ and $b^\varepsilon_N$ as for percolation, it suffices that
  [$\inf_{0<\varepsilon<1}\liminf_k\Phi(2^k)/\bigl(\varepsilon\sum_{j\le k}4^jb^\varepsilon_{2^j}\bigr)=0$](../StatMech/Ising/Chain.lean#L119). The other two cases follow from this one.

In all cases $m^*$ is [continuous at $\beta_c$](../StatMech/Ising/Chain/Volume.lean#L237). Continuity at the other temperatures is not formalized.

If $m^*(\beta)>0$, then at arbitrarily large lengths a cluster of the free random-cluster measure on an interval has
[positive density](../StatMech/Ising/Chain.lean#L50) with probability bounded below. For this, delete the largest couplings, all cut down to $\beta b^\varepsilon_N$. Their total
$\ell$ is small, and the pressure drops by [at least $(m^*(\beta)^2-o(1))\ell$](../StatMech/Ising/Chain/Response.lean#L144). As $d^2J_d\to\infty$, such clusters in different intervals are
joined, and there is order [already below $\beta$](../StatMech/Ising/Chain/JoiningMain.lean#L37).

The bound for the pressure needs the magnetization in weak fields after the deletion. By the
[Lee–Yang theorem](#zeros-of-the-ising-partition-function) it is, up to a small error, a
[fixed linear combination](../StatMech/Ising/Chain/ResponseApprox.lean#L109) of its values in stronger fields, [uniformly in the couplings](../StatMech/Ising/Chain/Response.lean#L62). In
stronger fields [monotonicity](../StatMech/Ising/Chain/ResponseComparison.lean#L173) is enough.

```lean
import StatMech.Ising.Chain

#check StatMech.IsingChain.tendsto_plusMean
#check StatMech.IsingChain.critical_pos_of_heavy
#check StatMech.IsingChain.spontaneous_critical_eq_zero_of_level
#check StatMech.IsingChain.spontaneous_critical_eq_zero_of_majorant
#check StatMech.IsingChain.spontaneous_critical_eq_zero_of_slowlyVarying
#check StatMech.IsingChain.continuousAt_spontaneous_critical
#check StatMech.IsingChain.eventually_response
#check StatMech.IsingChain.exists_lt_spontaneous_pos
```

These are Theorems 1.1 and 1.2 of
[Pei, Continuity of the magnetization in Ising chains heavier than the inverse square](https://doi.org/10.5281/zenodo.25566658).
The use of the pressure, its response to the deletion of couplings and the comparison of two lengths are due to
[Bhattacharya](https://arxiv.org/abs/2610.36131), who treats the inverse-square chain. The proof here replaces the analytic
continuation in the field by the linear combinations above.

## One spin sample of the Edwards–Anderson model

Draw independent standard Gaussian couplings $J$ on the bonds of $\mathbb Z^d$, $d\ge1$, then one
spin configuration from an infinite-volume Gibbs measure that may depend on all of $J$. There is no
external field. At every inverse temperature
[exactly one translation-invariant joint law](../StatMech/SpinGlass/Main.lean#L158) arises this way.
For a bounded local function that is Lipschitz in $J$, the average over a cube of side $L$ is
[within $C/\sqrt L$ of its mean](../StatMech/SpinGlass/Main.lean#L174) in expected absolute value, even for the
worst boundary chosen after seeing $J$, and $C$ does not depend on the temperature.
[Uniqueness](../StatMech/SpinGlass/Main.lean#L100) and
[concentration at rate $L^{-1/4}$](../StatMech/SpinGlass/Main.lean#L130) hold for every even
coupling law with a log-concave density.

These are statements about one sample. They do not say that the Gibbs measure at fixed $J$ is
unique, and they say nothing about two replicas or spin-glass order. Two rules that choose a Gibbs
measure for each $J$ and commute with translations [agree at almost every $J$](../StatMech/SpinGlass/Quenched.lean#L216),
but each may average over several Gibbs measures. Zero temperature is not covered.

```lean
import StatMech.SpinGlass

open StatMech.SpinGlass
#check existsUnique_stationary
#check spatial_concentration
#check pinned_tail
#check isGibbs_iff_condKernel
#check covariant_gibbs_unique
```

## Random-sign Ising models and weighted forests

On a finite multigraph with real couplings $K_e$, multiply each coupling by an independent fair
sign. [`forest_domination`](../StatMech/Finite/Forest.lean#L137) bounds the average log partition function, normalized
by $2^{-|V|}$, below by half the log of the forest polynomial with edge weights $\sinh^2 K_e$.
The [edge step](../StatMech/Finite/Forest.lean#L47) is an exact identity with a nonnegative Jensen defect.
[Equality holds](../StatMech/Finite/Forest/Equality.lean#L335) exactly when no two cycles of edges with $K_e\ne0$
share an edge. For the converse, deletion and contraction reduce two such cycles to three parallel edges.

[Forests of multigraphs](../StatMech/Finite/Forest/Basic.lean) include deletion and contraction for any edge weights, and a
[comparison](../StatMech/Finite/Forest/Basic.lean#L308) with acyclic simple graphs.

```lean
import StatMech.Finite.Forest.Equality

#check StatMech.Network.forest_domination
#check StatMech.Network.forest_domination_eq_iff
```

## Spin glasses on strips with stiff columns

Take an Ising model on $N$ columns with $m$ sites each, where every column is a path or every column is a cycle.
The horizontal couplings are independent and sub-Gaussian with parameter $A$. The vectors of vertical couplings
are independent from column to column with a common law, which is otherwise arbitrary. A column is stiff if at most
$\rho m$ of its vertical couplings have modulus below $s$, and $\pi_m$ is the probability of this event.

[`integral_abs_corr_le`](../StatMech/Ising/StiffColumns.lean#L27) proves that for sites $a,b$ in columns at
distance $n$ and all large $m$

$$
\mathbb E\,|\langle\sigma_a\sigma_b\rangle|\le2\exp\Bigl(-\tfrac1{64}\,\pi_m^2\,e^{-(\omega+o(1))m}\,n\Bigr),
$$

where $\omega$ is explicit and tends to $0$ as $s\to\infty$ and $\rho\to0$, and $(6A+1/\beta)/s<1/2$ is assumed.
The $o(1)$ does not depend on the law of the vertical couplings.

Now let the vertical couplings be $S_x\zeta_{x,y}$ with a fixed law, where $\zeta\ne0$ and the scale $S_x$ of a
column is unbounded. Then correlations decay
[at a length $\ell_m=e^{o(m)}$](../StatMech/Ising/StiffColumns.lean#L176), at every temperature, and the
mean squared overlap of two replicas is at most $4(1+\ell_m)/N$. Couplings that are independent within a column with
one fixed law are not covered.

The proof flips all columns to the right of a pair of neighboring stiff columns. Each such pair contributes
[a factor $|\tanh u|$](../StatMech/Ising/StiffColumns/Contraction.lean#L160), where $u$ is a random sum over the
bonds between the two columns.

```lean
import StatMech.Ising.StiffColumns

#check StatMech.StiffColumns.corr_two_sites
#check StatMech.StiffColumns.integral_abs_corr_le
#check StatMech.StiffColumns.exists_subexponential_length
```

## Glauber dynamics in a field

Random-scan heat-bath dynamics chooses a vertex uniformly and redraws its spin given the others. Its
[spectral gap](../StatMech/Ising/GlauberGap/Basic.lean#L55) is one minus the second largest eigenvalue. Take the
path $1-0-2$ with field $\tfrac12\log10$ at every vertex and coupling $J_{01}=\tfrac12\log10$.
[`gap_path_lt`](../StatMech/Ising/GlauberGap.lean#L182) proves that the gap is below $97/500$ at
$J_{02}=\tfrac12\log2$ and above $97/500$ at $J_{02}=\tfrac12\log3$. So in a field the gap is
[not a decreasing function](../StatMech/Ising/GlauberGap.lean#L200) of nonnegative couplings. The question
without a field is not addressed.

The lower bound on the eigenvalue is an explicit test function, and the upper bound is an exact sum of squares. As a
check on the definitions, the gap without couplings on $n$ vertices is
[$1/n$ for any field](../StatMech/Ising/GlauberGap/ZeroCoupling.lean#L182).

```lean
import StatMech.Ising.GlauberGap

#check StatMech.Glauber.gap_path_lt
#check StatMech.Glauber.not_gap_antitone
#check StatMech.Glauber.gap_zero_coupling
```

[Pei, Coupling monotonicity of the Glauber spectral gap fails in a uniform field](https://doi.org/10.5281/zenodo.24993928)

## Three-state Potts thermal fusion

[`centeredFK_add_eq`](../StatMech/Potts/PairLower/Symmetric.lean#L143) is an
exact finite-graph identity for two oppositely charged spectators.
Given the [point-spin inputs](../StatMech/Potts/ArmNormalization.lean),
[`ArmInput.reflectedSpace`](../StatMech/CFT/Reflection/Hilbert.lean#L27)
constructs the Hilbert space of spin words. [`ArmInput.radial`](../StatMech/CFT/SpinRadial.lean)
constructs radial contractions and spectral projections on that space.
[Charged fusion](../StatMech/CFT/SpinCharged.lean) uses finite path and one-arm
estimates for one sign to isolate both origin spins and prove a power gap.
With finite FK estimates, [`ArmInput.thermal_line`](../StatMech/CFT/Reflection/Thermal.lean)
constructs the disk action on centered pairs and deduces a simple spin-zero
thermal field. [`ArmInput.stress_charge`](../StatMech/CFT/SpinStress.lean)
uses its scaling law and compatible contour and Ward data to fix the central charge.
The [proof guide](potts-sphere.md#a-finite-identity-for-the-reflected-lower-bound)
lists the geometric and analytic inputs and describes the two-orientation argument.

```lean
import StatMech.CFT.SpinCharged
import StatMech.CFT.SpinStress

open StatMech.ThreeState
#check SpinMesh.centeredFK_add_eq
#check SquareBox.ArmInput.sum_lower_of_boost
#check SquareBox.ArmInput.reflectedSpace
#check OS.diskVec_inner
#check SquareBox.ArmInput.radial
#check SquareBox.ArmInput.origin
#check SquareBox.ChargedData
#check SquareBox.ArmInput.charged_cross_both
#check SquareBox.ArmInput.charged_floor
#check SquareBox.ArmInput.charged_pair_limit
#check SquareBox.ArmInput.thermal_line
#check SquareBox.ArmInput.stress_charge
#check ThermalPair.Model.thermal_field
#check ThermalPair.ThermalField.two_pair_limit
#check ThermalPair.ThermalField.reflected_three
```

## Three-state Potts four-spin functions

[`four_spin`](../StatMech/CFT/FourSpinPotts.lean#L75) identifies the three-spin constant and the four-spin
functions on the lens with the explicit ones at central charge 4/5. It assumes the point-spin
limits, the published crossing theorem for free boxes, and analyticity and a second-order
equation for the $++--$ function. It says nothing about five or more spins.

Three inputs of earlier versions are now theorems. Crossings give
[open circuits in every shell](../StatMech/Potts/RingsOfCrossings.lean#L130). Circuits give
[vacuum coefficient one](../StatMech/CFT/VacuumRings.lean#L241), so distant neutral pairs decouple, and
[the fusion of two equal spins](../StatMech/CFT/SpinRay.lean#L347) to the opposite spin.

```lean
import StatMech.CFT.FourSpinPotts

open StatMech.ThreeState SquareBox

#check uniformRings_of_crossings
#check ArmInput.unitVacuum_of_rings
#check ArmInput.spinRay_of_rings
#check ArmInput.four_spin
```

## Three-state Potts sphere comparison

[`sphere_identification`](../StatMech/CFT/SphereIdentification.lean#L127) identifies
norms and primary tensors of every arity. It assumes continuum point-spin
data, a neutral-pair bound, scalar expansions on both sides in common coordinates, a
probe realization, and nondegenerate four-point cuts.

```lean
import StatMech.CFT.SphereIdentification

#check StatMech.ThreeState.SquareBox.ArmInput.sphere_identification
```

[`sphere_products`](../StatMech/CFT/SphereWard.lean#L286) identifies the
three-point forms and the grade-by-grade product relation when both sides
supply the generated modules and compatible Ward actions.

```lean
import StatMech.CFT.SphereWard

#check StatMech.ThreeState.GradeTransfer.sphere_products
```

[Pei, Potts sphere theorem, §12](https://peabrane.github.io/post/potts-three-state-cft/) ·
[Proof guide and remaining inputs](potts-sphere.md)
