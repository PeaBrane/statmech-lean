# What can a half-turn see?

For two spin fields of weight $1/15$, a channel of weight $h$ starts at $x^{h-2/15}$. Going all the way around zero measures the exponent modulo one. This hides the difference between weights $0$ and $3$, and again between $2/5$ and $7/5$. A single exchange sees the missing sign.

## Fix the chart

We use the cross-ratio $x=w_{12}w_{34}/(w_{14}w_{32})$ of [Ardonne and Schoutens, (3.10) and Appendix A.3](https://arxiv.org/pdf/cond-mat/0606217#page=23). The order $(0,z,\infty,1)$ gives $x=z$. In the order $(0,z,1,\infty)$ the same convention gives $x=z/(z-1)$. Interchanging the first two labels acts on either coordinate by $x\mapsto x/(x-1)$.

[FourSpin.lean](../StatMech/CFT/FourSpin.lean) records the prefactors removed from (A.11)–(A.12). For a residual function $f$ in a channel with initial weight $h$, put

$$
(C_h f)(x)=(1-x)^{-h}f\left(\frac{x}{x-1}\right).
$$

Take the principal power near $x=0$. We use $(C_h f+f)/2$ for the even part and $(C_h f-f)/2$ for the odd part. Reversing which ordering comes first flips the odd sign.

One coefficient illustrates the point. The two thermal series have linear coefficients $16/105$ and $26/105$. Their average is $1/5$, exactly the level-one prediction for $h=2/5$. The half-difference $1/21$ starts a separate channel of weight $7/5$. In the vacuum pair the first odd term comes at order three with coefficient $1/2106$. [Neutral.lean](../StatMech/CFT/Neutral.lean) proves these expansions with analytic remainders.

## Lift the exchange

Write $x=\xi^{15}$. On this cover the six functions have integer leading powers. The [normalized basis](../StatMech/CFT/Six.lean) has leading coefficient one in every row.

| Index | Weight | Leading power of $\xi$ | Construction |
| --- | --- | --- | --- |
| 0 | $0$ | $-2$ | Vacuum even |
| 1 | $3$ | $43$ | Vacuum odd times $2106$ |
| 2 | $2/5$ | $4$ | Thermal even |
| 3 | $7/5$ | $19$ | Thermal odd times $21$ |
| 4 | $1/15$ | $-1$ | Spin |
| 5 | $2/3$ | $8$ | Parafermion |

The lift $H(\xi)=e^{\pi i/15}\xi(1-\xi^{15})^{-1/15}$ squares to the rotation $e^{2\pi i/15}\xi$ near zero. For each row with leading power $m_i$, `six_half` in [HalfTurn.lean](../StatMech/CFT/HalfTurn.lean) proves the identity of local functions

$$
(1-\xi^{15})^{-2/15} F_i(H(\xi)) = e^{\pi i m_i/15} F_i(\xi).
$$

For the charged functions the key step is [Pfaff's transformation](../StatMech/Analysis/Pfaff.lean), proved from [uniqueness at the regular singular point](../StatMech/Analysis/GaussUnique.lean). The neutral functions use $C_h^2=1$.

## Read off the allowed pairings

The [36 products](../StatMech/CFT/SixPairing.lean) $\overline{F_i} F_j$ are linearly independent as germs on the conjugate slice. This lets us read symmetry from the coefficient matrix of a scalar pairing. A full loop allows two neutral two-by-two blocks and two charged diagonal entries. Under the normalized first exchange, an even pairing is diagonal. An odd one can only connect the two members of either neutral pair.

## What remains to identify a physical theory?

- [FourSpin.match_levels](../StatMech/CFT/Six.lean#L125-L156) compares the first two Ward levels at the four unshifted weights given unitary Virasoro modes at $c=4/5$ and normalized highest-weight vectors. Matching two coefficients leaves higher descendants to check.
- [Orbit.lean](../StatMech/CFT/Orbit.lean) derives the projectors and the neutral doublet entries from a second generator, braid and twist laws, intertwining equations and a normalized spin seed. Constructing the second generator by continuation between collision charts is a separate problem.
- [All-order uniqueness](../StatMech/CFT/Fusion.lean) requires unitary charts, growth and convergent pair expansions with common lower data. Applying it to lattice correlations requires proving those inputs for the scaling limit.
