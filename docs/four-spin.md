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

## Move between the two collisions

The variable $z$ now uses the ordered frame $(0,z,1,\infty)$. In this frame the [ratio](../StatMech/CFT/SpinIdentification.lean#L56-L67) is $w_{12}w_{34}/(w_{13}w_{24})$. We permute the source labels as described above. The three equal-charge pairings in our order are $12|34$, $13|24$ and $14|23$. Exchange at zero fixes the first and swaps the other two. Reflection $z\mapsto1-z$ fixes the middle one.

The intersection $|z|<1$, $|1-z|<1$ of the two series disks is an open lens. Two independent solutions of the same second-order equation on this lens determine a basis. [ODEBasis.lean](../StatMech/Analysis/ODEBasis.lean) proves this using the Wronskian. [Connection.lean](../StatMech/CFT/Connection.lean) applies the argument twice, first to the regular and reflected charged channels, then to the alternating channels and their reflections. This proves that constant connection matrices exist. It leaves their entries to determine.

There is a geometric obstacle to multiplying three chart changes. For $g(z)=1-1/z$, the identity $z g(z)g^2(z)=-1$ prevents all three arguments from lying inside the unit disk. The key is to [continue the charged functions](../StatMech/CFT/SlitPair.lean) with the [quadratic transformation](../StatMech/Analysis/Quadratic.lean). The new series variable is

$$
t^2=\left(\frac{1-\sqrt{1-z}}{1+\sqrt{1-z}}\right)^2 .
$$

It has modulus less than one off the cut $[1,\infty)$. We can now [continue the reflection identity](../StatMech/CFT/Continue.lean) to the upper half-plane. Evaluating it at the reciprocal of a point just below zero brings both charged arguments back inside the original disk. This produces the [cube identity](../StatMech/CFT/Cube.lean). The signs of the two [branch phases](../StatMech/CFT/BranchPhase.lean) matter here.

[Rigidity](../StatMech/CFT/BraidRigidity.lean) forces a simultaneous diagonal normalization of the six modes. In charge coordinates the crossing acts by exchanging the outer pairs and applying the same reflection to each doublet,

$$
F=\begin{pmatrix}c&\sqrt c\\ \sqrt c&-c\end{pmatrix},
\qquad c=\frac{\sqrt 5-1}{2}.
$$

[UnitaryCrossing.lean](../StatMech/CFT/UnitaryCrossing.lean#L58-L110) proves that this normalization works on the whole lens. The first exchange acts by the six phases above. The second is its conjugate by the crossing. The [unitary matrices](../StatMech/CFT/ConcreteBraid.lean) obey the braid relation and the central twist law. [ExchangePath.lean](../StatMech/CFT/ExchangePath.lean) checks the local midpoint rotation, its lift, and local analytic branches for small starting separations.

## Recover the three scalar functions

A real-slice pairing of the six functions determines all its matrix entries by [polarization](../StatMech/CFT/LensPairing.lean). The scalar exchange and reflection laws therefore constrain three matrices simultaneously. [PairingRigidity.lean](../StatMech/CFT/PairingRigidity.lean) proves that two vacuum entries suffice to determine the triple.

[FourData](../StatMech/CFT/FourPointUnique.lean#L96-L110) specifies an expansion, the two symmetries, the vacuum limits and the equal-charge spin limit. [FourPointModel.lean](../StatMech/CFT/FourPointModel.lean) constructs a solution from the charge projectors. With channel scales $d_i$, the positive three-point amplitude is $\sqrt{2}|d_4|/|d_0|$. [Changing normalization](../StatMech/CFT/SpinReconstruction.lean#L24-L46) leaves this amplitude and all three scalar functions on the lens unchanged.

## Which channels survive a spin insertion?

For a highest-weight spin of weight $1/15$ at central charge $4/5$, there are eleven ordered partitions of level six. [SpinNull.lean](../StatMech/CFT/SpinNull.lean) combines the corresponding descendants. The first two positive modes kill the combination. So do all the others, and unitarity forces its norm to vanish.

A [reduced Ward recursion](../StatMech/CFT/SpinPolynomial.lean) evaluates the same eleven terms between two primary states. Write $h(x)=(x^2-1)/120$. For a nonzero coefficient with incoming weight $h(x)$, the [factored polynomial](../StatMech/CFT/SpinRule.lean) forces the outgoing weight to be

$
h(x+j),\qquad j\in\{-16,-6,-4,4,6,16\}.
$

All the shifts are even. Starting at the vacuum $x=1$ therefore leaves six of the ten labels in the unitary classification. [KacSupport.lean](../StatMech/CFT/KacSupport.lean) extends this restriction to the closed span of spin words and uses integral rotation to pair the left and right weights.

There is a trap here. The shift $1\mapsto 7$ would allow the vacuum to couple to the energy field. But translation kills the vacuum. This and two more [endpoint relations](../StatMech/CFT/Endpoint.lean) remove the unordered pairs $(0,2/5)$, $(2/5,7/5)$ and $(7/5,3)$. The surviving [graph](../StatMech/CFT/SpinGraph.lean) agrees exactly with the minimal-model triangle and parity tests.

This is a necessary condition. The proof takes the ten-label decomposition and dense generation by spin words as inputs. Whether an allowed coupling is nonzero requires a separate argument.

## Why can we test only primary states?

[EndpointTransfer.lean](../StatMech/CFT/EndpointTransfer.lean) starts with one trilinear coefficient at zero, one and infinity in each chirality. The Ward equation for mode zero fixes the derivative term. Positive and negative modes then give the two endpoint recursions. The constant contour gives translation, which together with dilation removes the derivative from the middle recursion. All three tests now concern the same coefficient.

What if a spin connects two descendants but misses every primary pair? Moving a negative mode across the insertion gives a positive mode at the other end and a term with that negative mode removed. Both terms have lower total level. [MatrixTransfer.lean](../StatMech/CFT/MatrixTransfer.lean) uses induction on that level, then continuity of the insertion on the two closed spans. In fact, two bounded insertions satisfying the same Ward law and agreeing on primary pairs agree on the incoming sector when both take values in the outgoing sector.

There is a normalization step before transferring a mode. The Ward equation concerns physical coefficients. The bounded map between two disks uses the coordinates of those disks. If the inner radius is $r$ and the reciprocal outer radius is $p$, the two mode terms at position one carry factors $p^{-k}$ and $r^k$. [The coordinate change](../StatMech/CFT/MatrixTransfer.lean#L115-L166) handles any nonzero insertion point, with separate factors for the incoming and outgoing states. It only reverses dilation on individual eigenvectors.

[WardData.fusion](../StatMech/CFT/MatrixTransfer.lean#L297-L304) combines this argument with the null-vector calculation. It needs homogeneous towers of states, the signed Ward commutator and a realization of each primary matrix element by three-point functionals satisfying the contour identities. Establishing these identities for the actual reflection spaces is a separate analytic step.

## How does the radial sum converge?

Once the joint energy and rotation eigenspaces are orthogonal and span a dense subspace, it suffices to know how dilation and rotation act on each of them. For $0 < r \le \rho < 1$ the contribution of levels $m,n$ to the operator norm is bounded by $\rho^m\rho^n$. There are finitely many primary sectors. If several sectors yield the same energy and rotation, we count that joint projection just once.

[RadialSeries.lean](../StatMech/CFT/RadialSeries.lean#L118-L170) turns this geometric bound into absolute and uniform convergence in operator norm for every angle. Applying the sum to a vector and then a bounded linear map gives the vector and exterior pairing formulas.

## Where the lattice enters

[SpinScaling.lean](../StatMech/Potts/SpinScaling.lean) starts with expectations of clock spins on finite networks. FK positivity fixes the sign of the amplitude. [Exhaustion.lean](../StatMech/Potts/Exhaustion.lean) converts iterated limits in volume and mesh into a common sequence using finite windows. [Permuting the marked points and using continuity](../StatMech/CFT/SpinIdentification.lean) extends the comparison to every separated quadruple, including ties at the edge of the lens.

The [reconstruction theorem](../StatMech/CFT/SpinReconstruction.lean#L91-L107) compares all separated spin moments. Its physical inputs include existence and normalization of the limits, three-point primary forms, the six-mode expansions with their scalar laws and collision limits, and higher fusion data. The higher data are unitary comparison charts, dilation and local expansions with common descendant operators for neutral words from order five.

The [spectrum argument](../StatMech/CFT/Multiplicity.lean#L286-L323) uses a separate set of inputs. Given the candidate labels, [two-spin generation](../StatMech/CFT/Generation.lean#L241-L263), the reflected pair dictionary and compatible projections, it gives eight single and two double multiplicities. [Color rotation](../StatMech/CFT/NeutralCharge.lean) splits the twelve lines into dimensions $8,2,2$ under the stated equivariance assumptions.

It remains to construct these inputs for the critical square lattice and the reference algebra. Agreement of the first two [Ward levels](../StatMech/CFT/Six.lean#L125-L156) is a consistency check. The full field products between finite-energy states require a further argument.
