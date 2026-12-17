# OpenAI mathematics dependencies

The files in this directory are adapted from
[openai/math at 4eaee875](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI)
under the [Apache License 2.0](LICENSE). Both companion projects used that revision.

| Upstream directory | Companion project and source revision | Uses in StatMech |
| --- | --- | --- |
| `lean/OAI/Probability/CriticalZ3` | [lr-continuity-lean at 89e3984](https://github.com/PeaBrane/lr-continuity-lean/tree/89e39848c07382de6da96c9742d50f5f5d42fdf4) | Independent bits, conditioning, hyperedges, relay bounds, exploration and contour estimates |
| `lean/OAI/Analysis/KLS` | [negative-riesz-lean at 360b826](https://github.com/PeaBrane/negative-riesz-lean/tree/360b82637451a521f5f6e202d9a015ca675f02a1) | Log-concavity, Prékopa–Leindler, marginals and the Brascamp–Lieb moment bound |

The companion sources use Lean 4.34.1. This copy uses the StatMech Lean 4.36 toolchain,
module visibility and explicit mathlib imports. It includes only selected modules and
declarations. It omits the dimension-three lattice model and its full criticality proof,
as well as the KLS problem statement and unrelated test-function estimates. Some
general lemmas are grouped with their dependencies. History conditioning accepts
edge-dependent probabilities. The unequal-probability count estimate lives in
[StatMech.Probability.Trials](../StatMech/Probability/Trials.lean).

The two trees are independent. Keep these upstream adaptations under `OAI` and
model-specific arguments under [StatMech](../StatMech). The library's axiom audit
checks both trees.
