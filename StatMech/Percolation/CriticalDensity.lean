module

public import StatMech.Percolation.CriticalDensity.Dense
public import StatMech.Percolation.CriticalDensity.Lower

/-!
# The critical density of one-dimensional inverse-square percolation

Open each pair `{x, y}` of integers independently with probability `1 - exp (-β J |x - y|)`, where
`J` is summable and `d² J d → B > 0`. The density `θ(β)` of the infinite cluster jumps at the
critical point `β_c`, and its value there is given by `β_c B θ(β_c)² = 1`.

* `exists_few_interfaces`: at suitable scales the clusters formed inside a long interval fill it in
  finitely many pieces, each at density `θ`.
* `exists_dense_cluster`: if `β B θ² > 1`, there is only one piece.
* `critical_mul_theta_sq_le`: if `β_c B θ(β_c)² > 1`, a long block with one dense cluster would
  still be likely slightly below `β_c`, and percolation would occur there.
* `one_le_critical_mul_theta_sq`: the known bound in the other direction.
-/
@[expose] public section
noncomputable section
open NNReal Filter Topology
namespace StatMech.Excess

variable {J : ℕ → ℝ≥0}

/-- **Upper bound at the critical point.** For percolation on `ℤ` with probabilities
`1 - exp (-β J |x - y|)`, `J` summable and `d² J d → B > 0`, the density `θ` of the infinite cluster
at the critical point satisfies `β_c B θ(β_c)² ≤ 1`. -/
theorem critical_mul_theta_sq_le (hJ : Summable J) {B : ℝ} (hB : 0 < B)
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop (𝓝 B)) :
    (kernel J hJ).critical * B * (kernel J hJ).theta (kernel J hJ).critical ^ 2 ≤ 1 :=
  critical_mul_theta_sq_le_of_dense_cluster
    (fun _ _ hK hlim h ↦ exists_dense_cluster hK hlim h) hJ hB hlim

/-- **The critical density.** For percolation on `ℤ` with probabilities `1 - exp (-β J |x - y|)`, `J`
summable and `d² J d → B > 0`, the density `θ` of the infinite cluster at the critical point
satisfies `β_c B θ(β_c)² = 1`. -/
theorem critical_mul_theta_sq_eq (hJ : Summable J) {B : ℝ} (hB : 0 < B)
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop (𝓝 B)) :
    (kernel J hJ).critical * B * (kernel J hJ).theta (kernel J hJ).critical ^ 2 = 1 :=
  (critical_mul_theta_sq_le hJ hB hlim).antisymm (one_le_critical_mul_theta_sq hJ hB hlim)

end StatMech.Excess
