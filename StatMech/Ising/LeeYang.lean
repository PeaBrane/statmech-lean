module

public import StatMech.Ising.LeeYang.Magnetization

/-!
# The Lee–Yang theorem

The partition sum of an Ising model with couplings `J e ≥ 0` on a finite network, as a function of
complex magnetic fields.

* `sum_prod_ne_zero`: the multi-affine polynomial of a Hermitian matrix with entries of absolute
  value at most one has no zero in the open unit polydisc.
* `norm_eq_one_of_sum_eq_zero`: with equal arguments all its zeros lie on the unit circle.
* `partition_ne_zero`: the partition sum has no zero if all fields have positive real part.
* `re_eq_zero_of_partition_eq_zero`: in a uniform field all zeros are purely imaginary.
* `exists_totalSpin_eq`: the mean total spin in a real field `h` is a sum over the zeros, with one
  rational function of `tanh h` for each of them.

The first statement is an induction over the pairs of sites. The step is an inequality for four
complex numbers, `Polydisc.pair_ne_zero`.
-/
