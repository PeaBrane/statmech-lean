module

public import StatMech.Finite.Forest.Basic
public import StatMech.Finite.Gibbs
public import StatMech.Finite.Probability
public import StatMech.Ising.Binary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ising models whose couplings carry independent fair signs

`signPartition` is the partition function averaged over the spins and `signCorrelation` is the
two-point function. Averaging the logarithm over the signs, one edge can be added at an explicit
cost (`average_log_signPartition_insert`) or contracted at an explicit cost
(`average_log_signPartition_contract`). Both costs involve only the correlation of its endpoints.
-/

@[expose] public section
noncomputable section
open Classical Finset Real
namespace StatMech.Network

variable {V E : Type*} (G : Network V E)

/-- Minus the Hamiltonian of the edges in `D` with couplings `K`, signed by `ε`. -/
def signScore (K : E → ℝ) (ε : E → Bool) (D : Finset E) (σ : V → Bool) : ℝ :=
  ∑ e ∈ D, Tilt.sign (ε e) * K e * (Tilt.sign (σ (G.src e)) * Tilt.sign (σ (G.dst e)))

variable [Fintype V] [DecidableEq V] (K : E → ℝ) (ε : E → Bool) (D : Finset E)

/-- The partition function averaged over the spins, `2^(-|V|) ∑ σ, exp (-H σ)`. -/
def signPartition : ℝ :=
  (∑ σ : V → Bool, exp (G.signScore K ε D σ)) / 2 ^ Fintype.card V

/-- The Gibbs correlation of the spins at `i` and `j`. -/
def signCorrelation (i j : V) : ℝ :=
  (Weight.gibbs 1 (G.signScore K ε D)).expect fun σ ↦ Tilt.sign (σ i) * Tilt.sign (σ j)

private theorem spinSum_pos : 0 < ∑ σ : V → Bool, exp (G.signScore K ε D σ) :=
  sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

theorem signPartition_pos : 0 < G.signPartition K ε D :=
  div_pos (G.spinSum_pos K ε D) (by positivity)

@[simp] theorem signPartition_empty : G.signPartition K ε ∅ = 1 := by
  simp [signPartition, signScore]

theorem signCorrelation_eq (i j : V) :
    G.signCorrelation K ε D i j =
      (∑ σ : V → Bool, exp (G.signScore K ε D σ) * (Tilt.sign (σ i) * Tilt.sign (σ j))) /
        ∑ σ : V → Bool, exp (G.signScore K ε D σ) := by
  simp only [signCorrelation, Weight.expect, Weight.total, Weight.gibbs, one_mul, smul_eq_mul]
  rw [div_eq_inv_mul]

@[simp] theorem signCorrelation_self (i : V) : G.signCorrelation K ε D i i = 1 := by
  have h : (fun σ : V → Bool ↦ Tilt.sign (σ i) * Tilt.sign (σ i)) = fun _ ↦ 1 := by
    funext σ
    cases σ i <;> simp [Tilt.sign]
  rw [signCorrelation, h, Weight.expect_const]

private theorem spin_bounds (a b : Bool) :
    -1 ≤ Tilt.sign a * Tilt.sign b ∧ Tilt.sign a * Tilt.sign b ≤ 1 := by
  cases a <;> cases b <;> norm_num [Tilt.sign]

theorem abs_signCorrelation_le_one (i j : V) : |G.signCorrelation K ε D i j| ≤ 1 := by
  let μ := Weight.gibbs 1 (G.signScore K ε D)
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_of_eq_of_le (μ.expect_const (-1 : ℝ)).symm ?_
    exact μ.expect_mono fun σ ↦ (spin_bounds (σ i) (σ j)).1
  · refine le_of_le_of_eq ?_ (μ.expect_const (1 : ℝ))
    exact μ.expect_mono fun σ ↦ (spin_bounds (σ i) (σ j)).2

/-- Two distinct spins are never perfectly correlated at finite coupling. -/
theorem signCorrelation_sq_lt_one {i j : V} (h : i ≠ j) :
    G.signCorrelation K ε D i j ^ 2 < 1 := by
  have key (t : Bool) :
      ∑ σ : V → Bool, exp (G.signScore K ε D σ) *
          (Tilt.sign t * (Tilt.sign (σ i) * Tilt.sign (σ j))) <
        ∑ σ : V → Bool, exp (G.signScore K ε D σ) := by
    refine sum_lt_sum (fun σ _ ↦ mul_le_of_le_one_right (exp_pos _).le ?_)
      ⟨Function.update (fun _ ↦ false) i (!t), mem_univ _, ?_⟩
    · cases t <;> cases σ i <;> cases σ j <;> norm_num [Tilt.sign]
    · refine mul_lt_of_lt_one_right (exp_pos _) ?_
      rw [Function.update_self, Function.update_of_ne h.symm]
      cases t <;> norm_num [Tilt.sign]
  have hp := key false
  have hm := key true
  simp only [Tilt.sign, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul,
    mul_neg, sum_neg_distrib] at hp hm
  rw [sq_lt_one_iff_abs_lt_one, signCorrelation_eq, abs_div,
    abs_of_pos (G.spinSum_pos K ε D), div_lt_one (G.spinSum_pos K ε D), abs_lt]
  simp only [Tilt.sign]
  exact ⟨neg_lt.mp hm, hp⟩

/-- Spins in different clusters are uncorrelated. -/
theorem signCorrelation_of_not_linked {i j : V} (h : ¬ G.Linked D i j) :
    G.signCorrelation K ε D i j = 0 := by
  -- flip every spin of the cluster of `i`
  let S : (V → Bool) → V → Bool := fun σ v ↦ σ v ^^ decide (G.Linked D v i)
  have hS : Function.Involutive S := fun σ ↦ by
    funext v
    simp [S]
  have hscore (σ : V → Bool) : G.signScore K ε D (S σ) = G.signScore K ε D σ := by
    refine sum_congr rfl fun b hb ↦ ?_
    have hb' : G.Linked D (G.src b) i ↔ G.Linked D (G.dst b) i :=
      ⟨fun h ↦ Eq.trans (Eq.symm (G.edge_linked D hb)) h,
        fun h ↦ Eq.trans (G.edge_linked D hb) h⟩
    simp only [S, decide_eq_decide.mpr hb', Tilt.sign_xor]
    generalize decide (G.Linked D (G.dst b) i) = c
    have hc : Tilt.sign c * Tilt.sign c = 1 := by cases c <;> simp [Tilt.sign]
    linear_combination
      Tilt.sign (ε b) * K b * (Tilt.sign (σ (G.src b)) * Tilt.sign (σ (G.dst b))) * hc
  have hsum := Equiv.sum_comp hS.toPerm fun σ ↦
    exp (G.signScore K ε D σ) * (Tilt.sign (σ i) * Tilt.sign (σ j))
  have hflip (σ : V → Bool) : exp (G.signScore K ε D (S σ)) *
        (Tilt.sign (S σ i) * Tilt.sign (S σ j)) =
      -(exp (G.signScore K ε D σ) * (Tilt.sign (σ i) * Tilt.sign (σ j))) := by
    have hi : S σ i = !σ i := by
      simp only [S, show G.Linked D i i from rfl, decide_true, Bool.xor_true]
    have hj : S σ j = σ j := by
      have : ¬ G.Linked D j i := fun hji ↦ h (Eq.symm hji)
      simp only [S, this, decide_false, Bool.xor_false]
    rw [hscore, hi, hj]
    cases σ i <;> cases σ j <;> simp [Tilt.sign]
  simp only [Function.Involutive.coe_toPerm, hflip, sum_neg_distrib] at hsum
  rw [signCorrelation_eq, show ∑ σ : V → Bool,
    exp (G.signScore K ε D σ) * (Tilt.sign (σ i) * Tilt.sign (σ j)) = 0 by linarith, zero_div]

private theorem exp_bond (x : ℝ) (b c d : Bool) :
    exp (Tilt.sign b * x * (Tilt.sign c * Tilt.sign d)) =
      cosh x + Tilt.sign b * sinh x * (Tilt.sign c * Tilt.sign d) := by
  cases b <;> cases c <;> cases d <;>
    simp [Tilt.sign, cosh_add_sinh, ← sub_eq_add_neg, cosh_sub_sinh]

section Edges

variable [DecidableEq E]

/-- Adding the edge `e` multiplies the partition function by a factor linear in the correlation. -/
theorem signPartition_insert {e : E} (he : e ∉ D) :
    G.signPartition K ε (insert e D) = G.signPartition K ε D *
      (cosh (K e) + Tilt.sign (ε e) * sinh (K e) *
        G.signCorrelation K ε D (G.src e) (G.dst e)) := by
  have hs : ∑ σ : V → Bool, exp (G.signScore K ε (insert e D) σ) =
      cosh (K e) * (∑ σ : V → Bool, exp (G.signScore K ε D σ)) +
        Tilt.sign (ε e) * sinh (K e) * ∑ σ : V → Bool, exp (G.signScore K ε D σ) *
          (Tilt.sign (σ (G.src e)) * Tilt.sign (σ (G.dst e))) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [signScore, sum_insert he, exp_add, exp_bond, ← signScore]
    ring
  have h0 := (G.spinSum_pos K ε D).ne'
  rw [signPartition, signPartition, signCorrelation_eq, hs]
  field_simp

private theorem bond_factor_pos (x : ℝ) (b : Bool) {m : ℝ} (hm : |m| ≤ 1) :
    0 < cosh x + Tilt.sign b * sinh x * m := by
  have hb : |Tilt.sign b| = 1 := by cases b <;> simp [Tilt.sign]
  have h : |Tilt.sign b * sinh x * m| < cosh x := by
    rw [abs_mul, abs_mul, hb, one_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) hm).trans_lt ?_
    exact abs_lt_of_sq_lt_sq (by rw [cosh_sq]; exact lt_add_one _) (cosh_pos x).le
  linarith [(abs_lt.mp h).1]

private theorem average_comp {Ω : Type*} [Fintype Ω] [Nonempty Ω] {T : Ω → Ω}
    (hT : Function.Involutive T) (f : Ω → ℝ) :
    (Weight.uniform Ω).expect (fun x ↦ f (T x)) = (Weight.uniform Ω).expect f := by
  simp only [Weight.expect, Weight.uniform, one_smul]
  exact congrArg _ (Equiv.sum_comp hT.toPerm f)

/-- To average `f` it is enough to know `f x + f (T x)` for a measure-preserving involution. -/
private theorem average_pair {Ω : Type*} [Fintype Ω] [Nonempty Ω] {T : Ω → Ω}
    (hT : Function.Involutive T) {f g : Ω → ℝ} (h : ∀ x, f x + f (T x) = g x) :
    (Weight.uniform Ω).expect f = 1 / 2 * (Weight.uniform Ω).expect g := by
  rw [← show (fun x ↦ f x + f (T x)) = g from funext h, Weight.expect_add, average_comp hT]
  ring

/-- The edge step: the average of `log Ẑ` grows by half the average of
`log (1 + sinh² (K e) (1 - m²))`, where `m` is the correlation of the endpoints of `e` before `e`
is added. -/
theorem average_log_signPartition_insert [Fintype E] {e : E} (he : e ∉ D) :
    (Weight.uniform (E → Bool)).expect (fun ε ↦ log (G.signPartition K ε (insert e D))) =
      (Weight.uniform (E → Bool)).expect (fun ε ↦ log (G.signPartition K ε D)) +
        1 / 2 * (Weight.uniform (E → Bool)).expect (fun ε ↦
          log (1 + sinh (K e) ^ 2 *
            (1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2))) := by
  let T : (E → Bool) → E → Bool := fun ε ↦ Function.update ε e (!ε e)
  have hT : Function.Involutive T := fun ε ↦ by simp [T]
  have hscore (ε : E → Bool) : G.signScore K (T ε) D = G.signScore K ε D := by
    funext σ
    refine sum_congr rfl fun b hb ↦ ?_
    simp only [T, Function.update_of_ne (ne_of_mem_of_not_mem hb he)]
  rw [average_pair hT (g := fun ε ↦ (2 : ℝ) • log (G.signPartition K ε D) +
      log (1 + sinh (K e) ^ 2 * (1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2))),
    Weight.expect_add, Weight.expect_smul, smul_eq_mul]
  · ring
  intro ε
  have hZ : G.signPartition K (T ε) D = G.signPartition K ε D := by
    simp only [signPartition, hscore]
  have hm : G.signCorrelation K (T ε) D (G.src e) (G.dst e) =
      G.signCorrelation K ε D (G.src e) (G.dst e) := by
    simp only [signCorrelation, hscore]
  have hs : Tilt.sign (T ε e) = -Tilt.sign (ε e) := by
    simp only [T, Function.update_self]
    cases ε e <;> simp [Tilt.sign]
  have ha := G.abs_signCorrelation_le_one K ε D (G.src e) (G.dst e)
  have hp := bond_factor_pos (K e) (ε e) ha
  have hq := bond_factor_pos (K e) (!ε e) ha
  have hn : Tilt.sign (!ε e) = -Tilt.sign (ε e) := by cases ε e <;> simp [Tilt.sign]
  rw [hn] at hq
  have h2 : Tilt.sign (ε e) ^ 2 = 1 := by cases ε e <;> simp [Tilt.sign]
  rw [G.signPartition_insert K ε D he, G.signPartition_insert K (T ε) D he, hZ, hm, hs,
    log_mul (G.signPartition_pos K ε D).ne' hp.ne',
    log_mul (G.signPartition_pos K ε D).ne' hq.ne', add_add_add_comm, ← log_mul hp.ne' hq.ne',
    smul_eq_mul, two_mul]
  congr 2
  linear_combination cosh_sq (K e) -
    sinh (K e) ^ 2 * G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2 * h2

/-- Summing over spins that are forced to agree at `i` and `j`. -/
private theorem sum_update_spin {i j : V} (h : i ≠ j) (f : (V → Bool) → ℝ) :
    ∑ σ : V → Bool, f (Function.update σ j (σ i)) =
      ∑ σ : V → Bool, (1 + Tilt.sign (σ i) * Tilt.sign (σ j)) * f σ := by
  let T : (V → Bool) → V → Bool := fun σ ↦ Function.update σ j (!σ j)
  have hT : Function.Involutive T := fun σ ↦ by simp [T]
  have hsplit (σ : V → Bool) : f (Function.update σ j (σ i)) =
      (if σ j = σ i then f σ else 0) + (if σ j = σ i then 0 else f (T σ)) := by
    by_cases hc : σ j = σ i
    · rw [ite_eq_left hc, ite_eq_left hc, add_zero, ← hc, Function.update_eq_self]
    · rw [ite_eq_right hc, ite_eq_right hc, zero_add]
      simp only [T, show (!σ j) = σ i by revert hc; cases σ j <;> cases σ i <;> simp]
  have hflip : ∑ σ : V → Bool, (if σ j = σ i then 0 else f (T σ)) =
      ∑ σ : V → Bool, (if σ j = σ i then f σ else 0) := by
    rw [← Equiv.sum_comp hT.toPerm]
    refine sum_congr rfl fun σ _ ↦ ?_
    change (if T σ j = T σ i then 0 else f (T (T σ))) = _
    rw [hT σ]
    simp only [T, Function.update_self, Function.update_of_ne h]
    cases σ j <;> cases σ i <;> simp
  simp_rw [hsplit]
  rw [sum_add_distrib, hflip, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ ↦ ?_
  cases hi : σ i <;> cases hj : σ j <;> norm_num [Tilt.sign] <;> ring

omit [DecidableEq E] in
/-- Contracting an edge multiplies the partition function by `1 + m`. -/
theorem signPartition_contract {e : E} (h : G.src e ≠ G.dst e) :
    (G.contract e).signPartition K ε D = G.signPartition K ε D *
      (1 + G.signCorrelation K ε D (G.src e) (G.dst e)) := by
  have hc (σ : V → Bool) : (fun v ↦ σ (G.collapse e v)) =
      Function.update σ (G.dst e) (σ (G.src e)) := by
    funext v
    by_cases hv : v = G.dst e
    · rw [hv, collapse_dst, Function.update_self]
    · rw [G.collapse_of_ne hv, Function.update_of_ne hv]
  have hs : ∑ σ : V → Bool, exp ((G.contract e).signScore K ε D σ) =
      (∑ σ : V → Bool, exp (G.signScore K ε D σ)) +
        ∑ σ : V → Bool, exp (G.signScore K ε D σ) *
          (Tilt.sign (σ (G.src e)) * Tilt.sign (σ (G.dst e))) := by
    have hg (σ : V → Bool) : (G.contract e).signScore K ε D σ =
        G.signScore K ε D (Function.update σ (G.dst e) (σ (G.src e))) := by
      rw [← hc]
      rfl
    simp_rw [hg]
    rw [sum_update_spin h fun σ ↦ exp (G.signScore K ε D σ), ← sum_add_distrib]
    exact sum_congr rfl fun σ _ ↦ by ring
  have h0 := (G.spinSum_pos K ε D).ne'
  rw [signPartition, signPartition, signCorrelation_eq, hs]
  field_simp

/-- The sign change on the edges with exactly one end at `i`. -/
private def gaugeSigns (i : V) (ε : E → Bool) : E → Bool :=
  fun b ↦ ε b ^^ (decide (G.src b = i) ^^ decide (G.dst b = i))

omit [Fintype V] [DecidableEq E] in
private theorem gaugeSigns_involutive (i : V) : Function.Involutive (G.gaugeSigns i) := by
  intro ε
  funext b
  simp [gaugeSigns]

omit [DecidableEq E] in
/-- A gauge change at one endpoint keeps the partition function and reverses the correlation. -/
private theorem gauge_correlation {i j : V} (h : i ≠ j) :
    G.signPartition K (G.gaugeSigns i ε) D = G.signPartition K ε D ∧
      G.signCorrelation K (G.gaugeSigns i ε) D i j = -G.signCorrelation K ε D i j := by
  let S : (V → Bool) → V → Bool := fun σ v ↦ σ v ^^ decide (v = i)
  have hS : Function.Involutive S := fun σ ↦ by
    funext v
    simp [S]
  have hscore (σ : V → Bool) :
      G.signScore K (G.gaugeSigns i ε) D σ = G.signScore K ε D (S σ) := by
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [gaugeSigns, S, Tilt.sign_xor]
    ring
  have hsum (f : (V → Bool) → ℝ) :
      ∑ σ : V → Bool, exp (G.signScore K (G.gaugeSigns i ε) D σ) * f σ =
        ∑ σ : V → Bool, exp (G.signScore K ε D σ) * f (S σ) := by
    rw [← Equiv.sum_comp hS.toPerm fun σ ↦ exp (G.signScore K ε D σ) * f (S σ)]
    refine sum_congr rfl fun σ _ ↦ ?_
    change _ = exp (G.signScore K ε D (S σ)) * f (S (S σ))
    rw [hscore, hS σ]
  have hZ : ∑ σ : V → Bool, exp (G.signScore K (G.gaugeSigns i ε) D σ) =
      ∑ σ : V → Bool, exp (G.signScore K ε D σ) := by
    simpa only [mul_one] using hsum fun _ ↦ 1
  refine ⟨by rw [signPartition, signPartition, hZ], ?_⟩
  rw [signCorrelation_eq, signCorrelation_eq, hZ, hsum, ← neg_div, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun σ _ ↦ ?_
  have hi : S σ i = !σ i := by simp [S]
  have hj : S σ j = σ j := by simp [S, h.symm]
  rw [hi, hj, ← mul_neg]
  cases σ i <;> cases σ j <;> simp [Tilt.sign]

/-- The contraction step: contracting `e` changes the average of `log Ẑ` by half the average of
`log (1 - m²)`, where `m` is the correlation of the endpoints of `e`. -/
theorem average_log_signPartition_contract [Fintype E] {e : E} (h : G.src e ≠ G.dst e) :
    (Weight.uniform (E → Bool)).expect (fun ε ↦ log ((G.contract e).signPartition K ε D)) =
      (Weight.uniform (E → Bool)).expect (fun ε ↦ log (G.signPartition K ε D)) +
        1 / 2 * (Weight.uniform (E → Bool)).expect (fun ε ↦
          log (1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2)) := by
  have hm (ε : E → Bool) :
      0 < 1 + G.signCorrelation K ε D (G.src e) (G.dst e) ∧
        0 < 1 - G.signCorrelation K ε D (G.src e) (G.dst e) := by
    have := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (G.signCorrelation_sq_lt_one K ε D h))
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hlog (ε : E → Bool) : log ((G.contract e).signPartition K ε D) =
      log (G.signPartition K ε D) + log (1 + G.signCorrelation K ε D (G.src e) (G.dst e)) := by
    rw [G.signPartition_contract K ε D h,
      log_mul (G.signPartition_pos K ε D).ne' (hm ε).1.ne']
  simp_rw [hlog]
  rw [Weight.expect_add]
  refine congrArg _ (average_pair (G.gaugeSigns_involutive (G.src e)) fun ε ↦ ?_)
  rw [(G.gauge_correlation K ε D h).2, ← sub_eq_add_neg, ← log_mul (hm ε).1.ne' (hm ε).2.ne']
  congr 1
  ring

end Edges

end StatMech.Network
