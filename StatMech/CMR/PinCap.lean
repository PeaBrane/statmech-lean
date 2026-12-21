module

public import StatMech.CMR.PinShift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A quantitative cap on the effect of a future pin

Of the at most twelve incident edges, retain up to six with unexposed neighbors.
Bound each remaining spin by minus. A cubic bound on the inverse hyperbolic tangent
gives a linear lower estimate on the resulting nonpositive range of local fields.
It suffices to estimate the individual neighboring means, with no independence needed.
-/
@[expose] public section
noncomputable section
open Classical Finset Real

namespace StatMech.CMR.SequentialForcing
open Reveal

private theorem tanh_derivative (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hc := (cosh_pos x).ne'
  have hd := (hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) hc
  rw [show tanh = fun y ↦ sinh y / cosh y by ext y; exact tanh_eq_sinh_div_cosh y]
  convert hd using 1
  field_simp

/-- On the positive half-line the derivative of this cubic in tanh is at most one. -/
theorem tanh_cubic_le {x : ℝ} (hx : 0 ≤ x) : tanh x + tanh x ^ 3 / 3 ≤ x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  let f (y : ℝ) := tanh y + tanh y ^ 3 / 3
  have hd (y : ℝ) : HasDerivAt f (1 - tanh y ^ 4) y := by
    have ht := tanh_derivative y
    convert ht.fun_add ((ht.fun_pow 3).div_const 3) using 1
    norm_num
    ring
  obtain ⟨y, _, he⟩ := exists_hasDerivAt_eq_slope f (fun y ↦ 1 - tanh y ^ 4) hx
    (fun y _ ↦ (hd y).continuousAt.continuousWithinAt) (fun y _ ↦ hd y)
  have hle := he.ge.trans (sub_le_self _ (by positivity))
  simpa [f] using (div_le_iff₀ (sub_pos.mpr hx)).mp hle

/-- A linear minorant in a lower bound on the nonpositive part of the field. -/
theorem tanh_minorant {r z a : ℝ} (hr : 0 ≤ r) (ha : a ≤ 0) (haz : a ≤ z) :
    a ≤ (1 + r ^ 2) * tanh z + 2 * r ^ 3 / 3 := by
  rcases le_total 0 z with hz | hz
  · have ht : 0 ≤ tanh z := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.mpr hz) (cosh_pos _).le
    exact ha.trans (by positivity)
  have ht : 0 ≤ tanh (-z) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr (neg_nonneg.mpr hz)) (cosh_pos _).le
  have hsq := mul_nonneg (sq_nonneg (tanh (-z) - r)) (add_nonneg ht (mul_nonneg zero_le_two hr))
  have hc := tanh_cubic_le (neg_nonneg.mpr hz)
  rw [tanh_neg] at hsq hc
  linarith only [hc, hsq, haz]

variable {V E : Type*} [DecidableEq V] [Fintype V]

private theorem spinMean_lower {μ : Weight (Finset V)} {x : V} {r : ℝ}
    (hr : 0 ≤ r) (f g : Finset V → ℝ)
    (he : spinMean μ x = μ.expect fun X ↦ tanh (f X))
    (hg : ∀ X, g X ≤ 0 ∧ g X ≤ f X) (hm : -(r + r ^ 3 / 3) ≤ μ.expect g) :
    -r ≤ spinMean μ x := by
  have hh : μ.expect g ≤ μ.expect (fun X ↦ (1 + r ^ 2) • tanh (f X) + 2 * r ^ 3 / 3) :=
    μ.expect_mono fun X ↦ tanh_minorant hr (hg X).1 (hg X).2
  rw [Weight.expect_add, Weight.expect_smul, Weight.expect_const, smul_eq_mul, ← he] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 1 + r ^ 2 by positivity)
  linarith only [hh, hm]

variable [Fintype E] (G : Network V E) (K : E → ℝ) (h : V → ℝ)

omit [Fintype V] [Fintype E] in
private theorem spin_sum_range (hK : ∀ e, 0 ≤ K e ∧ K e ≤ 0.028) (S : Finset E)
    (y : E → V) (X : Finset V) :
    |∑ e ∈ S, K e * plusSpin X (y e)| ≤ S.card * (0.028 : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (hK e).1, plusSpin_eq]
  split <;> simpa using (hK e).2

/-- Under any conditioning that leaves `x` free, the crude pointwise field bound
gives a uniform lower bound on its mean, including at a neighbor of a future pin. -/
theorem spinMean_lower_401 (hK : ∀ e, 0 ≤ K e ∧ K e ≤ 0.028)
    (hh : ∀ x, -0.0841 ≤ h x) (x : V) (hdeg : (influenceEdges G x).card ≤ 12)
    {H : Finset V → Prop} (hp : 0 < event (ising G K h) H)
    (hx : ∀ X, H (insert x X) ↔ H (X.erase x)) :
    -0.401 ≤ spinMean (condition _ _ hp) x := by
  refine spinMean_lower (by norm_num) _ (fun _ ↦ -0.4201)
    (condition_ising_spinMean G K h x hp hx) ?_ ?_
  · intro X
    refine ⟨by norm_num, ?_⟩
    have hb := (abs_le.mp (spin_sum_range K hK (influenceEdges G x) (otherSite G x) X)).1
    have hd : ((influenceEdges G x).card : ℝ) ≤ 12 := by exact_mod_cast hdeg
    unfold neighborField
    linarith only [hh x, hb, hd]
  rw [Weight.expect_const]
  norm_num

/-- At most six incident edges may lead into the fixed set. Additional edges can be
bounded pessimistically by minus until at most six free contributions remain. -/
theorem spinMean_lower_310 (hK : ∀ e, 0 ≤ K e ∧ K e ≤ 0.028)
    (hh : ∀ x, -0.0841 ≤ h x) (hdeg : ∀ x, (influenceEdges G x).card ≤ 12)
    {H : Finset V → Prop} (hp : 0 < event (ising G K h) H)
    (F : Finset V) (hfree : ∀ y ∉ F, ∀ X, H (insert y X) ↔ H (X.erase y))
    (x : V) (hx : x ∉ F)
    (hc : (influenceEdges G x).card ≤ (futureEdges G F x).card + 6) :
    -0.31 ≤ spinMean (condition _ _ hp) x := by
  have hsize : (influenceEdges G x).card - 6 ≤ (futureEdges G F x).card := by omega
  obtain ⟨S, hs, hn⟩ := exists_subset_card_eq hsize
  have hs' : S ⊆ influenceEdges G x := hs.trans (filter_subset _ _)
  have hd := hdeg x
  have hs₆ : (S.card : ℝ) ≤ 6 := by exact_mod_cast (show S.card ≤ 6 by omega)
  have ht₆ : ((influenceEdges G x \ S).card : ℝ) ≤ 6 := by
    rw [card_sdiff_of_subset hs']
    exact_mod_cast (show (influenceEdges G x).card - S.card ≤ 6 by omega)
  let μ := condition _ _ hp
  let y := otherSite G x
  let g (X : Finset V) := -0.2521 + ∑ e ∈ S, K e * plusSpin X (y e)
  refine spinMean_lower (by norm_num) _ g (condition_ising_spinMean G K h x hp (hfree x hx)) ?_ ?_
  · intro X
    have hu := (abs_le.mp (spin_sum_range K hK S y X)).2
    have hl := (abs_le.mp (spin_sum_range K hK (influenceEdges G x \ S) y X)).1
    unfold g
    refine ⟨by linarith only [hu, hs₆], ?_⟩
    change _ ≤ h x + ∑ e ∈ influenceEdges G x, K e * plusSpin X (y e)
    rw [← sum_sdiff hs']
    linarith only [hl, ht₆, hh x]
  have hlower (e : E) (he : e ∈ S) : 0.028 * (-0.401) ≤ K e * spinMean μ (y e) := by
    have hne : y e ∉ F := (mem_filter.mp (hs he)).2
    exact (mul_le_mul_of_nonpos_right (hK e).2 (by norm_num : (-0.401 : ℝ) ≤ 0)).trans
      (mul_le_mul_of_nonneg_left (spinMean_lower_401 G K h hK hh (y e) (hdeg _) hp
        (hfree _ hne)) (hK e).1)
  have hsum := sum_le_sum hlower
  rw [sum_const, nsmul_eq_mul] at hsum
  change _ ≤ μ.expect (fun X ↦ -0.2521 + ∑ e ∈ S, K e * plusSpin X (y e))
  rw [Weight.expect_add, Weight.expect_const, expect_spinSum]
  linarith only [hsum, hs₆]

/-- At each stage every future pin has at most six incident edges to the prefix. -/
def SixEarlier (A : Finset V) (L : List V) : Prop :=
  ∀ (p l : List V), L = p ++ l → ∀ x ∈ l.toFinset ∩ A,
    (influenceEdges G x).card ≤ (futureEdges G p.toFinset x).card + 6

omit [Fintype V] in
/-- It suffices to count earlier edges just before each pin is itself queried. -/
theorem SixEarlier.of_pin_order (A : Finset V) (L : List V)
    (ho : ∀ (p : List V) (x : V) (l : List V), L = p ++ x :: l → x ∈ A →
      ((influenceEdges G x).filter fun e ↦ otherSite G x e ∈ p.toFinset).card ≤ 6) :
    SixEarlier G A L := by
  intro p l he x hx
  obtain ⟨hx', ha⟩ := mem_inter.mp hx
  obtain ⟨q, t, h⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hx')
  have hb := ho (p ++ q) x t (by rw [he, h, List.append_assoc]) ha
  have hsub : ((influenceEdges G x).filter fun e ↦ otherSite G x e ∈ p.toFinset).card ≤ 6 := by
    refine (card_le_card ?_).trans hb
    intro e he'
    obtain ⟨he₁, he₂⟩ := mem_filter.mp he'
    exact mem_filter.mpr ⟨he₁, List.mem_toFinset.mpr (List.mem_append_left _
      (List.mem_toFinset.mp he₂))⟩
  have hc := card_filter_add_card_filter_not (s := influenceEdges G x)
    (fun e ↦ otherSite G x e ∈ p.toFinset)
  unfold futureEdges
  omega

/-- The free mean at a future pin is at least `-0.31` for the whole interpolation.
The shift from the minus representative is nonnegative at every site. -/
theorem pinMeanLower_131 (hK : ∀ e, 0 ≤ K e ∧ K e ≤ 0.028)
    (hh : ∀ x, -0.0841 ≤ h x) (hdeg : ∀ x, (influenceEdges G x).card ≤ 12)
    (A : Finset V) {L : List V} (hl : L.Nodup) (ho : SixEarlier G A L) :
    PinMeanLower G K h A (fun _ ↦ 1.31) L := by
  intro p i l he _ Z _ s hs hp x hx
  have he' : L = (p ++ [i]) ++ l := by simpa using he
  have hset : (p ++ [i]).toFinset = insert i p.toFinset := by ext; simp
  have hpl : ((p ++ [i]) ++ l).Nodup := he' ▸ hl
  have hxf : x ∉ insert i p.toFinset := by
    rw [← hset]
    exact fun hy ↦ List.disjoint_left.mp hpl.disjoint (List.mem_toFinset.mp hy)
      (List.mem_toFinset.mp (mem_inter.mp hx).1)
  let h' := shiftField K h (futureEdges G p.toFinset i) (otherSite G i) (1 + s)
  have hh' (y : V) : -0.0841 ≤ h' y := by
    apply (hh y).trans
    refine le_add_of_nonneg_right (sum_nonneg fun e _ ↦ ?_)
    split
    · exact mul_nonneg (by linarith only [hs.1]) (hK e).1
    exact le_rfl
  have hc := ho (p ++ [i]) l he' x hx
  rw [hset] at hc
  refine le_trans (by norm_num : (1 : ℝ) - 1.31 ≤ -0.31) ?_
  exact spinMean_lower_310 G K h' hK hh' hdeg hp (insert i p.toFinset)
    (fun _ hy ↦ futureHistory_free hy (fun _ ↦ Iff.rfl)) x hxf hc

/-- With the degree and ordering bounds, the 1.31 certificate needs no spin-mean input. -/
theorem ising_pinRatioBound_131 (hK : ∀ e, 0 ≤ K e ∧ K e ≤ 0.028)
    (hh : ∀ x, -0.0841 ≤ h x) (hdeg : ∀ x, (influenceEdges G x).card ≤ 12)
    (A : Finset V) (B : V → ℝ) {L : List V} (hl : L.Nodup) (ho : SixEarlier G A L)
    (hb : PinSupersolutionWith G K A B (fun _ ↦ 1.31) L) :
    PinRatioBound (ising G K h) A B L (fun _ ↦ True) :=
  ising_pinRatioBound_of_supersolutionWith G K h (fun e ↦ (hK e).1) A B (fun _ ↦ 1.31) hl
    (pinMeanLower_131 G K h hK hh hdeg A hl ho) hb

omit [Fintype V] in
/-- The Dobrushin row bound holds even before deleting the fixed neighbors. -/
theorem futureEdges_row_le (hK : ∀ e, 0 ≤ K e ∧ K e ≤ 0.028)
    (hdeg : ∀ x, (influenceEdges G x).card ≤ 12) (F : Finset V) (x : V) :
    (∑ e ∈ futureEdges G F x, tanh (K e)) ≤ 0.336 := by
  have hd : (futureEdges G F x).card ≤ 12 := (card_le_card (filter_subset _ _)).trans (hdeg x)
  have hc : ((futureEdges G F x).card : ℝ) ≤ 12 := by exact_mod_cast hd
  have ht (e : E) (_ : e ∈ futureEdges G F x) : tanh (K e) ≤ 0.028 := by
    have hn : 0 ≤ tanh (K e) := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.mpr (hK e).1) (cosh_pos _).le
    exact (le_add_of_nonneg_right (by positivity)).trans
      ((tanh_cubic_le (hK e).1).trans (hK e).2)
  have hs := sum_le_sum ht
  rw [sum_const, nsmul_eq_mul] at hs
  linarith only [hs, hc]

/-- The constant supersolution gives a bound with no further certificate. More precise
spatial profiles can be supplied to `ising_pinRatioBound_131`. -/
theorem ising_pinRatioBound_incident_131 (hK : ∀ e, 0 ≤ K e ∧ K e ≤ 0.028)
    (hh : ∀ x, -0.0841 ≤ h x) (hdeg : ∀ x, (influenceEdges G x).card ≤ 12)
    (A : Finset V) {L : List V} (hl : L.Nodup) (ho : SixEarlier G A L) :
    PinRatioBound (ising G K h) A (fun i ↦ 1.31 * ∑ e ∈ influenceEdges G i, K e) L
      (fun _ ↦ True) := by
  apply ising_pinRatioBound_131 G K h hK hh hdeg A _ hl ho
  intro p i l _ _
  refine ⟨fun _ ↦ 1.31, fun _ _ ↦ le_rfl, ?_, ?_⟩
  · intro x _ _
    have hr := futureEdges_row_le G K hK hdeg (insert i p.toFinset) x
    refine ⟨hr.trans_lt (by norm_num), ?_⟩
    rw [← sum_mul]
    linarith only [hr]
  rw [← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun e _ _ ↦ (hK e).1)) (by norm_num)

end StatMech.CMR.SequentialForcing
