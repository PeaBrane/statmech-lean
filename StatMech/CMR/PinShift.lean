module

public import StatMech.CMR.IsingPinFlip
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# The two conditional Ising laws of the pin interpolation

Represent the boundary spin by minus, then shift the field at each unexposed neighbor
by `(1 + s) K` per incident edge. Both conditional laws use this same external field.
They differ only in whether the future pins are imposed.
-/
@[expose] public section
noncomputable section
open Classical Finset Real

namespace StatMech.CMR.SequentialForcing
open Reveal

variable {V E : Type*}

/-- Common history and minus representative for the queried site, with restriction `P`. -/
def futureHistory (D Z : Finset V) (i : V) (P : Finset V → Prop) (X : Finset V) : Prop :=
  (pastAgrees D Z X ∧ i ∉ X) ∧ P X

variable [DecidableEq V] {D Z A : Finset V} {i : V} {l : List V}

theorem ordered_futureHistories (D Z : Finset V) (i : V) (A : Finset V) (l : List V) :
    OrderedHistories (futureHistory D Z i (fun _ ↦ True))
      (futureHistory D Z i (futurePins A l)) := by
  rintro X Y ⟨⟨hx, hi⟩, _⟩ ⟨⟨hy, hj⟩, hp⟩
  refine ⟨⟨⟨?_, ?_⟩, trivial⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro x h
    simp only [mem_inter, hx x h, hy x h, and_self]
  · exact fun hm ↦ hi (mem_inter.mp hm).1
  · intro x h
    simp only [mem_union, hx x h, hy x h, or_self]
  · simp [hi, hj]
  exact fun x hx' ha ↦ mem_union_right _ (hp x hx' ha)

theorem futureHistory_free {x : V} (hx : x ∉ insert i D) {P : Finset V → Prop}
    (hp : ∀ X, P (insert x X) ↔ P (X.erase x)) (X : Finset V) :
    futureHistory D Z i P (insert x X) ↔ futureHistory D Z i P (X.erase x) := by
  have hxi : i ≠ x := fun he ↦ hx (he ▸ mem_insert_self i D)
  have he : pastAgrees D Z (insert x X) ↔ pastAgrees D Z (X.erase x) := by
    refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
    have hjx : j ≠ x := fun h ↦ hx (h ▸ mem_insert_of_mem hj)
    simp [hjx]
  simp [futureHistory, hp, hxi, he]

theorem futurePins_free {x : V} (hx : x ∉ l.toFinset ∩ A) (X : Finset V) :
    futurePins A l (insert x X) ↔ futurePins A l (X.erase x) := by
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun ha ↦ ?_
  have hjx : j ≠ x := fun h ↦ hx (h ▸ mem_inter.mpr ⟨List.mem_toFinset.mpr hj, ha⟩)
  simp [hjx]

variable [Fintype V] [Fintype E] (G : Network V E) (K : E → ℝ) (h : V → ℝ)

/-- Ordinary Ising model with the spins adjacent to the query in a shifted field. -/
def futureIsing (D : Finset V) (i : V) (s : ℝ) : Weight (Finset V) :=
  ising G K (shiftField K h (futureEdges G D i) (otherSite G i) (1 + s))

/-- Equality of the two unnormalized weights, including the normalization factor
introduced by conditioning the shifted law. -/
theorem futureIsing_mass (D Z : Finset V) (i : V) (P : Finset V → Prop) (s : ℝ)
    (hp : 0 < event (futureIsing G K h D i s) (futureHistory D Z i P)) (X : Finset V) :
    (if P X then isingTiltBase G K h D Z i X * exp (s * futureField G K D i X) else 0) =
      (futureIsing G K h D i s).total * (condition _ _ hp).mass X := by
  by_cases hP : P X <;> by_cases hx : pastAgrees D Z X ∧ i ∉ X <;>
    simp [condition, futureHistory, Weight.prob, hP, hx, isingTiltBase,
      mul_inv_cancel_left₀ (Weight.total_pos _).ne']
  rw [futureIsing, ising_mass_shift, futureField, mul_assoc, ← exp_add, add_mul, one_mul]

/-- The interpolating mean is the mean future field under this conditioned Ising model. -/
theorem tiltMean_eq_futureIsing (D Z : Finset V) (i : V) (P : Finset V → Prop) (s : ℝ)
    (hp : 0 < event (futureIsing G K h D i s) (futureHistory D Z i P)) :
    tiltMean (isingTiltBase G K h D Z i) (futureField G K D i) P s =
      (condition _ _ hp).expect (futureField G K D i) := by
  let μ := futureIsing G K h D i s
  let ν := condition _ _ hp
  let g := futureField G K D i
  let w := isingTiltBase G K h D Z i
  have hd : tiltZ w g P s = μ.total * ν.total := by
    change tiltZ w g P s = μ.total * ∑ X, ν.mass X
    rw [tiltZ, mul_sum]
    exact sum_congr rfl fun X _ ↦ futureIsing_mass G K h D Z i P s hp X
  have hn : (∑ X, if P X then w X * exp (s * g X) * g X else 0) =
      μ.total * ∑ X, ν.mass X * g X := by
    rw [mul_sum]
    refine sum_congr rfl fun X _ ↦ ?_
    have he : (if P X then w X * exp (s * g X) else 0) = μ.total * ν.mass X :=
      futureIsing_mass G K h D Z i P s hp X
    rw [← mul_assoc, ← he, ite_mul, zero_mul]
  change tiltMean w g P s = ν.expect g
  rw [tiltMean, hd, hn, mul_div_mul_left _ _ μ.total_pos.ne', div_eq_inv_mul]
  simp only [Weight.expect, smul_eq_mul]

/-- The conditional laws exist for every compatible past, even for signed couplings. -/
theorem futureHistories_pos (hi : i ∉ D) (ha : i ∉ A) (hz : ∀ j ∈ D, j ∈ A → j ∈ Z)
    (l : List V) (s : ℝ) :
    0 < event (futureIsing G K h D i s) (futureHistory D Z i (fun _ ↦ True)) ∧
    0 < event (futureIsing G K h D i s) (futureHistory D Z i (futurePins A l)) := by
  let X := (Z ∪ A).erase i
  have hx : pastAgrees D Z X := by
    intro j hj
    have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
    simp only [X, mem_erase, hji, ne_eq, not_false_eq_true, true_and, mem_union]
    exact ⟨fun h ↦ h.elim id (hz j hj), Or.inl⟩
  have pos (P : Finset V → Prop) (hp : P X) :
      0 < event (futureIsing G K h D i s) (futureHistory D Z i P) := by
    rw [event_sum]
    refine sum_pos' (fun Y _ ↦ ?_) ⟨X, mem_univ _, ?_⟩
    · split
      · exact Weight.prob_nonneg _ Y
      exact le_rfl
    have ht : futureHistory D Z i P X := ⟨⟨hx, notMem_erase _ _⟩, hp⟩
    rw [ite_eq_left ht, Weight.prob]
    exact mul_pos (inv_pos.mpr (Weight.total_pos _)) (ising_mass_pos G K _ X)
  refine ⟨pos _ trivial, pos _ ?_⟩
  intro j _ hj
  exact mem_erase.mpr ⟨fun he ↦ ha (he ▸ hj), mem_union_right _ hj⟩

/-- The response is exactly the sum of edge couplings times spin-mean differences. -/
theorem futureResponse_eq_gap (D Z : Finset V) (i : V) (A : Finset V) (l : List V) (s : ℝ)
    (hp : 0 < event (futureIsing G K h D i s) (futureHistory D Z i (fun _ ↦ True)))
    (hq : 0 < event (futureIsing G K h D i s) (futureHistory D Z i (futurePins A l))) :
    let d := fun x ↦ spinMean (condition _ _ hq) x - spinMean (condition _ _ hp) x
    futureResponse G K h D Z i A l s =
      ∑ e ∈ futureEdges G D i, K e * d (otherSite G i e) := by
  unfold futureResponse
  dsimp only
  rw [tiltMean_eq_futureIsing G K h _ _ _ _ _ hq, tiltMean_eq_futureIsing G K h _ _ _ _ _ hp]
  exact expect_spinSum_sub K _ _ (futureEdges G D i) (otherSite G i)

omit [Fintype E] in
private theorem spinMean_past {μ : Weight (Finset V)} {P : Finset V → Prop}
    (hp : 0 < event μ (futureHistory D Z i P)) {x : V} (hx : x ∈ insert i D) :
    spinMean (condition _ _ hp) x = plusSpin (Z.erase i) x := by
  apply spinMean_condition_fixed
  rintro X ⟨⟨hX, hi⟩, _⟩
  by_cases he : x = i
  · simp [he, hi, plusSpin_eq]
  have hxD := (mem_insert.mp hx).resolve_left he
  simp [plusSpin_eq, he, hX x hxD]

/-- The two laws agree on exposed spins. On a free coordinate, Dobrushin comparison
therefore involves only neighbors outside the exposed set, including future pins. -/
theorem futureGap_estimates (hK : ∀ e, 0 ≤ K e) (D Z : Finset V) (i : V) (A : Finset V)
    (l : List V) (s : ℝ)
    (hp : 0 < event (futureIsing G K h D i s) (futureHistory D Z i (fun _ ↦ True)))
    (hq : 0 < event (futureIsing G K h D i s) (futureHistory D Z i (futurePins A l))) :
    let d := fun x ↦ spinMean (condition _ _ hq) x - spinMean (condition _ _ hp) x
    (∀ x, 0 ≤ d x ∧ d x ≤ 2) ∧
    (∀ x ∈ insert i D, d x = 0) ∧
    (∀ x ∈ l.toFinset ∩ A, d x = 1 - spinMean (condition _ _ hp) x) ∧
    (∀ x ∉ insert i D, x ∉ l.toFinset ∩ A →
      d x ≤ ∑ e ∈ futureEdges G (insert i D) x, tanh (K e) * d (otherSite G x e)) := by
  let μ := condition _ _ hp
  let ν := condition _ _ hq
  let d := fun x ↦ spinMean ν x - spinMean μ x
  have hz (x : V) (hx : x ∈ insert i D) : d x = 0 := by
    exact sub_eq_zero.mpr ((spinMean_past hq hx).trans (spinMean_past hp hx).symm)
  have ho := ordered_futureHistories D Z i A l
  let h' := shiftField K h (futureEdges G D i) (otherSite G i) (1 + s)
  refine ⟨fun x ↦ ⟨?_, ?_⟩, hz, ?_, ?_⟩
  · have hhol := (ising_holley G K h' hK).under ho hp hq
    exact sub_nonneg.mpr (Weight.expect_holley μ ν hhol (plusSpin_mono x))
  · change spinMean ν x - spinMean μ x ≤ 2
    linarith only [neg_one_le_spinMean μ x, spinMean_le_one ν x]
  · intro x hx
    refine congrArg (fun a ↦ a - spinMean μ x) (spinMean_condition_fixed hq x 1 ?_)
    rintro X ⟨_, hX⟩
    obtain ⟨hl, ha⟩ := mem_inter.mp hx
    simp [plusSpin_eq, hX x (List.mem_toFinset.mp hl) ha]
  intro x hx ha
  have hc := condition_ising_meanGap_le G K h' hK x ho hp hq
    (futureHistory_free hx (fun _ ↦ Iff.rfl)) (futureHistory_free hx (futurePins_free ha))
  refine hc.2.trans_eq (sum_subset (filter_subset _ _) ?_).symm
  intro e he he'
  have hmem : otherSite G x e ∈ insert i D := by
    by_contra ho'
    exact he' (mem_filter.mpr ⟨he, ho'⟩)
  exact mul_eq_zero_of_right _ (hz _ hmem)

/-- A supersolution on the remaining graph. The set `F` is fixed and `P` is the set of
future pins. The strict row bound is needed only at sites outside both sets. -/
def FreeSiteSupersolution (F P : Finset V) (u : V → ℝ) : Prop :=
  ∀ x ∉ F, x ∉ P →
    (∑ e ∈ futureEdges G F x, tanh (K e)) < 1 ∧
    (∑ e ∈ futureEdges G F x, tanh (K e) * u (otherSite G x e)) ≤ u x

/-- Compare at the largest positive excess over the supersolution. All edges from this
site end at other sites in the maximization domain, and a pin cannot maximize there. -/
theorem FreeSiteSupersolution.compare (hK : ∀ e, 0 ≤ K e) {F P : Finset V} {u d : V → ℝ}
    (hu : FreeSiteSupersolution G K F P u) (hp : ∀ x ∈ P, d x ≤ u x)
    (hd : ∀ x ∉ F, x ∉ P → d x ≤ ∑ e ∈ futureEdges G F x, tanh (K e) * d (otherSite G x e)) :
    ∀ x ∉ F, d x ≤ u x := by
  intro x hx
  by_contra! hdx
  let S := univ.filter fun y ↦ y ∉ F
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image (fun z ↦ d z - u z)
    ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have hpos : 0 < d y - u y := (sub_pos.mpr hdx).trans_le
    (hmax x (mem_filter.mpr ⟨mem_univ _, hx⟩))
  have hf := (mem_filter.mp hy).2
  have hn : y ∉ P := fun h ↦ (sub_nonpos.mpr (hp y h)).not_gt hpos
  obtain ⟨hr, hb⟩ := hu y hf hn
  have hdiff := sub_le_sub (hd y hf hn) hb
  rw [← sum_sub_distrib] at hdiff
  apply (lt_irrefl (d y - u y))
  calc
    _ ≤ _ := hdiff
    _ ≤ ∑ e ∈ futureEdges G F y, tanh (K e) * (d y - u y) := by
      refine sum_le_sum fun e he ↦ ?_
      have ht : 0 ≤ tanh (K e) := by
        rw [tanh_eq_sinh_div_cosh]
        exact div_nonneg (sinh_nonneg_iff.mpr (hK e)) (cosh_pos _).le
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left
        (hmax _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)) ht
    _ < d y - u y := by
      rw [← sum_mul]
      exact mul_lt_of_lt_one_left hpos hr

/-- A deterministic certificate for each split, using the site-dependent cap `C` on the
mean change at future pins. No inequality is imposed on the supersolution at known sites. -/
def PinSupersolutionWith (A : Finset V) (B C : V → ℝ) (L : List V) : Prop :=
  ∀ (p : List V) (i : V) (l : List V), L = p ++ i :: l → i ∉ A →
    ∃ u : V → ℝ, (∀ x ∈ l.toFinset ∩ A, C x ≤ u x) ∧
      FreeSiteSupersolution G K (insert i p.toFinset) (l.toFinset ∩ A) u ∧
      (∑ e ∈ futureEdges G p.toFinset i, K e * u (otherSite G i e)) ≤ B i

/-- With cap two only deterministic linear inequalities are left to check. -/
def PinSupersolution (A : Finset V) (B : V → ℝ) (L : List V) : Prop :=
  PinSupersolutionWith G K A B (fun _ ↦ 2) L

/-- The only extra probabilistic input for a sharper cap is a lower bound on the
free spin mean at each future pin, uniformly in compatible histories and boundary values. -/
def PinMeanLower (A : Finset V) (C : V → ℝ) (L : List V) : Prop :=
  ∀ (p : List V) (i : V) (l : List V), L = p ++ i :: l → i ∉ A →
    ∀ Z : Finset V, (∀ j ∈ p.toFinset, j ∈ A → j ∈ Z) → ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ∀ hp : 0 < event (futureIsing G K h p.toFinset i s)
        (futureHistory p.toFinset Z i (fun _ ↦ True)),
        ∀ x ∈ l.toFinset ∩ A, 1 - C x ≤ spinMean (condition _ _ hp) x

theorem futureFieldBound_of_supersolution (hK : ∀ e, 0 ≤ K e) (A : Finset V) (B C : V → ℝ)
    {L : List V} (hl : L.Nodup) (hm : PinMeanLower G K h A C L)
    (hb : PinSupersolutionWith G K A B C L) : FutureFieldBound G K h A B L := by
  intro p i l he ha Z hz s hs
  have hpl : (p ++ i :: l).Nodup := he ▸ hl
  have hi : i ∉ p.toFinset := fun hmem ↦
    List.disjoint_left.mp hpl.disjoint (List.mem_toFinset.mp hmem) (by simp)
  obtain ⟨hp, hq⟩ := futureHistories_pos G K h hi ha hz l s
  obtain ⟨u, hu, hsup, hsum⟩ := hb p i l he ha
  obtain ⟨_, _, hpin, hfree⟩ := futureGap_estimates G K h hK p.toFinset Z i A l s hp hq
  let d := fun x ↦ spinMean (condition _ _ hq) x - spinMean (condition _ _ hp) x
  have hd (x : V) (hx : x ∈ l.toFinset ∩ A) : d x ≤ u x := by
    refine (hpin x hx).trans_le (le_trans ?_ (hu x hx))
    exact sub_le_comm.mp (hm p i l he ha Z hz s hs hp x hx)
  have hc := hsup.compare G K hK hd hfree
  rw [futureResponse_eq_gap G K h _ _ _ _ _ _ hp hq]
  refine (sum_le_sum fun e he' ↦ ?_).trans hsum
  obtain ⟨he₁, he₂⟩ := mem_filter.mp he'
  have hnot : otherSite G i e ∉ insert i p.toFinset :=
    fun hm' ↦ (mem_insert.mp hm').elim (otherSite_ne G i he₁) he₂
  exact mul_le_mul_of_nonneg_left (hc _ hnot) (hK e)

/-- Sharp-cap version. The comparison uses the actual free Ising mean at a future pin. -/
theorem ising_pinRatioBound_of_supersolutionWith (hK : ∀ e, 0 ≤ K e) (A : Finset V)
    (B C : V → ℝ) {L : List V} (hl : L.Nodup) (hm : PinMeanLower G K h A C L)
    (hb : PinSupersolutionWith G K A B C L) :
    PinRatioBound (ising G K h) A B L (fun _ ↦ True) :=
  ising_pinRatioBound G K h A B hl (futureFieldBound_of_supersolution G K h hK A B C hl hm hb)

/-- The cap two is unconditional and makes the certificate independent of all fields. -/
theorem ising_pinRatioBound_of_supersolution (hK : ∀ e, 0 ≤ K e) (A : Finset V)
    (B : V → ℝ) {L : List V} (hl : L.Nodup) (hb : PinSupersolution G K A B L) :
    PinRatioBound (ising G K h) A B L (fun _ ↦ True) := by
  refine ising_pinRatioBound_of_supersolutionWith G K h hK A B (fun _ ↦ 2) hl ?_ hb
  intro p i l _ _ Z _ s _ hp x _
  linarith only [neg_one_le_spinMean (condition _ _ hp) x]

end StatMech.CMR.SequentialForcing
