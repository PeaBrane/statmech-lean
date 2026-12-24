module

public import StatMech.Percolation.PowersOfTwo.Blocks
public import StatMech.Percolation.CriticalDensity.ScaleChoice

/-!
# Large clusters seen in a window

Open each pair `{x, y}` of integers independently with probability `1 - exp (-K |x - y|)`. If the
cluster of `0` is infinite, then its part inside `{-R, …, R}`, connected there, has at least `n`
points, up to an event of probability at most `2 n Φ(R) / R`, where `Φ(R) = ∑ d ≥ 1, min d R * K d`.

Suppose that the cluster of `0` inside the window has fewer than `n` points and that the cluster on
the line is larger. Then the open pairs that touch the first one have total length at least `R`, if
lengths are cut off at `R`. The mean of this sum is at most `2 n Φ(R)`: a pair touches the cluster
inside the window whether or not it is open, and an open pair can only make this cluster larger.

* `theta_sub_le_rich`: the bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange
open StatMech.Network (openBonds)
open StatMech.Excess.ScaleChoice (crossing)
open StatMech.Excess.ThresholdBlocks (splice measurable_splice map_splice law_exists)
namespace StatMech.Excess
namespace Window

variable {K : ℕ → ℝ≥0} {R n M : ℕ} {ω : Config 1} {u v x y z : ℤ}

/-! ### The cluster of `0` inside the window -/

/-- `z` lies in the cluster of `0` inside `{-R, …, R}`. -/
def Inside (R : ℕ) (ω : Config 1) (z : ℤ) : Prop :=
  ∃ i : Fin (2 * R + 1), z = -R + (i : ℕ) ∧
    (interval (2 * R + 1)).Linked (openBonds (seeBox R ω)) (center R) i

/-- The number of points of this cluster. -/
def number (R : ℕ) (ω : Config 1) : ℕ :=
  size (interval (2 * R + 1)) (openBonds (seeBox R ω)) (center R)

theorem inside_zero : Inside R ω 0 := ⟨center R, by simp [center], rfl⟩

theorem Inside.natAbs_le (h : Inside R ω z) : z.natAbs ≤ R := by
  obtain ⟨i, rfl, -⟩ := h
  omega

theorem Inside.step (h : Inside R ω u) (hv : v.natAbs ≤ R) (huv : u ≠ v)
    (ho : ω s(point u, point v) = true) : Inside R ω v := by
  obtain ⟨i, rfl, hi⟩ := h
  refine ⟨⟨(v + R).toNat, by omega⟩, by simp only; omega, hi.trans
    ((linked_see_iff _ _ ω _ _).mpr (.single ?_))⟩
  have he : (-R : ℤ) + ((v + R).toNat : ℕ) = v := by omega
  simp only [he]
  exact ⟨fun h ↦ huv (point_injective h), ho⟩

theorem Inside.induction {S : ℤ → Prop} (h₀ : S 0)
    (hs : ∀ u v, Inside R ω u → S u → v.natAbs ≤ R → u ≠ v → ω s(point u, point v) = true → S v)
    (h : Inside R ω z) : S z := by
  obtain ⟨i, rfl, hl⟩ := h
  have hi := (linked_see_iff _ _ ω _ _).mp hl
  clear hl
  induction hi with
  | refl => simpa [center] using h₀
  | @tail b c hab hbc ih =>
    exact hs _ _ ⟨b, rfl, (linked_see_iff _ _ ω _ _).mpr hab⟩ ih (by omega)
      (fun h ↦ hbc.1 (congrArg point h)) hbc.2

theorem card_inside_le {S : Finset ℤ} (hS : ∀ z ∈ S, Inside R ω z) : #S ≤ number R ω := by
  have hsub : S ⊆ (univ.filter fun i : Fin (2 * R + 1) ↦
      (interval (2 * R + 1)).Linked (openBonds (seeBox R ω)) (center R) i).image
        (fun i : Fin (2 * R + 1) ↦ (-R : ℤ) + (i : ℕ)) := fun z hz ↦ by
    obtain ⟨i, rfl, hi⟩ := hS z hz
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

/-! ### One more open pair -/

/-- The pair `{u, v}` has a point in the cluster. -/
def Touch (R : ℕ) (ω : Config 1) (u v : ℤ) : Prop := Inside R ω u ∨ Inside R ω v

theorem touch_of_update (h : Touch R (Function.update ω s(point u, point v) true) u v) :
    Touch R ω u v := by
  have key {z : ℤ} (hz : Inside R (Function.update ω s(point u, point v) true) z) :
      Inside R ω z ∨ Touch R ω u v := by
    refine hz.induction (S := fun z ↦ Inside R ω z ∨ Touch R ω u v) (.inl inside_zero)
      fun a b _ ha hb hab ho ↦ ?_
    rcases ha with ha | ha
    swap
    · exact .inr ha
    by_cases he : s(point a, point b) = s(point u, point v)
    · rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, -⟩
      · exact .inr (.inl (point_injective h ▸ ha))
      · exact .inr (.inr (point_injective h ▸ ha))
    · rw [Function.update_of_ne he] at ho
      exact .inl (ha.step hb hab ho)
  rcases h with h | h
  · exact (key h).elim .inl id
  · exact (key h).elim .inr id

theorem number_le_update (e : Pair 1) : number R ω ≤ number R (Function.update ω e true) := by
  refine size_mono _ (fun b hb ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩) _
  have hb : ω (linePair (-R) (2 * R + 1) b) = true := (mem_filter.mp hb).2
  change Function.update ω e true (linePair (-R) (2 * R + 1) b) = true
  by_cases he : linePair (-R) (2 * R + 1) b = e
  · rw [he, Function.update_self]
  · rwa [Function.update_of_ne he]

/-- The state of one pair is independent of the others. -/
theorem real_open_and (K : ℕ → ℝ≥0) (e : Pair 1) {A : Set (Config 1)} (hA : MeasurableSet A) :
    (lineLaw K).real {ω | ω e = true ∧ Function.update ω e true ∈ A} =
      openProb (pairRate K e) * (lineLaw K).real {ω | Function.update ω e true ∈ A} := by
  have hu : Measurable fun ω : Config 1 ↦ Function.update ω e true := by fun_prop
  have h₁ : MeasurableSet {ω : Config 1 | ω e = true} :=
    measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  have hm : MeasurableSet {ω : Config 1 | ω e = true ∧ Function.update ω e true ∈ A} :=
    h₁.inter (hu hA)
  have hpre : splice ({e} : Set (Pair 1)) ⁻¹' {ω | ω e = true ∧ Function.update ω e true ∈ A} =
      {ω | ω e = true} ×ˢ {ω | Function.update ω e true ∈ A} := by
    ext ⟨c, c'⟩
    have he : Function.update (splice ({e} : Set (Pair 1)) (c, c')) e true =
        Function.update c' e true := by
      funext a
      by_cases ha : a = e
      · subst ha
        simp
      · simp [splice, ha]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, he]
    simp [splice]
  have hp : (lineLaw K).real {ω | ω e = true} = openProb (pairRate K e) := by
    have h := law_exists (fun e ↦ openProb (pairRate K e)) {e}
    simp only [mem_singleton, exists_eq_left, prod_singleton, sub_sub_cancel] at h
    exact h
  rw [← hp, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
    ← Measure.prod_prod, ← hpre]
  congr 1
  conv_lhs => rw [lineLaw, ← map_splice {e}, Measure.map_apply (measurable_splice _) hm]
  rfl

/-- The pair `{u, v}` touches the cluster, and the cluster has fewer than `n` points. -/
def Small (R n : ℕ) (u v : ℤ) : Set (Config 1) := {ω | Touch R ω u v ∧ number R ω < n}

theorem measurableSet_small (R n : ℕ) (u v : ℤ) : MeasurableSet (Small R n u v) :=
  Interface.measurableSet_see (-R) (2 * R + 1) fun ξ ↦
    ((∃ i : Fin (2 * R + 1), u = -R + (i : ℕ) ∧
        (interval (2 * R + 1)).Linked (openBonds ξ) (center R) i) ∨
      ∃ i : Fin (2 * R + 1), v = -R + (i : ℕ) ∧
        (interval (2 * R + 1)).Linked (openBonds ξ) (center R) i) ∧
      size (interval (2 * R + 1)) (openBonds ξ) (center R) < n

theorem real_open_small_le (K : ℕ → ℝ≥0) (R n : ℕ) (u v : ℤ) :
    (lineLaw K).real {ω | ω s(point u, point v) = true ∧ ω ∈ Small R n u v} ≤
      K (u - v).natAbs * (lineLaw K).real (Small R n u v) := by
  have hsub : {ω : Config 1 | ω s(point u, point v) = true ∧ ω ∈ Small R n u v} ⊆
      {ω | ω s(point u, point v) = true ∧
        Function.update ω s(point u, point v) true ∈ Small R n u v} := fun ω ⟨h, h'⟩ ↦
    ⟨h, by rwa [Function.update_eq_self_iff.mpr h.symm]⟩
  have hsub' : {ω : Config 1 | Function.update ω s(point u, point v) true ∈ Small R n u v} ⊆
      Small R n u v := fun ω ⟨h, h'⟩ ↦ ⟨touch_of_update h, (number_le_update _).trans_lt h'⟩
  refine (measureReal_mono hsub).trans ((real_open_and K _ (measurableSet_small R n u v)).trans_le
    (mul_le_mul ?_ (measureReal_mono hsub') measureReal_nonneg (NNReal.coe_nonneg _)))
  have : (openProb (pairRate K s(point u, point v)) : ℝ) = 1 - Real.exp (-K (u - v).natAbs) := rfl
  rw [this]
  linarith [Real.add_one_le_exp (-(K (u - v).natAbs : ℝ))]

/-! ### Long open pairs -/

/-- The pairs `u < v` of points of `{-M, …, M}`. -/
def pairs (M : ℕ) : Finset (ℤ × ℤ) := (Icc (-M : ℤ) M ×ˢ Icc (-M : ℤ) M).filter fun p ↦ p.1 < p.2

/-- If the cluster in the window is joined to a point outside it, then the open pairs that touch it
have total length at least `R`. -/
theorem le_sum_length (hx : Inside R ω x) (hy : R < y.natAbs) (hyM : y.natAbs ≤ M)
    (ho : ω s(point x, point y) = true) :
    R ≤ ∑ p ∈ (pairs M).filter fun p ↦ ω s(point p.1, point p.2) = true ∧ Touch R ω p.1 p.2,
      min (p.1 - p.2).natAbs R := by
  set F := (pairs M).filter fun p ↦ ω s(point p.1, point p.2) = true ∧ Touch R ω p.1 p.2
  -- the numbers `t` such that a path from `0` to `y` has to cross from `t` to `t + 1` or back
  obtain ⟨I, hI, hIt⟩ : ∃ I : Finset ℤ, #I = R ∧ ∀ t ∈ I, ¬(y ≤ t ↔ 0 ≤ t) := by
    rcases le_or_gt 0 y with h | h
    · exact ⟨Ico 0 R, by simp, fun t ht ↦ by have := mem_Ico.mp ht; omega⟩
    · exact ⟨Ico (-R) 0, by simp, fun t ht ↦ by have := mem_Ico.mp ht; omega⟩
  have hcross (t : ℤ) (ht : t ∈ I) : ∃ p ∈ F, p.1 ≤ t ∧ t < p.2 := by
    by_contra! hno
    have hstep (a b : ℤ) (ha : Inside R ω a) (hb : b.natAbs ≤ M)
        (hab : ω s(point a, point b) = true) : b ≤ t ↔ a ≤ t := by
      have haM := ha.natAbs_le
      by_contra hne
      rcases lt_or_ge a b with h | h
      · have := hno (a, b) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩, h⟩, hab, .inl ha⟩)
        simp only at this
        omega
      · have := hno (b, a) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩, by
            simp only; omega⟩, by rwa [Sym2.eq_swap], .inr ha⟩)
        simp only at this
        omega
    have hxt : x ≤ t ↔ 0 ≤ t := hx.induction (S := fun z ↦ z ≤ t ↔ 0 ≤ t) Iff.rfl
      fun a b ha h hb _ hab ↦ (hstep a b ha (by omega) hab).trans h
    exact hIt t ht ((hstep x y hx hyM ho).trans hxt)
  calc R = #I := hI.symm
    _ ≤ #(F.biUnion fun p ↦ I.filter fun t ↦ p.1 ≤ t ∧ t < p.2) := card_le_card fun t ht ↦ by
        obtain ⟨p, hp, h⟩ := hcross t ht
        exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨ht, h⟩⟩
    _ ≤ ∑ p ∈ F, #(I.filter fun t ↦ p.1 ≤ t ∧ t < p.2) := card_biUnion_le
    _ ≤ _ := sum_le_sum fun p hp ↦ le_min ?_ ((card_filter_le _ _).trans_eq hI)
  refine (card_le_card (t := Ico p.1 p.2) fun t ht ↦
    mem_Ico.mpr (mem_filter.mp ht).2).trans_eq ?_
  have := (mem_filter.mp (mem_filter.mp hp).1).2
  rw [Int.card_Ico]
  omega

/-! ### The mean of the sum of the lengths -/

/-- The rate of a pair of length `d`, times the length cut off at `R`. -/
def weight (K : ℕ → ℝ≥0) (R d : ℕ) : ℝ := (min d R : ℕ) * K d

theorem weight_nonneg (K : ℕ → ℝ≥0) (R d : ℕ) : 0 ≤ weight K R d := by
  unfold weight
  positivity

theorem sum_weight_le (hK : Summable K) (S : Finset ℤ) (a : ℤ)
    (hS : (∀ z ∈ S, a < z) ∨ ∀ z ∈ S, z < a) :
    ∑ z ∈ S, weight K R (a - z).natAbs ≤ crossing K R := by
  have hinj : Set.InjOn (fun z : ℤ ↦ (a - z).natAbs - 1) S := fun z hz z' hz' h ↦ by
    simp only at h
    rcases hS with hS | hS <;>
    · have h₁ := hS z hz
      have h₂ := hS z' hz'
      omega
  have h := (summable_min hK R).sum_le_tsum (S.image fun z : ℤ ↦ (a - z).natAbs - 1)
    fun d _ ↦ mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  rw [sum_image hinj] at h
  refine le_trans (sum_le_sum fun z hz ↦ le_of_eq ?_) h
  have : (a - z).natAbs - 1 + 1 = (a - z).natAbs := by
    rcases hS with hS | hS <;>
    · have := hS z hz
      omega
  rw [this, weight]

/-- For every configuration the pairs that touch a small cluster have total weight at most
`2 n Φ(R)`. -/
theorem sum_weight_small_le (hK : Summable K) (ω : Config 1) :
    ∑ p ∈ pairs M, weight K R (p.1 - p.2).natAbs * (Small R n p.1 p.2).indicator 1 ω ≤
      2 * n * crossing K R := by
  have hΦ : 0 ≤ crossing K R := tsum_nonneg fun _ ↦
    mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  by_cases hn : number R ω < n
  swap
  · rw [sum_eq_zero fun p _ ↦ by
      rw [Set.indicator_of_notMem fun h : ω ∈ Small R n p.1 p.2 ↦ hn h.2, mul_zero]]
    positivity
  set A := (Icc (-M : ℤ) M).filter (Inside R ω)
  have hA : (#A : ℝ) ≤ n :=
    Nat.cast_le.mpr ((card_inside_le fun z hz ↦ (mem_filter.mp hz).2).trans hn.le)
  have hside (P : ℤ → ℤ → Prop) (hP : (∀ a z, P a z → a < z) ∨ ∀ a z, P a z → z < a) :
      ∑ a ∈ A, ∑ z ∈ (Icc (-M : ℤ) M).filter (P a), weight K R (a - z).natAbs ≤
        n * crossing K R := by
    refine (sum_le_sum fun a _ ↦ sum_weight_le hK _ a ?_).trans ?_
    · exact hP.imp (fun h z hz ↦ h a z (mem_filter.mp hz).2) fun h z hz ↦ h a z (mem_filter.mp hz).2
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hA hΦ
  have h₁ := hside (fun a z ↦ a < z) (.inl fun _ _ h ↦ h)
  have h₂ := hside (fun a z ↦ z < a) (.inr fun _ _ h ↦ h)
  have hpt (p : ℤ × ℤ) : weight K R (p.1 - p.2).natAbs *
      (Small R n p.1 p.2).indicator (1 : Config 1 → ℝ) ω ≤
        (if Inside R ω p.1 then weight K R (p.1 - p.2).natAbs else 0) +
          if Inside R ω p.2 then weight K R (p.1 - p.2).natAbs else 0 := by
    have hw := weight_nonneg K R (p.1 - p.2).natAbs
    by_cases h : ω ∈ Small R n p.1 p.2
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      rcases h.1 with h | h
      · rw [ite_eq_left h]
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · rw [ite_eq_left h]
        exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    · rw [Set.indicator_of_notMem h, mul_zero]
      split_ifs <;> positivity
  refine (sum_le_sum fun p _ ↦ hpt p).trans ?_
  rw [sum_add_distrib]
  have e₁ : ∑ p ∈ pairs M, (if Inside R ω p.1 then weight K R (p.1 - p.2).natAbs else 0) =
      ∑ a ∈ A, ∑ z ∈ (Icc (-M : ℤ) M).filter (a < ·), weight K R (a - z).natAbs := by
    rw [pairs, sum_filter, sum_product, sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rw [sum_filter]
    · simp
  have e₂ : ∑ p ∈ pairs M, (if Inside R ω p.2 then weight K R (p.1 - p.2).natAbs else 0) =
      ∑ a ∈ A, ∑ z ∈ (Icc (-M : ℤ) M).filter (· < a), weight K R (a - z).natAbs := by
    rw [pairs, sum_filter, sum_product_right, sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rw [sum_filter]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [← Int.natAbs_neg, neg_sub]
    · simp
  rw [e₁, e₂]
  refine (add_le_add (le_of_eq_of_le ?_ h₁) (le_of_eq_of_le ?_ h₂)).trans_eq (by ring) <;>
  · refine sum_congr rfl fun a _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext z
    simp only [mem_filter]

/-- The cluster in the window has fewer than `n` points and is joined to a point `y` outside with
`|y| ≤ M`. -/
def Exit (R n M : ℕ) : Set (Config 1) :=
  {ω | number R ω < n ∧ ∃ x y : ℤ, Inside R ω x ∧ R < y.natAbs ∧ y.natAbs ≤ M ∧
    ω s(point x, point y) = true}

theorem real_exit_le (hK : Summable K) (hR : 0 < R) (n M : ℕ) :
    (lineLaw K).real (Exit R n M) ≤ 2 * n * crossing K R / R := by
  let Y (p : ℤ × ℤ) : Set (Config 1) :=
    {ω | ω s(point p.1, point p.2) = true ∧ ω ∈ Small R n p.1 p.2}
  have hY (p : ℤ × ℤ) : MeasurableSet (Y p) :=
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
      (measurableSet_small R n p.1 p.2)
  have hi {A : Set (Config 1)} (hA : MeasurableSet A) (c : ℝ) :
      Integrable (fun ω ↦ c * A.indicator (1 : Config 1 → ℝ) ω) (lineLaw K) :=
    ((integrable_const (1 : ℝ)).indicator hA).const_mul c
  let f (ω : Config 1) : ℝ := ∑ p ∈ pairs M, (min (p.1 - p.2).natAbs R : ℕ) * (Y p).indicator 1 ω
  have hf (ω : Config 1) (hω : ω ∈ Exit R n M) : (R : ℝ) ≤ f ω := by
    obtain ⟨hn, x, y, hx, hy, hyM, ho⟩ := hω
    refine (Nat.cast_le.mpr (le_sum_length hx hy hyM ho)).trans_eq ?_
    rw [Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases h : ω s(point p.1, point p.2) = true ∧ Touch R ω p.1 p.2
    · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ Y p from ⟨h.1, h.2, hn⟩), Pi.one_apply,
        mul_one]
    · rw [ite_eq_right h, Set.indicator_of_notMem fun h' : ω ∈ Y p ↦ h ⟨h'.1, h'.2.1⟩, mul_zero]
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := lineLaw K) (f := f)
    (.of_forall fun ω ↦ sum_nonneg fun p _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    (integrable_finsetSum _ fun p _ ↦ hi (hY p) _) (R : ℝ)
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  rw [le_div_iff₀ hR', mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono
    (show Exit R n M ⊆ {ω | (R : ℝ) ≤ f ω} from hf)) hR'.le).trans (hM.trans ?_)
  rw [integral_finsetSum _ fun p _ ↦ hi (hY p) _]
  have hterm (p : ℤ × ℤ) : ∫ ω, ((min (p.1 - p.2).natAbs R : ℕ) : ℝ) *
      (Y p).indicator (1 : Config 1 → ℝ) ω ∂lineLaw K ≤
        ∫ ω, weight K R (p.1 - p.2).natAbs *
          (Small R n p.1 p.2).indicator (1 : Config 1 → ℝ) ω ∂lineLaw K := by
    rw [integral_const_mul, integral_const_mul, integral_indicator_one (hY p),
      integral_indicator_one (measurableSet_small R n p.1 p.2), weight, mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_open_small_le K R n p.1 p.2) (Nat.cast_nonneg _)
  refine (sum_le_sum fun p _ ↦ hterm p).trans ?_
  rw [← integral_finsetSum _ fun p _ ↦ hi (measurableSet_small R n p.1 p.2) _]
  refine (integral_mono (integrable_finsetSum _ fun p _ ↦ hi (measurableSet_small R n p.1 p.2) _)
    (integrable_const _) fun ω ↦ sum_weight_small_le hK ω).trans_eq ?_
  simp

/-- A larger cluster on the line leaves the window. -/
theorem largeAt_subset (R n : ℕ) : LargeAt n ⊆ Rich R n 0 ∪ ⋃ M, Exit R n M := by
  rintro ω ⟨T, rfl, hT⟩
  by_cases hω : ω ∈ Rich R #T 0
  · exact .inl hω
  have hn : number R ω < #T := by
    rw [Rich, zero_sub] at hω
    exact not_le.mp hω
  have hz : ∃ z ∈ T, ¬Inside R ω (z 0) := by
    by_contra! h
    have := card_inside_le (R := R) (ω := ω) (S := T.image fun z ↦ z 0) fun z hz ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact h a ha
    rw [card_image_of_injective _ fun a b h ↦ by
      rw [← point_apply_zero a, ← point_apply_zero b]
      exact congrArg point h] at this
    omega
  obtain ⟨z, hzT, hz⟩ := hz
  have key {z : Vertex 1} (h : Connected ω 0 z) : Inside R ω (z 0) ∨ ω ∈ ⋃ M, Exit R #T M := by
    induction h with
    | refl => exact .inl inside_zero
    | @tail b c _ hbc ih =>
      rcases ih with hb | hb
      swap
      · exact .inr hb
      have ho : ω s(point (b 0), point (c 0)) = true := by
        rw [point_apply_zero, point_apply_zero]
        exact hbc.2
      by_cases hc : (c 0).natAbs ≤ R
      · refine .inl (hb.step hc (fun h ↦ hbc.1 ?_) ho)
        rw [← point_apply_zero b, ← point_apply_zero c, h]
      · exact .inr (Set.mem_iUnion.mpr ⟨(c 0).natAbs, hn, b 0, c 0, hb, not_le.mp hc, le_rfl, ho⟩)
  exact .inr ((key (hT z hzT)).resolve_left hz)

end Window

variable {K : ℕ → ℝ≥0}

/-- **The window.** `0` is rich with probability at least `θ - 2 n Φ(R) / R`. For `R = L / 4` this
gives the paper's bound `θ - 8 n Φ(L) / L`. -/
theorem theta_sub_le_rich (hK : Summable K) {R : ℕ} (hR : 0 < R) (n : ℕ) :
    theta K - 2 * n * crossing K R / R ≤ (lineLaw K).real (Rich R n 0) := by
  have hmono : Monotone (Window.Exit R n) := fun M M' h ω ⟨hn, x, y, hx, hy, hyM, ho⟩ ↦
    ⟨hn, x, y, hx, hy, hyM.trans h, ho⟩
  have hexit : (lineLaw K).real (⋃ M, Window.Exit R n M) ≤ 2 * n * crossing K R / R :=
    le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (μ := lineLaw K) hmono)) (Window.real_exit_le hK hR n)
  have h := theta_le_large K n
  rw [← lineLaw_largeAt] at h
  have h' := (measureReal_mono (μ := lineLaw K) (Window.largeAt_subset R n)).trans
    (measureReal_union_le _ _)
  linarith

end StatMech.Excess
