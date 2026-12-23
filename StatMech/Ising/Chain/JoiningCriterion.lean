module

public import StatMech.Ising.Chain.JoiningLaw
public import StatMech.Ising.Chain.JoiningContraction

/-!
# Order from one large random-cluster component

Let the couplings be at least `b / d ^ 2` for large `d`, with `b` large. If in the free
random-cluster measure of one block some component has positive density with probability close to
`1`, then spins far from the ends of an interval with plus spins outside have means bounded below.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
open StatMech.RandomCurrent (spin)
open StatMech.RandomCurrent.Mixing (event)
open Peapods.LongRange (Config Connected InfiniteAt Adj cluster)
open StatMech.Excess StatMech.Excess.ThresholdBlocks StatMech.Excess.ThresholdRenorm
open StatMech.Excess.LayerCriterion (filled_one_iff)
namespace StatMech.IsingChain

open JoiningLaw

variable {K : ℕ → ℝ≥0}

/-- Some component of `A` has at least `r` points. -/
def HasLarge (N : ℕ) (r : ℝ) (A : Finset (IntervalEdge N)) : Prop :=
  ∃ x : Fin N, r ≤ ((univ.filter fun y ↦ (interval N).Linked A x y).card : ℝ)

theorem hasLarge_mono (N : ℕ) (r : ℝ) : Monotone (HasLarge N r) := by
  rintro A B h ⟨x, hx⟩
  exact ⟨x, hx.trans (Nat.cast_le.mpr (size_mono (interval N) h x))⟩

/-- Arbitrarily far from the ends of intervals with plus spins outside there are spins with means
at least a fixed positive number. -/
def Ordered (K : ℕ → ℝ≥0) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ (N : ℕ) (i : Fin N), n ≤ i ∧ (i : ℕ) + n < N ∧
    δ ≤ mean K N (plusField K N 0) fun σ ↦ spin (σ i)

namespace JoiningCriterion

theorem dense_iff {L : ℕ} {t : ℝ} {ξ : IntervalEdge L → Bool} :
    Dense L 1 t ξ ↔ HasLarge L (t * L) (openBonds ξ) :=
  exists_congr fun _ ↦ filled_one_iff

/-- A connection on the line is a connection in every interval that is large enough. -/
theorem linked_of_connected {ω : Config 1} {p z : Peapods.LongRange.Vertex 1}
    (h : Connected ω p z) : ∃ r : ℕ, ∀ (a : ℤ) (W : ℕ), a ≤ -r → r < a + W →
      ∃ u v : Fin W, a + (u : ℕ) = p 0 ∧ a + (v : ℕ) = z 0 ∧
        (interval W).Linked (openBonds (see a W ω)) u v := by
  induction h with
  | refl =>
    refine ⟨(p 0).natAbs, fun a W h1 h2 ↦ ?_⟩
    refine ⟨⟨(p 0 - a).toNat, by omega⟩, ⟨(p 0 - a).toNat, by omega⟩, ?_, ?_, rfl⟩ <;>
      simp only <;> omega
  | @tail b c _ hbc ih =>
    obtain ⟨r, h⟩ := ih
    refine ⟨max r (c 0).natAbs, fun a W h1 h2 ↦ ?_⟩
    obtain ⟨u, v, hu, hv, hl⟩ := h a W (by omega) (by omega)
    have hc : a + ((c 0 - a).toNat : ℤ) = c 0 := by omega
    refine ⟨u, ⟨(c 0 - a).toNat, by omega⟩, hu, hc, Eq.trans hl ?_⟩
    refine (linked_see_iff _ _ ω _ _).mpr (.single ?_)
    rw [hv, hc, point_apply_zero, point_apply_zero]
    exact hbc

/-- With positive probability some point of the block `0` lies in an infinite cluster, when large
components are likely in a block. -/
theorem exists_half_le : ∃ pstar D : ℝ, pstar < 1 ∧
    ∀ (K : ℕ → ℝ≥0) (L n₀ : ℕ) (b t : ℝ), 0 < L → 0 ≤ t → t ≤ 1 → 2 * n₀ ≤ t * L →
      2 ≤ b * t ^ 2 → 16 * D ≤ b * t ^ 2 → (∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) →
      pstar ≤ event (chainFK K L) (HasLarge L (t * L)) →
      ENNReal.ofReal (1 - 1 / 2) ≤ blockLaw K L (⋃ x : Fin L, InfiniteAt (site L 0 x)) := by
  obtain ⟨pstar, D, h1, h⟩ :=
    SiteBond.exists_infinite_cluster_of_environment one_lt_two (ε := 1 / 2) (by norm_num)
  refine ⟨pstar, D, h1, fun K L n₀ b t hL ht ht1 hn hab hD hK hp ↦ ?_⟩
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hnL : n₀ ≤ L := by
    have : (n₀ : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  let G : ℤ → Set (ℤ → IntervalEdge L → Bool) := fun k ↦ fill ⁻¹' good L 1 t k
  have hG (k : ℤ) : G k = {c | HasLarge L (t * L) (openBonds (c k))} := by
    ext c
    change Dense L 1 t (see (k * L) L (fill c)) ↔ _
    rw [see_fill, dense_iff]
    rfl
  have hind : iIndepSet G (samples K L) := by
    rw [funext hG]
    exact iIndepSet_samples _
  have key := h (ℤ → IntervalEdge L → Bool) (samples K L) G (fun c ↦ joinProb K L 1 t (fill c))
    (fun k ↦ measurable_fill (measurableSet_good k)) hind
    (fun k ↦ by rw [hG, samples_real]; exact hp)
    (fun c i j hi hj hij ↦ by
      refine le_trans ?_ (le_joinProb K (fill c) fun h ↦ by simp [h] at hij)
      have h2 := LayerCriterion.le_between_of_neighbors (zero_lt_two.trans_le hab) ht hK hL hn
        (filled_one_iff.mp (filled_chosen hi)) (filled_one_iff.mp (filled_chosen hj)) hij
      have h3 : D ≤ b * t ^ 2 / 16 := by linarith
      have h4 := h3.trans h2
      gcongr)
    (fun c i j hi hj hij ↦ by
      refine le_trans ?_ (le_joinProb K (fill c) fun h ↦ by simp [h] at hij)
      have h2 := ThresholdLayers.le_between_of_two_le zero_lt_two ht hab hK hL one_pos hnL
        (filled_chosen hi) (filled_chosen hj) hij
      rw [neg_div]
      gcongr) 0
  set A : Set (Config 1) := ⋃ x : Fin L, InfiniteAt (site L 0 x)
  have hA : MeasurableSet A :=
    .iUnion fun x ↦ Peapods.LongRange.measurableSet_infiniteAt (site L 0 x)
  rw [blockLaw, Measure.map_apply measurable_assemble hA,
    Measure.prod_apply (measurable_assemble hA)]
  refine key.trans (lintegral_mono fun c ↦ ?_)
  rw [← map_bridge, Measure.map_apply (Measurable.of_eval fun f ↦ measurable_to_bool ?_)
    (SiteBond.measurableSet_infinite_section _ 0)]
  · exact measure_mono fun η hη ↦ infiniteAt_of_cluster (w := fill c) hη
  · have : (fun η ↦ decide (η ∈ bridge L 1 t (fill c) f)) ⁻¹' {true} =
        bridge L 1 t (fill c) f := by
      ext η
      simp
    rw [this]
    exact measurableSet_bridge (fill c) f

/-- In the box of `2 m` blocks around `0`, some point of the block `0` is joined to a point at
distance more than `R` from `0`. -/
def Exits (L R m : ℕ) (A : Finset (IntervalEdge (2 * m * L))) : Prop :=
  ∃ x : Fin L, ∃ u v : Fin (2 * m * L), (u : ℕ) = x + m * L ∧
    ((v : ℕ) + R < m * L ∨ m * L + R < v) ∧ (interval (2 * m * L)).Linked A u v

theorem exits_mono (L R m : ℕ) : Monotone (Exits L R m) := by
  rintro A B h ⟨x, u, v, hu, hv, hl⟩
  exact ⟨x, u, v, hu, hv, (interval _).linked_mono A h hl⟩

/-- A point of block `0` in an infinite cluster is joined to far points in all large boxes. -/
theorem eventually_exits {L : ℕ} (R : ℕ) {ω : Config 1}
    (h : ω ∈ ⋃ x : Fin L, InfiniteAt (site L 0 x)) : ∃ m₀, ∀ m ≥ m₀,
      Exits L R m (openBonds (see ((-m : ℤ) * L) (2 * m * L) ω)) := by
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp h
  have hL : 0 < L := x.pos
  obtain ⟨z, hz, hzR⟩ : ∃ z ∈ cluster ω (site L 0 x), R < (z 0).natAbs := by
    by_contra! hno
    refine hx (((Set.finite_Icc (-R : ℤ) R).image point).subset fun z hz ↦ ?_)
    have := hno z hz
    exact ⟨z 0, ⟨by omega, by omega⟩, point_apply_zero z⟩
  obtain ⟨r, hr⟩ := linked_of_connected hz
  refine ⟨r + 1, fun m hm ↦ ?_⟩
  have hmL : m ≤ m * L := Nat.le_mul_of_pos_right m hL
  have hcast : (-m : ℤ) * L = -((m * L : ℕ) : ℤ) := by push_cast; ring
  have hcast' : ((2 * m * L : ℕ) : ℤ) = 2 * ((m * L : ℕ) : ℤ) := by push_cast; ring
  obtain ⟨u, v, hu, hv, hl⟩ := hr ((-m : ℤ) * L) (2 * m * L) (by omega) (by omega)
  have hp : site L 0 x 0 = (x : ℕ) := by simp [site, point]
  refine ⟨x, u, v, ?_, ?_, hl⟩
  · rw [hp, hcast] at hu
    omega
  · rw [hcast] at hv
    omega

theorem event_exists_le {E ι : Type*} [Fintype E] [Fintype ι] (μ : Weight (Finset E))
    (Q : ι → Finset E → Prop) : event μ (fun A ↦ ∃ i, Q i A) ≤ ∑ i, event μ (Q i) := by
  simp only [event_eq_sum, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun A _ ↦ ?_
  have h0 (i : ι) : 0 ≤ if Q i A then μ.prob A else 0 := by
    split_ifs
    exacts [μ.prob_nonneg A, le_rfl]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    refine le_trans ?_ (single_le_sum (fun i _ ↦ h0 i) (mem_univ i))
    rw [ite_eq_left hi]
  · exact sum_nonneg fun i _ ↦ h0 i

theorem event_mono {E : Type*} [Fintype E] (μ : Weight (Finset E)) {P Q : Finset E → Prop}
    (h : ∀ A, P A → Q A) : event μ P ≤ event μ Q := by
  refine Weight.expect_mono _ fun A ↦ ?_
  by_cases hp : P A
  · rw [ite_eq_left hp, ite_eq_left (h A hp)]
  · rw [ite_eq_right hp]
    split_ifs <;> norm_num

/-- An infinite cluster of the law with independent blocks gives order. -/
theorem ordered_of_half_le (hK : Summable K) {L : ℕ} (hL : 0 < L)
    (h : ENNReal.ofReal (1 - 1 / 2) ≤ blockLaw K L (⋃ x : Fin L, InfiniteAt (site L 0 x))) :
    Ordered K := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  refine ⟨1 / (4 * L), by positivity, fun n ↦ ?_⟩
  set R := L + n
  let E : ℕ → Set (Config 1) := fun m ↦
    {ω | Exits L R m (openBonds (see ((-m : ℤ) * L) (2 * m * L) ω))}
  have hmono : Monotone fun m₀ ↦ ⋂ m ≥ m₀, E m := fun m₀ m₁ h ω hω ↦
    Set.mem_iInter₂.mpr fun m hm ↦ Set.mem_iInter₂.mp hω m (le_trans h hm)
  have h1 : ENNReal.ofReal (1 / 4) < blockLaw K L (⋃ m₀, ⋂ m ≥ m₀, E m) := by
    refine lt_of_lt_of_le ?_ (h.trans (measure_mono fun ω hω ↦ ?_))
    · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    · obtain ⟨m₀, hm₀⟩ := eventually_exits R hω
      exact Set.mem_iUnion.mpr ⟨m₀, Set.mem_iInter₂.mpr hm₀⟩
  rw [hmono.measure_iUnion, lt_iSup_iff] at h1
  obtain ⟨m₀, hm₀⟩ := h1
  set m := max m₀ (R + 1)
  have h2 : 1 / 4 ≤ (blockLaw K L).real (E m) := by
    refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp ?_
    exact hm₀.le.trans (measure_mono fun ω hω ↦
      Set.mem_iInter₂.mp hω m (le_max_left m₀ (R + 1)))
  have h3 : 1 / 4 ≤ event (chainFK K (2 * m * L)) (Exits L R m) :=
    h2.trans (blockLaw_le_event K (-m : ℤ) (exits_mono L R m))
  have hm : R + 1 ≤ m * L := (le_max_right m₀ (R + 1)).trans (Nat.le_mul_of_pos_right m hL)
  have hW2 : 2 * m * L = m * L + m * L := by ring
  have hW : m * L - R + (2 * R + 1) ≤ 2 * m * L := by omega
  have h4 : ∑ _x : Fin L, 1 / (4 * L : ℝ) ≤
      ∑ x : Fin L, event (chainFK K (2 * m * L)) fun A ↦ ∃ u v : Fin (2 * m * L),
        (u : ℕ) = x + m * L ∧ ((v : ℕ) + R < m * L ∨ m * L + R < v) ∧
          (interval (2 * m * L)).Linked A u v := by
    refine le_trans (le_of_eq ?_) (h3.trans (event_exists_le _ _))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨x, -, hx⟩ := exists_le_of_sum_le ⟨⟨0, hL⟩, mem_univ _⟩ h4
  have hxL := x.isLt
  refine ⟨2 * R + 1, ⟨R + x, by omega⟩, by simp only; omega, by simp only; omega, ?_⟩
  refine hx.trans ((event_mono _ fun A ↦ ?_).trans (event_exit_le hK hW ⟨R + x, by omega⟩))
  rintro ⟨u, v, hu, hv, hl⟩
  refine ⟨v, by omega, ?_⟩
  have : shift (m * L - R) hW ⟨R + x, by omega⟩ = u := Fin.ext (by simp only [shift]; omega)
  rwa [this]

end JoiningCriterion

open JoiningCriterion

/-- **Order from one large component.** There are `pstar < 1` and `D` with the following property.
Let `K d ≥ b / d ^ 2` for `d ≥ n₀`, with `b t ^ 2 ≥ 2` and `b t ^ 2 ≥ 16 D` for some `t ∈ [0, 1]`,
and let `2 n₀ ≤ t L`. If in the free random-cluster measure on `L` points some component has at
least `t L` points with probability at least `pstar`, then `K` is ordered. -/
theorem ordered_of_large_component : ∃ pstar D : ℝ, pstar < 1 ∧
    ∀ (K : ℕ → ℝ≥0) (L n₀ : ℕ) (b t : ℝ), Summable K → 0 < L → 0 ≤ t → t ≤ 1 →
      2 * n₀ ≤ t * L → 2 ≤ b * t ^ 2 → 16 * D ≤ b * t ^ 2 → (∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) →
      pstar ≤ event (chainFK K L) (HasLarge L (t * L)) → Ordered K := by
  obtain ⟨pstar, D, h1, h⟩ := exists_half_le
  exact ⟨pstar, D, h1, fun K L n₀ b t hsum hL ht ht1 hn hab hD hK hp ↦
    ordered_of_half_le hsum hL (h K L n₀ b t hL ht ht1 hn hab hD hK hp)⟩

end StatMech.IsingChain
