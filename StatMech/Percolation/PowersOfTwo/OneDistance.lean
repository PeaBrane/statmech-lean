module

public import StatMech.Percolation.PowersOfTwo.Superpose

/-!
# Split pairs at one distance

Open each pair `{x, y}` of integers independently with probability `1 - exp (-K |x - y|)`. Call `x`
defective if its window shows at least `n` points of its cluster, but the whole cluster has fewer
than `M₁`. The points `x` and `x + d` are split if both are rich, neither is defective, and they lie
in different clusters of `{1, …, N}`. The bound for their density has four terms. Lower the rate at
the distance `d` by at most `U`. Then the clusters of `x` and `x + d` can only fall below `M` points
if a pair of the lost part touches them. If both still have `M` points and differ, the bound for two
large clusters applies. Otherwise `x` and `x + d` are connected, but not inside `{1, …, N}`.

* `Defective`, `Split`, `splitDensity`: the definitions.
* `splitDensity_le`: the bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open scoped ENNReal
open Peapods.LongRange
open StatMech.Network (openBonds)
namespace StatMech.Excess

/-- `x` is rich, but its cluster has fewer than `M` points. In the paper `M = M₁`, `n = n₁`,
`R = L / 4`. -/
def Defective (R n M : ℕ) (x : ℤ) : Set (Config 1) :=
  {ω | ω ∈ Rich R n x ∧ (cluster ω (point x)).encard < M}

/-- `x` and `x + d` are rich and not defective, and they lie in different clusters of
`{1, …, N}`. -/
def Split (N R n M d : ℕ) (x : ℕ) : Set (Config 1) :=
  {ω | ω ∈ Rich R n x \ Defective R n M x ∧ ω ∈ Rich R n (x + d) \ Defective R n M (x + d) ∧
    ¬Renorm.Joined N ω (x - 1) (x + d - 1)}

/-- The paper's `β(d)`: the mean number of `x` with `1 ≤ x < x + d ≤ N` for which `Split` occurs,
divided by `N`. -/
def splitDensity (K : ℕ → ℝ≥0) (N R n M d : ℕ) : ℝ :=
  (∑ x ∈ Icc 1 (N - d), (lineLaw K).real (Split N R n M d x)) / N

namespace OneDistance
open TwoClusters (seenFrom)
open Superpose
open Renorm (Joined real_seenFrom)

variable {K H : ℕ → ℝ≥0} {N R n m M₁ d x c : ℕ} {w : ℝ≥0} {M a : ℝ} {ω : Config 1}
  {u v y z : Vertex 1}

/-! ### Open pairs at one distance -/

theorem measure_open_le (K : ℕ → ℝ≥0) (e : Pair 1) :
    lineLaw K {ω | ω e = true} ≤ pairRate K e := by
  have h := ThresholdBlocks.law_exists (fun e ↦ openProb (pairRate K e)) {e}
  simp only [mem_singleton, exists_eq_left, prod_singleton, sub_sub_cancel] at h
  have h' : (lineLaw K).real {ω | ω e = true} ≤ pairRate K e :=
    h.trans_le (Bond.activation_le _)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top]
  exact h'

theorem measure_exists_open_le (d : ℕ) (w : ℝ≥0) (z : Vertex 1) :
    lineLaw (Pi.single d w) {η | ∃ y, η s(z, y) = true} ≤ 2 * w := by
  have h₀ : {η : Config 1 | ∃ y, η s(z, y) = true} = ⋃ y, {η | η s(z, y) = true} := by
    ext η
    simp
  rw [h₀]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum fun y ↦ measure_open_le _ _).trans ?_)
  rw [tsum_eq_sum (s := {z + point d, z - point d}) fun y hy ↦ ?_]
  · refine (sum_le_card_nsmul _ _ (w : ℝ≥0∞) fun y _ ↦ ?_).trans ?_
    · rw [pairRate_mk, ENNReal.coe_le_coe, Pi.single_apply]
      split_ifs
      exacts [le_rfl, zero_le]
    · rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast card_le_two
  · rw [pairRate_mk, Pi.single_eq_of_ne, ENNReal.coe_zero]
    intro h
    simp only [mem_insert, mem_singleton, not_or] at hy
    have h' : y 0 = z 0 + d ∨ y 0 = z 0 - d := by omega
    rcases h' with h' | h'
    · refine hy.1 (funext fun i ↦ ?_)
      rw [Subsingleton.elim i 0, h']
      rfl
    · refine hy.2 (funext fun i ↦ ?_)
      rw [Subsingleton.elim i 0, h']
      rfl

/-! ### Clusters that grow when pairs are added -/

/-- The first configuration has fewer than `m` points in the cluster of `y`, and a pair that is open
in the second one touches this cluster. -/
def Grow (m : ℕ) (y : Vertex 1) : Set (Config 1 × Config 1) :=
  {c | (cluster c.1 y).encard < m ∧ ∃ z, Connected c.1 y z ∧ ∃ z', c.2 s(z, z') = true}

theorem mem_grow {c : Config 1 × Config 1} (h : (cluster c.1 y).encard < m)
    (h' : (m : ℕ∞) ≤ (cluster (merge c) y).encard) : c ∈ Grow m y := by
  refine ⟨h, ?_⟩
  by_contra! hno
  refine h.not_ge (h'.trans (Set.encard_le_encard fun z hz ↦ ?_))
  change Connected (merge c) y z at hz
  change Connected c.1 y z
  induction hz with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    have h₁ := hab.2
    simp only [merge, Bool.or_eq_true] at h₁
    exact ih.tail ⟨hab.1, h₁.resolve_right (hno a ih b)⟩

theorem measurableSet_le_encard (m : ℕ) (y : Vertex 1) :
    MeasurableSet {ω : Config 1 | (m : ℕ∞) ≤ (cluster ω y).encard} := by
  have : {ω : Config 1 | (m : ℕ∞) ≤ (cluster ω y).encard} =
      ⋃ T ∈ {T : Finset (Vertex 1) | #T = m}, ⋂ z ∈ T, {ω | Connected ω y z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    constructor
    · intro h
      obtain ⟨T, hT, h⟩ := TwoClusters.exists_finset h
      exact ⟨T, hT, h⟩
    · rintro ⟨T, rfl, h⟩
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard h
  rw [this]
  exact .biUnion (Set.to_countable _) fun T _ ↦ .biInter T.countable_toSet fun z _ ↦
    measurableSet_connected y z

theorem measurableSet_grow (m : ℕ) (y : Vertex 1) : MeasurableSet (Grow m y) := by
  have h₁ : MeasurableSet {c : Config 1 × Config 1 | (cluster c.1 y).encard < m} := by
    have h : {c : Config 1 × Config 1 | (cluster c.1 y).encard < m} =
        (Prod.fst ⁻¹' {ω | (m : ℕ∞) ≤ (cluster ω y).encard})ᶜ := by
      ext c
      simp
    rw [h]
    exact (measurable_fst (measurableSet_le_encard m y)).compl
  have h₂ : {c : Config 1 × Config 1 | ∃ z, Connected c.1 y z ∧ ∃ z', c.2 s(z, z') = true} =
      ⋃ z, {c | Connected c.1 y z} ∩ ⋃ z', {c | c.2 s(z, z') = true} := by
    ext c
    simp
  have h₃ : Grow m y = {c | (cluster c.1 y).encard < m} ∩
      {c | ∃ z, Connected c.1 y z ∧ ∃ z', c.2 s(z, z') = true} := rfl
  rw [h₃, h₂]
  refine h₁.inter ?_
  exact .iUnion fun z ↦ (measurable_fst (measurableSet_connected y z)).inter (.iUnion fun z' ↦
    measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const)

theorem real_grow_le (H : ℕ → ℝ≥0) (d : ℕ) (w : ℝ≥0) (hM : 0 < M) (y : Vertex 1) :
    ((lineLaw H).prod (lineLaw (Pi.single d w))).real (Grow ⌈M⌉₊ y) ≤ 2 * M * w := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (Measure.prod_apply_le (measurableSet_grow _ y)).trans ((lintegral_mono
    (g := fun _ ↦ ENNReal.ofReal (2 * M * w)) fun ω ↦ ?_).trans_eq (by simp))
  by_cases hω : (cluster ω y).encard < ⌈M⌉₊
  swap
  · have : Prod.mk ω ⁻¹' Grow ⌈M⌉₊ y = ∅ := Set.eq_empty_of_forall_notMem fun η h ↦ hω h.1
    simp [this]
  have hfin : (cluster ω y).Finite := Set.encard_lt_top_iff.mp (lt_top_of_lt hω)
  have hcard : (#hfin.toFinset : ℝ) ≤ M := by
    rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_lt] at hω
    exact (Nat.lt_ceil.mp hω).le
  have hsub : Prod.mk ω ⁻¹' Grow ⌈M⌉₊ y ⊆
      ⋃ z ∈ hfin.toFinset, {η : Config 1 | ∃ z', η s(z, z') = true} := by
    rintro η ⟨-, z, hz, h⟩
    exact Set.mem_biUnion (hfin.mem_toFinset.mpr hz) h
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((sum_le_card_nsmul _ _ _ fun z _ ↦ measure_exists_open_le d w z).trans ?_))
  have he : #hfin.toFinset • (2 * (w : ℝ≥0∞)) = ENNReal.ofReal (#hfin.toFinset * (2 * w)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat,
      nsmul_eq_mul]
  rw [he]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 2 * w)
  linarith

/-! ### Translations -/

theorem connected_seenFrom_iff :
    Connected (seenFrom c ω) u v ↔ Connected ω (u + point c) (v + point c) := by
  constructor
  · intro h
    exact h.lift (fun x ↦ x + point c) fun a b h ↦ ⟨fun he ↦ h.1 (add_left_injective _ he), h.2⟩
  · intro h
    have h' : Connected (seenFrom c ω) (u + point c - point c) (v + point c - point c) :=
      h.lift (fun x ↦ x - point c) fun a b h ↦
        ⟨fun he ↦ h.1 (sub_left_injective he), by simpa [seenFrom] using h.2⟩
    rwa [add_sub_cancel_right, add_sub_cancel_right] at h'

theorem encard_seenFrom :
    (cluster (seenFrom c ω) u).encard = (cluster ω (u + point c)).encard := by
  rw [← (add_left_injective (point c)).encard_image]
  congr 1
  ext v
  simp only [Set.mem_image, cluster, Set.mem_ofPred_eq, connected_seenFrom_iff]
  constructor
  · rintro ⟨v', h, rfl⟩
    exact h
  · intro h
    exact ⟨v - point c, by rwa [sub_add_cancel], sub_add_cancel _ _⟩

theorem point_add (x d : ℕ) : point d + point x = point ((x : ℤ) + d) :=
  funext fun _ ↦ add_comm (d : ℤ) x

/-- Two different clusters with at least `m` points, for the points `x` and `x + d`. -/
theorem real_two_le (K : ℕ → ℝ≥0) (hd : 0 < d) (hm : 0 < m) (x : ℕ) (ha : 0 < a)
    (h : a ≤ (openProb (K d) : ℝ) * m) :
    (lineLaw K).real {ω | ¬Connected ω (point x) (point ((x : ℤ) + d)) ∧
      (m : ℕ∞) ≤ (cluster ω (point x)).encard ∧
      (m : ℕ∞) ≤ (cluster ω (point ((x : ℤ) + d))).encard} ≤ 11 / √a := by
  have hG : MeasurableSet {ω : Config 1 | ¬Connected ω 0 (point d) ∧
      (m : ℕ∞) ≤ (cluster ω 0).encard ∧ (m : ℕ∞) ≤ (cluster ω (point d)).encard} :=
    (measurableSet_connected _ _).compl.inter
      ((measurableSet_le_encard m _).inter (measurableSet_le_encard m _))
  have h₁ := real_seenFrom K x hG
  simp only [Set.mem_ofPred_eq, connected_seenFrom_iff, encard_seenFrom, zero_add, point_add] at h₁
  rw [h₁, le_div_iff₀ (Real.sqrt_pos.mpr ha)]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) measureReal_nonneg).trans
    (two_clusters_le K hd hm)

/-- `x` and `x + d` are connected on the line, but not inside `{1, …, N}`. -/
theorem real_outside (K : ℕ → ℝ≥0) (hx : 1 ≤ x) :
    (lineLaw K).real ({ω | Connected ω (point x) (point ((x : ℤ) + d))} \
      {ω | Joined N ω (x - 1) (x + d - 1)}) =
        lineLinkProb K d - (lineLaw K).real {ω | Joined N ω (x - 1) (x + d - 1)} := by
  have h₁ := real_seenFrom K x (measurableSet_connected 0 (point d))
  simp only [Set.mem_ofPred_eq, connected_seenFrom_iff, zero_add, point_add] at h₁
  have hsub : {ω : Config 1 | Joined N ω (x - 1) (x + d - 1)} ⊆
      {ω | Connected ω (point x) (point ((x : ℤ) + d))} := by
    rintro ω ⟨_, _, h⟩
    have h := connected_of_linked h
    simp only at h
    have e₁ : (1 : ℤ) + ((x - 1 : ℕ) : ℤ) = x := by omega
    have e₂ : (1 : ℤ) + ((x + d - 1 : ℕ) : ℤ) = x + d := by omega
    rwa [e₁, e₂] at h
  rw [measureReal_sdiff hsub (measurableSet_joined _ _ _), h₁]
  rfl

/-! ### The bound for one pair -/

theorem real_split_le (H : ℕ → ℝ≥0) (w : ℝ≥0) (hx : 1 ≤ x) (hd : 0 < d) (hM : 0 < M)
    (hM₁ : M ≤ M₁) (ha : 0 < a) (h : a ≤ (openProb (H d) : ℝ) * ⌈M⌉₊) :
    (lineLaw (H + Pi.single d w)).real (Split N R n M₁ d x) ≤ 4 * M * w + 11 / √a +
      (lineLinkProb H d - (lineLaw H).real {ω | Joined N ω (x - 1) (x + d - 1)}) := by
  have hm : (⌈M⌉₊ : ℕ∞) ≤ M₁ := Nat.cast_le.mpr (Nat.ceil_le.mpr hM₁)
  let S : Set (Config 1) := {ω | (⌈M⌉₊ : ℕ∞) ≤ (cluster ω (point x)).encard ∧
    (⌈M⌉₊ : ℕ∞) ≤ (cluster ω (point ((x : ℤ) + d))).encard ∧ ¬Joined N ω (x - 1) (x + d - 1)}
  have hS : MeasurableSet S := (measurableSet_le_encard _ _).inter
    ((measurableSet_le_encard _ _).inter (measurableSet_joined _ _ _).compl)
  have hsub : Split N R n M₁ d x ⊆ S := fun ω ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ ↦
    ⟨hm.trans (not_lt.mp fun h ↦ h₂ ⟨h₁, h⟩), hm.trans (not_lt.mp fun h ↦ h₄ ⟨h₃, h⟩), h₅⟩
  refine (measureReal_mono hsub).trans ?_
  rw [← lineLaw_add, map_measureReal_apply measurable_merge hS]
  set A : Set (Config 1) := {ω | ¬Connected ω (point x) (point ((x : ℤ) + d)) ∧
    (⌈M⌉₊ : ℕ∞) ≤ (cluster ω (point x)).encard ∧
    (⌈M⌉₊ : ℕ∞) ≤ (cluster ω (point ((x : ℤ) + d))).encard} with hA
  set B : Set (Config 1) := {ω | Connected ω (point x) (point ((x : ℤ) + d))} \
    {ω | Joined N ω (x - 1) (x + d - 1)} with hB
  have hcover : merge ⁻¹' S ⊆ (Grow ⌈M⌉₊ (point x) ∪ Grow ⌈M⌉₊ (point ((x : ℤ) + d))) ∪
      (A ×ˢ Set.univ ∪ B ×ˢ Set.univ) := by
    rintro c ⟨h₁, h₂, h₃⟩
    by_cases h₄ : (cluster c.1 (point x)).encard < ⌈M⌉₊
    · exact .inl (.inl (mem_grow h₄ h₁))
    by_cases h₅ : (cluster c.1 (point ((x : ℤ) + d))).encard < ⌈M⌉₊
    · exact .inl (.inr (mem_grow h₅ h₂))
    by_cases h₆ : Connected c.1 (point x) (point ((x : ℤ) + d))
    · exact .inr (.inr ⟨⟨h₆, fun h ↦ h₃ (joined_merge h)⟩, trivial⟩)
    · exact .inr (.inl ⟨⟨h₆, not_lt.mp h₄, not_lt.mp h₅⟩, trivial⟩)
  have hprod (T : Set (Config 1)) :
      ((lineLaw H).prod (lineLaw (Pi.single d w))).real (T ×ˢ Set.univ) = (lineLaw H).real T := by
    rw [measureReal_prod_prod]
    simp
  have h₁ := (measureReal_mono (μ := (lineLaw H).prod (lineLaw (Pi.single d w))) hcover).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
      (measureReal_union_le _ _)))
  rw [hprod, hprod, hB, real_outside H hx] at h₁
  have h₂ := real_two_le H hd (Nat.ceil_pos.mpr hM) x ha h
  have h₃ := real_grow_le H d w hM (point x)
  have h₄ := real_grow_le H d w hM (point ((x : ℤ) + d))
  linarith

theorem le_openProb {κ r : ℝ≥0} (h : (κ : ℝ) / 2 ≤ r) :
    (κ : ℝ) / (2 + κ) ≤ (openProb r : ℝ) := by
  have h₁ : Real.exp (-r) ≤ 2 / (2 + κ) := by
    have h₂ := Real.add_one_le_exp (r : ℝ)
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have h₂ : (κ : ℝ) / (2 + κ) = 1 - 2 / (2 + κ) := by
    field_simp
    ring
  change _ ≤ 1 - Real.exp (-r)
  linarith

end OneDistance

variable {K : ℕ → ℝ≥0}

/-- **The estimate at one distance.** For `1 ≤ d < N`, `0 < U ≤ K d / 2`, `0 < M ≤ M₁` and
`n₀ ≤ N`, the density of split pairs at distance `d` is at most
`4 M U + 11 √((2 + K d) / (K d M)) + n₀ / N + (c_K(N) - c_K(n₀)) / (N U)`. -/
theorem splitDensity_le (hK : Summable K) {N R n M₁ d n₀ : ℕ} {M U : ℝ} (hd : 0 < d) (hdN : d < N)
    (hU : 0 < U) (hUK : U ≤ K d / 2) (hM : 0 < M) (hM₁ : M ≤ M₁) (hn₀ : n₀ ≤ N) :
    splitDensity K N R n M₁ d ≤ 4 * M * U + 11 * √((2 + K d) / (K d * M)) + n₀ / N +
      (deficit K N - deficit K n₀) / (N * U) := by
  lift U to ℝ≥0 using hU.le
  have hU' : 0 < U := NNReal.coe_pos.mp hU
  have hκ : (0 : ℝ) < K d := by linarith
  have hUK' : U ≤ K d := NNReal.coe_le_coe.mp (by linarith)
  obtain ⟨w, H, hw, hH, hle⟩ := Superpose.exists_lowered hK hd hdN hU' hUK' hn₀
  have hw' : (w : ℝ) ≤ U := NNReal.coe_le_coe.mpr hw
  have hHd : (H d : ℝ) + w = K d := by
    rw [← hH, Pi.add_apply, Pi.single_eq_same, NNReal.coe_add]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set a : ℝ := (K d : ℝ) / (2 + K d) * M with ha
  have ha₀ : 0 < a := by positivity
  have hap : a ≤ (openProb (H d) : ℝ) * ⌈M⌉₊ :=
    mul_le_mul (OneDistance.le_openProb (by linarith)) (Nat.le_ceil M) hM.le (openProb (H d)).2.1
  have hsqrt : 11 / √a = 11 * √((2 + K d) / (K d * M)) := by
    rw [div_eq_mul_inv, ← Real.sqrt_inv, ha]
    congr 2
    field_simp
  have hx (x : ℕ) (hx : x ∈ Icc 1 (N - d)) := OneDistance.real_split_le (N := N) (R := R) (n := n)
    H w (mem_Icc.mp hx).1 hd hM hM₁ ha₀ hap
  rw [hH, hsqrt] at hx
  set C := 4 * M * w + 11 * √((2 + K d) / (K d * M))
  have hC : C ≤ 4 * M * U + 11 * √((2 + K d) / (K d * M)) :=
    add_le_add_left (mul_le_mul_of_nonneg_left hw' (by positivity)) _
  have hC₀ : 0 ≤ C := by positivity
  have hsum : ∑ x ∈ Icc 1 (N - d), (lineLaw K).real (Split N R n M₁ d x) ≤
      N * C + (n₀ + (deficit K N - deficit K n₀) / U) := by
    refine (sum_le_sum hx).trans ?_
    rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hC₀) hle
  have h₁ : splitDensity K N R n M₁ d ≤
      (N * C + (n₀ + (deficit K N - deficit K n₀) / U)) / N :=
    div_le_div_of_nonneg_right hsum hN.le
  have h₂ : (N * C + (n₀ + (deficit K N - deficit K n₀) / U)) / N =
      C + n₀ / N + (deficit K N - deficit K n₀) / (N * U) := by
    field_simp
    ring
  linarith

end StatMech.Excess
