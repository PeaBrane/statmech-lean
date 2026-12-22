module

public import StatMech.Percolation.CriticalDensity.InterfaceCount
public import StatMech.Percolation.CriticalDensity.InterfaceSum

/-!
# Two dense clusters on the two sides of a cut

Cut an interval at a point. The internal clusters of the two parts are independent of the pairs that
cross the cut. So the probability that no open pair joins dense pieces of the left part to dense
pieces of the right part is at most the exponential of minus the total rate between them. If the
pieces have density `t` in nearly all blocks at distance between `g` and `A` blocks from the cut,
this is about `(g / A) ^ (b t²)`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Config Pair)
namespace StatMech.Excess.Interface
open InterfaceSum (term)

variable {K : ℕ → ℝ≥0}

/-! ### Closed pairs chosen by independent bits -/

theorem lineLaw_closed (K : ℕ → ℝ≥0) (R : Finset (Pair 1)) :
    (lineLaw K).real {ω | ∀ e ∈ R, ω e = false} = Real.exp (-∑ e ∈ R, (pairRate K e : ℝ)) := by
  have h : {ω : Config 1 | ∀ e ∈ R, ω e = false} = (R : Set (Pair 1)).pi fun _ ↦ {false} := by
    ext ω
    simp [Set.mem_pi]
  rw [h, measureReal_def]
  unfold lineLaw OAI.ProductCylinder.law
  rw [Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _, ENNReal.toReal_prod,
    ← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun e _ ↦ ?_
  change (bernoulliMeasure true false (openProb (pairRate K e))).real {false} = _
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  simp [openProb, Bond.activation, unitInterval.coe_symm_eq]

/-- Bits decide on an event and on a set of further pairs of total rate at least `E`. Then the event
occurs and all chosen pairs are closed with probability at most `exp (-E)`. -/
theorem lineLaw_chosen_closed_le {F : Type*} [Fintype F] {ι : F → Pair 1} {G : (F → Bool) → Prop}
    {R : (F → Bool) → Finset (Pair 1)} {E : ℝ} (hR : ∀ ξ, ∀ e ∈ R ξ, ∀ a, ι a ≠ e)
    (hE : ∀ ξ, G ξ → E ≤ ∑ e ∈ R ξ, (pairRate K e : ℝ)) :
    (lineLaw K).real {ω | G (fun a ↦ ω (ι a)) ∧ ∀ e ∈ R fun a ↦ ω (ι a), ω e = false} ≤
      Real.exp (-E) := by
  let X : Config 1 → F → Bool := fun ω a ↦ ω (ι a)
  have hX : Measurable X := by fun_prop
  let T : (F → Bool) → Set (Config 1) := fun ξ ↦
    {ω | X ω = ξ ∧ G ξ ∧ ∀ e ∈ R ξ, ω e = false}
  have hsub : {ω | G (X ω) ∧ ∀ e ∈ R (X ω), ω e = false} ⊆ ⋃ ξ ∈ (univ : Finset (F → Bool)), T ξ :=
    fun ω hω ↦ Set.mem_biUnion (mem_coe.mpr (mem_univ (X ω))) ⟨rfl, hω⟩
  have hT (ξ) : (lineLaw K).real (T ξ) ≤ (lineLaw K).real (X ⁻¹' {ξ}) * Real.exp (-E) := by
    by_cases hG : G ξ
    · have h₁ := lineLaw_inter K (ι₁ := ι) (ι₂ := fun e : R ξ ↦ (e : Pair 1))
        (fun a e ↦ hR ξ e e.2 a) (fun η ↦ η = ξ) fun η ↦ ∀ e, η e = false
      have h₂ : (lineLaw K).real {ω | ∀ e : R ξ, ω e = false} ≤ Real.exp (-E) := by
        have : {ω : Config 1 | ∀ e : R ξ, ω e = false} = {ω | ∀ e ∈ R ξ, ω e = false} := by
          ext ω
          simp
        rw [this, lineLaw_closed]
        exact Real.exp_le_exp.mpr (neg_le_neg (hE ξ hG))
      refine le_trans (measureReal_mono fun ω hω ↦ ?_)
        (h₁.trans_le (mul_le_mul_of_nonneg_left h₂ measureReal_nonneg))
      exact ⟨hω.1, fun e ↦ hω.2.2 e e.2⟩
    · have : T ξ = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hG hω.2.1
      rw [this, measureReal_empty]
      positivity
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun ξ _ ↦ hT ξ).trans ?_))
  rw [← sum_mul, sum_measureReal_preimage_singleton _ fun ξ _ ↦ hX (measurableSet_singleton ξ)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one

/-! ### Dense pieces of internal clusters -/

/-- Some cluster has at least `s` points in the block `i`. -/
def Filled (n L : ℕ) (s : ℝ) (ξ : IntervalEdge n → Bool) (i : ℕ) : Prop :=
  ∃ z, s ≤ (cls (label n ξ) z ∩ blk n L 0 i).card

/-- The part in the block `i` of a chosen cluster with at least `s` points there. -/
def piece (n L : ℕ) (s : ℝ) (ξ : IntervalEdge n → Bool) (i : ℕ) : Finset (Fin n) :=
  if h : Filled n L s ξ i then cls (label n ξ) h.choose ∩ blk n L 0 i else ∅

theorem mem_piece {n L i : ℕ} {s : ℝ} {ξ : IntervalEdge n → Bool} {u : Fin n}
    (h : u ∈ piece n L s ξ i) : u ∈ blk n L 0 i ∧
      ∃ z, s ≤ (cls (label n ξ) z ∩ blk n L 0 i).card ∧ label n ξ z = label n ξ u := by
  unfold piece at h
  split_ifs at h with hf
  · obtain ⟨h₁, h₂⟩ := mem_inter.mp h
    exact ⟨h₂, _, hf.choose_spec, mem_cls.mp h₁⟩
  · exact absurd h (notMem_empty u)

theorem le_card_piece {n L i : ℕ} {s : ℝ} {ξ : IntervalEdge n → Bool} (h : Filled n L s ξ i) :
    s ≤ (piece n L s ξ i).card := by
  unfold piece
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The pair of the point `u` left of the cut `X` and the point `X + w`. -/
def cross (X : ℕ) {Y : ℕ} (u : Fin X) (w : Fin Y) : Pair 1 :=
  s(point (u : ℕ), point ((X : ℤ) + (w : ℕ)))

variable {X Y : ℕ}

theorem cross_injective : Function.Injective fun p : Fin X × Fin Y ↦ cross X p.1 p.2 := by
  rintro ⟨u, w⟩ ⟨u', w'⟩ h
  have h₁ := u.2
  have h₂ := u'.2
  rcases Sym2.eq_iff.mp h with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · have h₃ : ((u : ℕ) : ℤ) = (u' : ℕ) := point_injective h₃
    have h₄ : (X : ℤ) + (w : ℕ) = X + (w' : ℕ) := point_injective h₄
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  · have h₃ : ((u : ℕ) : ℤ) = X + (w' : ℕ) := point_injective h₃
    omega

theorem linePair_left_ne (e : IntervalEdge X) (u : Fin X) (w : Fin Y) :
    linePair 0 X e ≠ cross X u w := by
  intro h
  have h₁ := e.1.1.2
  have h₂ := e.1.2.2
  rcases Sym2.eq_iff.mp h with ⟨-, h₃⟩ | ⟨h₃, -⟩ <;>
  · have := point_injective h₃
    omega

theorem linePair_right_ne (e : IntervalEdge Y) (u : Fin X) (w : Fin Y) :
    linePair X Y e ≠ cross X u w := by
  intro h
  have h₁ := u.2
  rcases Sym2.eq_iff.mp h with ⟨h₃, -⟩ | ⟨-, h₃⟩ <;>
  · have := point_injective h₃
    omega

/-- The dense pieces left of the cut, in the blocks `x - 1 - p` with `g ≤ p < A`. -/
def leftPieces (X L x g A : ℕ) (s : ℝ) (ξ : IntervalEdge X → Bool) : Finset (Fin X) :=
  (Ico g A).biUnion fun p ↦ piece X L s ξ (x - 1 - p)

/-- The dense pieces right of the cut, in the blocks `p` with `g ≤ p < A`. -/
def rightPieces (Y L g A : ℕ) (s : ℝ) (ξ : IntervalEdge Y → Bool) : Finset (Fin Y) :=
  (Ico g A).biUnion fun p ↦ piece Y L s ξ p

/-- The number of blocks without a cluster of density `t`. -/
def unfilled (n L : ℕ) (s : ℝ) (m : ℕ) (ξ : IntervalEdge n → Bool) : ℕ :=
  ((range m).filter fun i ↦ ¬Filled n L s ξ i).card

/-- The total rate between dense pieces on the two sides of the cut. -/
theorem le_rate_pieces {L x y g A M R₀ : ℕ} {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hKb : ∀ d : ℕ, R₀ ≤ d → b ≤ (d : ℝ) ^ 2 * K d) (hL : 0 < L) (hR₀ : R₀ ≤ L) (hX : X = x * L)
    (hg : 1 ≤ g) (hgA : g ≤ A) (hAx : A ≤ x) (hAy : A ≤ y) {ξ : IntervalEdge X → Bool}
    {ξ' : IntervalEdge Y → Bool} (h₁ : unfilled X L (t * L) x ξ ≤ M)
    (h₂ : unfilled Y L (t * L) y ξ' ≤ M) :
    b * t ^ 2 * (Real.log (A / (2 * (g + 1))) - 1 - 2 * M / g) ≤
      ∑ u ∈ leftPieces X L x g A (t * L) ξ, ∑ w ∈ rightPieces Y L g A (t * L) ξ',
        (K (X + w - u) : ℝ) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  set P := (Ico g A).filter fun p ↦ Filled X L (t * L) ξ (x - 1 - p)
  set P' := (Ico g A).filter fun p ↦ Filled Y L (t * L) ξ' p
  have hP : (Ico g A \ P).card ≤ M := by
    refine le_trans (card_le_card_of_injOn (fun p ↦ x - 1 - p) (fun p hp ↦ ?_)
      fun p hp p' hp' h ↦ ?_) h₁
    · obtain ⟨h₃, h₄⟩ := mem_sdiff.mp hp
      have := mem_Ico.mp h₃
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp only; omega),
        fun h ↦ h₄ (mem_filter.mpr ⟨h₃, h⟩)⟩
    · have h₃ := mem_Ico.mp (mem_sdiff.mp hp).1
      have h₄ := mem_Ico.mp (mem_sdiff.mp hp').1
      simp only at h
      omega
  have hP' : (Ico g A \ P').card ≤ M := by
    refine le_trans (card_le_card fun p hp ↦ ?_) h₂
    obtain ⟨h₃, h₄⟩ := mem_sdiff.mp hp
    have := mem_Ico.mp h₃
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), fun h ↦ h₄ (mem_filter.mpr ⟨h₃, h⟩)⟩
  have hsum := InterfaceSum.le_sum_filled (P := P) (P' := P') hg hgA (filter_subset _ _)
    (filter_subset _ _) hP hP'
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have hblk {n p q : ℕ} {u : Fin n} (hu : u ∈ blk n L 0 p) (hu' : u ∈ blk n L 0 q) : p = q :=
    (mem_blk.mp hu).symm.trans (mem_blk.mp hu')
  unfold leftPieces rightPieces
  rw [sum_biUnion fun p hp p' hp' hne ↦ disjoint_left.mpr fun u hu hu' ↦ hne (by
    have h₃ := hblk (mem_piece hu).1 (mem_piece hu').1
    have h₄ := mem_Ico.mp (mem_coe.mp hp)
    have h₅ := mem_Ico.mp (mem_coe.mp hp')
    omega)]
  rw [mul_sum]
  refine le_trans (sum_le_sum fun p hp ↦ ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun p _ _ ↦ sum_nonneg fun u _ ↦ sum_nonneg fun w _ ↦ NNReal.coe_nonneg _)
  obtain ⟨hpI, hpF⟩ := mem_filter.mp hp
  have hpI := mem_Ico.mp hpI
  have hrow (u) (hu : u ∈ piece X L (t * L) ξ (x - 1 - p)) :
      ∑ r ∈ P', b * t / L * term p r ≤
        ∑ w ∈ (Ico g A).biUnion fun p ↦ piece Y L (t * L) ξ' p, (K (X + w - u) : ℝ) := by
    rw [sum_biUnion fun p _ p' _ hne ↦ disjoint_left.mpr fun u hu hu' ↦
      hne (hblk (mem_piece hu).1 (mem_piece hu').1)]
    refine le_trans (sum_le_sum fun r hr ↦ ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun p _ _ ↦ sum_nonneg fun w _ ↦ NNReal.coe_nonneg _)
    obtain ⟨hrI, hrF⟩ := mem_filter.mp hr
    have hrI := mem_Ico.mp hrI
    have hterm (w) (hw : w ∈ piece Y L (t * L) ξ' r) : b / (L : ℝ) ^ 2 * term p r ≤
        K (X + w - u) := by
      have h₃ := mem_blk.mp (mem_piece hu).1
      have h₄ := mem_blk.mp (mem_piece hw).1
      rw [add_zero] at h₃ h₄
      have h₅ := Nat.div_mul_le_self (u : ℕ) L
      have h₆ := Nat.lt_div_mul_add (a := (w : ℕ)) hL
      have h₇ := Nat.lt_div_mul_add (a := (u : ℕ)) hL
      have h₈ := Nat.div_mul_le_self (w : ℕ) L
      rw [h₃] at h₅ h₇
      rw [h₄] at h₆ h₈
      have hx : x * L = (x - 1 - p) * L + p * L + L := by
        rw [← Nat.add_mul, ← Nat.succ_mul]
        congr 1
        omega
      have hrL : L ≤ r * L := Nat.le_mul_of_pos_left L (by omega)
      have hd : X + w - u ≤ (p + r + 2) * L := by
        rw [Nat.add_mul, Nat.add_mul]
        omega
      have hd' : L ≤ X + w - u := by omega
      have h₉ := hKb (X + w - u) (hR₀.trans hd')
      have hd₀ : (0 : ℝ) < ((X + w - u : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h₁₀ : ((X + w - u : ℕ) : ℝ) ≤ ((p + r + 2 : ℕ) : ℝ) * L := by exact_mod_cast hd
      calc b / (L : ℝ) ^ 2 * term p r = b / (((p + r + 2 : ℕ) : ℝ) * L) ^ 2 := by
            rw [term]
            field_simp
        _ ≤ b / ((X + w - u : ℕ) : ℝ) ^ 2 := by gcongr
        _ ≤ K (X + w - u) := by rwa [div_le_iff₀' (by positivity)]
    refine le_trans ?_ (card_nsmul_le_sum _ _ _ hterm)
    rw [nsmul_eq_mul]
    have h₃ := mul_le_mul_of_nonneg_right (le_card_piece hrF)
      (mul_nonneg (by positivity : 0 ≤ b / (L : ℝ) ^ 2) (InterfaceSum.term_nonneg p r))
    refine le_trans (le_of_eq ?_) h₃
    field_simp
  refine le_trans ?_ (card_nsmul_le_sum _ _ _ hrow)
  rw [nsmul_eq_mul, ← mul_sum]
  have h₃ := mul_le_mul_of_nonneg_right (le_card_piece hpF)
    (mul_nonneg (by positivity : 0 ≤ b * t / L)
      (sum_nonneg fun r (_ : r ∈ P') ↦ InterfaceSum.term_nonneg p r))
  refine le_trans (le_of_eq ?_) h₃
  field_simp

/-- The probability that both sides of the cut are filled in all but `M` blocks each and no open
pair joins the dense pieces near the cut. -/
theorem lineLaw_cut_le {L x y g A M R₀ : ℕ} {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hKb : ∀ d : ℕ, R₀ ≤ d → b ≤ (d : ℝ) ^ 2 * K d) (hL : 0 < L) (hR₀ : R₀ ≤ L) (hX : X = x * L)
    (hg : 1 ≤ g) (hgA : g ≤ A) (hAx : A ≤ x) (hAy : A ≤ y) :
    (lineLaw K).real {ω | (unfilled X L (t * L) x (see 0 X ω) ≤ M ∧
      unfilled Y L (t * L) y (see X Y ω) ≤ M) ∧
      ∀ u ∈ leftPieces X L x g A (t * L) (see 0 X ω),
        ∀ w ∈ rightPieces Y L g A (t * L) (see X Y ω), ω (cross X u w) = false} ≤
      Real.exp (-(b * t ^ 2 * (Real.log (A / (2 * (g + 1))) - 1 - 2 * M / g))) := by
  let R : (IntervalEdge X ⊕ IntervalEdge Y → Bool) → Finset (Pair 1) := fun ξ ↦
    (leftPieces X L x g A (t * L) (fun e ↦ ξ (.inl e)) ×ˢ
      rightPieces Y L g A (t * L) fun e ↦ ξ (.inr e)).image fun p ↦ cross X p.1 p.2
  refine le_trans (measureReal_mono fun ω hω ↦ ?_) (lineLaw_chosen_closed_le (K := K)
    (ι := Sum.elim (linePair 0 X) (linePair X Y)) (R := R)
    (G := fun ξ ↦ unfilled X L (t * L) x (fun e ↦ ξ (.inl e)) ≤ M ∧
      unfilled Y L (t * L) y (fun e ↦ ξ (.inr e)) ≤ M) (fun ξ e he a ↦ ?_) fun ξ hξ ↦ ?_)
  · refine ⟨hω.1, fun e he ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    exact hω.2 _ h₁ _ h₂
  · obtain ⟨p, -, rfl⟩ := mem_image.mp he
    rcases a with a | a
    · exact linePair_left_ne a _ _
    · exact linePair_right_ne a _ _
  · refine (le_rate_pieces hb ht hKb hL hR₀ hX hg hgA hAx hAy hξ.1 hξ.2).trans (le_of_eq ?_)
    rw [sum_image fun _ _ _ _ h ↦ cross_injective h, sum_product]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun w _ ↦ ?_
    rw [cross, pairRate_mk]
    congr 2
    have := u.2
    simp only [point]
    omega

end StatMech.Excess.Interface
