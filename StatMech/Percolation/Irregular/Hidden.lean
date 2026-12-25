module

public import StatMech.Percolation.Excess.Bits
public import StatMech.Percolation.Excess.Clusters

/-!
# Hidden bits

Independent bits, of which those of a set `T` are hidden. The set `T` may depend on the bits
outside it. The conditional mean of a function, given the bits that are not hidden, is the mean
over new bits on `T` (`hide`). A larger set hides more, so the means are nested.

A rate that is a sum of rates belongs to the union of independent bits (`bitMean_union`). If the
open edges outside `T` are contracted, then the clusters are those of a network with the edges of
`T` (`linked_join`).
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Hidden

variable {V E : Type*} [Fintype E]

/-! ### Probabilities -/

/-- The probability of an event of independent bits. -/
def prob (u : E → ℝ≥0) (P : (E → Bool) → Prop) : ℝ :=
  bitMean (fun e ↦ u e) fun ω ↦ if P ω then 1 else 0

variable {u : E → ℝ≥0} {P Q : (E → Bool) → Prop}

omit [Fintype E] in
theorem rates_nonneg (u : E → ℝ≥0) : (0 : E → ℝ) ≤ fun e ↦ (u e : ℝ) := fun e ↦ (u e).2

theorem bitMean_ite (u : E → ℝ≥0) (P : (E → Bool) → Prop) [DecidablePred P] :
    bitMean (fun e ↦ (u e : ℝ)) (fun ω ↦ if P ω then 1 else 0) = prob u P := by
  unfold prob
  congr!

theorem prob_nonneg (u : E → ℝ≥0) (P : (E → Bool) → Prop) : 0 ≤ prob u P :=
  bitMean_nonneg (rates_nonneg u) fun ω ↦ by split_ifs <;> norm_num

theorem prob_mono (h : ∀ ω, P ω → Q ω) : prob u P ≤ prob u Q :=
  bitMean_le (rates_nonneg u) fun ω ↦ by
    split_ifs with h₁ h₂
    exacts [le_rfl, absurd (h ω h₁) h₂, zero_le_one, le_rfl]

theorem prob_true (u : E → ℝ≥0) : prob u (fun _ ↦ True) = 1 := by
  simp only [prob, ite_true]
  exact bitMean_const _ 1

theorem prob_le_one (u : E → ℝ≥0) (P : (E → Bool) → Prop) : prob u P ≤ 1 :=
  (prob_mono fun _ _ ↦ trivial).trans_eq (prob_true u)

theorem prob_not (u : E → ℝ≥0) (P : (E → Bool) → Prop) : prob u (fun ω ↦ ¬P ω) = 1 - prob u P := by
  rw [prob, prob, one_sub_bitMean]
  congr 1
  funext ω
  by_cases h : P ω <;> simp [h]

theorem prob_or_le (u : E → ℝ≥0) (P Q : (E → Bool) → Prop) :
    prob u (fun ω ↦ P ω ∨ Q ω) ≤ prob u P + prob u Q := by
  rw [prob, prob, prob, ← bitMean_add]
  refine bitMean_le (rates_nonneg u) fun ω ↦ ?_
  by_cases h₁ : P ω <;> by_cases h₂ : Q ω <;> simp [h₁, h₂]

theorem prob_exists_le {ι : Type*} (s : Finset ι) (u : E → ℝ≥0) (P : ι → (E → Bool) → Prop) :
    prob u (fun ω ↦ ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, prob u (P i) := by
  simp only [prob]
  rw [← bitMean_sum]
  refine bitMean_le (rates_nonneg u) fun ω ↦ ?_
  have h₀ (i : ι) : (0 : ℝ) ≤ if P i ω then 1 else 0 := by split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨i, hi, hP⟩ := h
    refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ ↦ h₀ i) hi)
    rw [ite_eq_left hP]
  · exact sum_nonneg fun i _ ↦ h₀ i

/-- Markov's inequality. -/
theorem prob_le_div {f : (E → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {c : ℝ} (hc : 0 < c)
    (h : ∀ ω, P ω → c ≤ f ω) : prob u P ≤ bitMean (fun e ↦ u e) f / c := by
  rw [le_div_iff₀ hc, mul_comm, prob, ← bitMean_const_mul]
  refine bitMean_le (rates_nonneg u) fun ω ↦ ?_
  split_ifs with hP
  · rw [mul_one]
    exact h ω hP
  · rw [mul_zero]
    exact hf ω

/-- The probability that the edges of `S` are closed. -/
theorem prob_closed (u : E → ℝ≥0) (S : Finset E) :
    prob u (fun ω ↦ ∀ e ∈ S, ω e = false) = Real.exp (-∑ e ∈ S, (u e : ℝ)) := by
  have h' := (prod_univ_sum (fun _ : E ↦ (univ : Finset Bool)) fun e b ↦
    (if b then 1 - Real.exp (-u e) else Real.exp (-(u e : ℝ))) *
      if e ∈ S → b = false then (1 : ℝ) else 0).symm
  rw [Fintype.piFinset_univ] at h'
  refine (sum_congr rfl fun ω _ ↦ ?_).trans (h'.trans ?_)
  · rw [weight, prod_mul_distrib, prod_boole]
    congr 1
    by_cases hS : ∀ e ∈ S, ω e = false
    · exact (ite_eq_left hS).trans (ite_eq_left fun e _ ↦ hS e).symm
    · exact (ite_eq_right hS).trans
        (ite_eq_right fun h ↦ hS fun e he ↦ h e (mem_univ e) he).symm
  rw [← sum_neg_distrib, Real.exp_sum, ← prod_subset (subset_univ S)]
  · refine prod_congr rfl fun e he ↦ ?_
    simp [he]
  · intro e _ he
    simp [he]

/-! ### Conditional means -/

/-- The bits `ω'` on `T` and `ω` outside `T`. -/
def splice (T : Finset E) (ω' ω : E → Bool) : E → Bool := fun e ↦ if e ∈ T then ω' e else ω e

/-- The mean over new bits on `T`, for given bits outside `T`. -/
def hide (u : E → ℝ≥0) (T : Finset E) (f : (E → Bool) → ℝ) (ω : E → Bool) : ℝ :=
  bitMean (fun e ↦ u e) fun ω' ↦ f (splice T ω' ω)

omit [Fintype E] in
theorem splice_splice {T T' : Finset E} (h : T' ⊆ T) (a b ω : E → Bool) :
    splice T a (splice T' b ω) = splice T a ω := by
  funext e
  unfold splice
  by_cases he : e ∈ T
  · rw [ite_eq_left he, ite_eq_left he]
  · rw [ite_eq_right he, ite_eq_right he, ite_eq_right fun h' ↦ he (h h')]

/-- The conditional mean does not depend on the hidden bits, nor on fewer hidden bits. -/
theorem hide_splice {T T' : Finset E} (h : T' ⊆ T) (f : (E → Bool) → ℝ) (b ω : E → Bool) :
    hide u T f (splice T' b ω) = hide u T f ω := by
  simp only [hide, splice_splice h]

theorem hide_mono {T : Finset E} {f g : (E → Bool) → ℝ} {ω : E → Bool}
    (h : ∀ ω', f (splice T ω' ω) ≤ g (splice T ω' ω)) : hide u T f ω ≤ hide u T g ω :=
  bitMean_le (rates_nonneg u) h

theorem hide_nonneg {T : Finset E} {f : (E → Bool) → ℝ} (h : ∀ ω, 0 ≤ f ω) (ω : E → Bool) :
    0 ≤ hide u T f ω := bitMean_nonneg (rates_nonneg u) fun _ ↦ h _

/-- A factor that does not depend on the hidden bits can be taken out. -/
theorem hide_mul {T : Finset E} {f g : (E → Bool) → ℝ} {ω : E → Bool}
    (h : ∀ ω', g (splice T ω' ω) = g ω) :
    hide u T (fun ω ↦ g ω * f ω) ω = g ω * hide u T f ω := by
  simp only [hide, h, bitMean_const_mul]

theorem weight_splice (u : E → ℝ) (T : Finset E) (a b : E → Bool) :
    weight u (splice T b a) * weight u (splice T a b) = weight u a * weight u b := by
  unfold weight splice
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ T
  · simp only [he, ite_true]
    exact mul_comm _ _
  · simp only [he, ite_false]

/-- **The mean of the conditional mean.** The hidden set may depend on the bits outside it. -/
theorem mean_hide {T : (E → Bool) → Finset E}
    (hT : ∀ ω ω', T (splice (T ω) ω' ω) = T ω) (f : (E → Bool) → ℝ) :
    bitMean (fun e ↦ u e) (fun ω ↦ hide u (T ω) f ω) = bitMean (fun e ↦ u e) f := by
  let σ (c : (E → Bool) × (E → Bool)) : (E → Bool) × (E → Bool) :=
    (splice (T c.1) c.2 c.1, splice (T c.1) c.1 c.2)
  have hσ : Function.Involutive σ := fun c ↦ by
    have h₁ : T (splice (T c.1) c.2 c.1) = T c.1 := hT _ _
    refine Prod.ext ?_ ?_
    · change splice (T (splice (T c.1) c.2 c.1)) (splice (T c.1) c.1 c.2)
        (splice (T c.1) c.2 c.1) = c.1
      rw [h₁]
      funext e
      by_cases he : e ∈ T c.1 <;> simp [splice, he]
    · change splice (T (splice (T c.1) c.2 c.1)) (splice (T c.1) c.2 c.1)
        (splice (T c.1) c.1 c.2) = c.2
      rw [h₁]
      funext e
      by_cases he : e ∈ T c.1 <;> simp [splice, he]
  let W (c : (E → Bool) × (E → Bool)) : ℝ :=
    weight (fun e ↦ (u e : ℝ)) c.1 * weight (fun e ↦ (u e : ℝ)) c.2
  have hW (c : (E → Bool) × (E → Bool)) : W (σ c) = W c := weight_splice _ (T c.1) c.1 c.2
  have h₁ : bitMean (fun e ↦ (u e : ℝ)) (fun ω ↦ hide u (T ω) f ω) = ∑ c, W c * f (σ c).1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ ↦ ?_
    change weight _ ω * bitMean _ _ = _
    rw [bitMean, mul_sum]
    exact sum_congr rfl fun ω' _ ↦ (mul_assoc _ _ _).symm
  have h₂ : ∑ c, W c * f (σ c).1 = ∑ c, W c * f c.1 :=
    Fintype.sum_equiv hσ.toPerm _ _ fun c ↦ by
      change _ = W (σ c) * f (σ c).1
      rw [hW]
  rw [h₁, h₂, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ ↦ ?_
  simp only [W]
  rw [← sum_mul, ← mul_sum, sum_weight, mul_one]

/-! ### Unions of independent bits -/

/-- The union of independent bits with the rates `v (i, e)` has the rates `∑ i, v (i, e)`. -/
theorem bitMean_union {ι : Type*} [Fintype ι] (v : ι × E → ℝ) (F : (E → Bool) → ℝ) :
    bitMean v (fun ω ↦ F fun e ↦ decide (∃ i, ω (i, e) = true)) =
      bitMean (fun e ↦ ∑ i, v (i, e)) F := by
  let c (ω : ι × E → Bool) : E → Bool := fun e ↦ decide (∃ i, ω (i, e) = true)
  let b (i : ι) (e : E) (x : Bool) : ℝ :=
    if x then 1 - Real.exp (-v (i, e)) else Real.exp (-v (i, e))
  have key (η : E → Bool) : ∑ ω : ι × E → Bool, (if c ω = η then weight v ω else 0) =
      weight (fun e ↦ ∑ i, v (i, e)) η := by
    let φ : (ι × E → Bool) ≃ (E → ι → Bool) :=
      { toFun := fun ω e i ↦ ω (i, e)
        invFun := fun s p ↦ s p.2 p.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have h₁ (ω : ι × E → Bool) : (if c ω = η then weight v ω else 0) =
        ∏ e, if decide (∃ i, φ ω e i = true) = η e then ∏ i, b i e (φ ω e i) else 0 := by
      have hw : weight v ω = ∏ e, ∏ i, b i e (φ ω e i) := by
        rw [weight, Fintype.prod_prod_type_right]
        rfl
      split_ifs with h
      · rw [hw]
        refine prod_congr rfl fun e _ ↦ ?_
        exact (ite_eq_left (congrFun h e)).symm
      · obtain ⟨e, he⟩ := Function.ne_iff.mp h
        exact (prod_eq_zero (mem_univ e) (ite_eq_right he)).symm
    rw [sum_congr rfl fun ω _ ↦ h₁ ω, φ.sum_comp fun s : E → ι → Bool ↦
      ∏ e, if decide (∃ i, s e i = true) = η e then ∏ i, b i e (s e i) else 0]
    have h₂ := (prod_univ_sum (fun _ : E ↦ (univ : Finset (ι → Bool))) fun e s ↦
      if decide (∃ i, s i = true) = η e then ∏ i, b i e (s i) else 0).symm
    rw [Fintype.piFinset_univ] at h₂
    refine h₂.trans (prod_congr rfl fun e _ ↦ ?_)
    have h₃ : ∑ s : ι → Bool, ∏ i, b i e (s i) = 1 := sum_weight fun i ↦ v (i, e)
    have h₄ : ∑ s : ι → Bool, (if decide (∃ i, s i = true) = false then ∏ i, b i e (s i) else 0) =
        Real.exp (-∑ i, v (i, e)) := by
      rw [sum_eq_single (fun _ ↦ false)]
      · simp [b, ← sum_neg_distrib, Real.exp_sum]
      · intro s _ hs
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
        have hi' : s i = true := by simpa using hi
        exact ite_eq_right (by simpa using ⟨i, hi'⟩)
      · exact fun h ↦ absurd (mem_univ _) h
    cases η e with
    | false => simpa using h₄
    | true =>
      simp only [ite_true]
      rw [← h₄, ← h₃, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ ↦ ?_
      by_cases h : ∃ i, s i = true <;> simp [h]
  calc bitMean v (fun ω ↦ F (c ω)) = ∑ ω, ∑ η, if c ω = η then weight v ω * F η else 0 :=
        sum_congr (by ext; simp) fun ω _ ↦ by rw [sum_ite_eq, ite_eq_left (mem_univ _)]
    _ = _ := by
        rw [sum_comm, bitMean]
        refine sum_congr rfl fun η _ ↦ ?_
        rw [← key η, sum_mul]
        exact sum_congr rfl fun ω _ ↦ by split_ifs <;> simp

/-! ### Contraction -/

/-- The bits `ξ` on `T` and `ω` outside `T`. -/
def join (T : Finset E) (ξ : T → Bool) (ω : E → Bool) : E → Bool :=
  fun e ↦ if h : e ∈ T then ξ ⟨e, h⟩ else ω e

theorem hide_eq (T : Finset E) (f : (E → Bool) → ℝ) (ω : E → Bool) :
    hide u T f ω = bitMean (fun e : T ↦ (u e : ℝ)) fun ξ ↦ f (join T ξ ω) :=
  bitMean_comp (ι := fun e : T ↦ (e : E)) Subtype.val_injective u fun ξ ↦ f (join T ξ ω)

/-- The open edges outside `T`. -/
def visible (T : Finset E) (ω : E → Bool) : Finset E := (openBonds ω).filter (· ∉ T)

variable (G : Network V E)

/-- The vertices are the clusters of the edges outside `T`, and the edges are those of `T`. -/
def pieces (T : Finset E) (ω : E → Bool) : Network (G.Cluster (visible T ω)) T where
  src e := G.block (visible T ω) (G.src e)
  dst e := G.block (visible T ω) (G.dst e)

/-- The piece of a vertex. -/
def piece (T : Finset E) (ω : E → Bool) (x : V) : G.Cluster (visible T ω) :=
  G.block (visible T ω) x

omit [Fintype E] in
theorem mem_openBonds [Fintype E] {b : E → Bool} {e : E} : e ∈ openBonds b ↔ b e = true := by
  simp [openBonds]

/-- The clusters of the network arise from the pieces if they are joined by the hidden edges. -/
theorem linked_join (T : Finset E) (ξ : T → Bool) (ω : E → Bool) (x y : V) :
    G.Linked (openBonds (join T ξ ω)) x y ↔
      (pieces G T ω).Linked (openBonds ξ) (piece G T ω x) (piece G T ω y) := by
  constructor
  · intro h
    refine G.eq_of_compatible _
      (σ := fun x ↦ (pieces G T ω).block (openBonds ξ) (piece G T ω x)) (fun e he ↦ ?_) h
    have he' := mem_openBonds.mp he
    by_cases hT : e ∈ T
    · have : ξ ⟨e, hT⟩ = true := by rwa [join, dite_eq_left hT] at he'
      exact (pieces G T ω).edge_linked _ (mem_openBonds.mpr this)
    · rw [join, dite_eq_right hT] at he'
      have hl : G.Linked (visible T ω) (G.src e) (G.dst e) :=
        G.edge_linked _ (mem_filter.mpr ⟨mem_openBonds.mpr he', hT⟩)
      exact congrArg _ hl
  · intro h
    have hsub : visible T ω ⊆ openBonds (join T ξ ω) := fun e he ↦ by
      obtain ⟨he, hT⟩ := mem_filter.mp he
      refine mem_openBonds.mpr ?_
      rw [join, dite_eq_right hT]
      exact mem_openBonds.mp he
    let σ : G.Cluster (visible T ω) → G.Cluster (openBonds (join T ξ ω)) :=
      Quotient.lift (G.block (openBonds (join T ξ ω)))
        fun _ _ hxy ↦ G.linked_mono _ hsub (Quotient.sound hxy)
    refine (pieces G T ω).eq_of_compatible _ (σ := σ) (fun e he ↦ ?_) h
    refine G.edge_linked (openBonds (join T ξ ω)) (e := e) (mem_openBonds.mpr ?_)
    rw [join, dite_eq_left e.2]
    exact mem_openBonds.mp he

end Hidden
end StatMech.Excess
