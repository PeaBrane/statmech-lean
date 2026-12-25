module

public import StatMech.Percolation.Irregular.Layers

/-!
# The points outside the largest cluster

For a set `F` of points and a block, `loss` is the proportion of the points of the block that lie in
`F` but not in the cluster with the most points of `F` in the block. If the largest clusters of the
two halves agree, then the loss of the block is at most the mean of the losses of its halves. If
not, it grows by at most half the smaller of the two proportions (`loss_le`).

Two different clusters with a positive proportion of the block are unlikely if `β` is large, given
the edges that are not in the layer of the block (`given_two_le`).
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Chain
open Hidden (prob mem_openBonds join pieces piece visible linked_join)
open Joining (between half mem_between)

variable {N : ℕ}

/-! ### The loss of a block -/

section Loss
variable {E : Type*} (G : Network (Fin N) E) (A : Finset E) (F : Finset (Fin N))

/-- The number of points of `F` in the block that lie in the cluster of `x`. -/
def held (x : Fin N) (o n : ℕ) : ℝ :=
  cnt (F ∩ ({y | G.Linked A x y} : Finset (Fin N))) o n

/-- The proportion of the points of `F` outside the largest cluster. -/
def loss (o n : ℕ) : ℝ := (cnt F o n - ⨆ x, held G A F x o n) / n

variable {G A F}

theorem held_nonneg (x : Fin N) (o n : ℕ) : 0 ≤ held G A F x o n := cnt_nonneg _ _ _

theorem held_le (x : Fin N) (o n : ℕ) : held G A F x o n ≤ cnt F o n :=
  cnt_mono inter_subset_left _ _

theorem held_le_iSup (x : Fin N) (o n : ℕ) : held G A F x o n ≤ ⨆ x, held G A F x o n :=
  le_ciSup (Set.finite_range fun x ↦ held G A F x o n).bddAbove x

theorem iSup_held_le (o n : ℕ) : ⨆ x, held G A F x o n ≤ cnt F o n :=
  Real.iSup_le (fun x ↦ held_le x o n) (cnt_nonneg _ _ _)

theorem loss_nonneg (o n : ℕ) : 0 ≤ loss G A F o n :=
  div_nonneg (sub_nonneg.mpr (iSup_held_le o n)) (Nat.cast_nonneg _)

theorem loss_le_one (o n : ℕ) : loss G A F o n ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have h₁ : 0 ≤ ⨆ x, held G A F x o n := Real.iSup_nonneg fun x ↦ held_nonneg x o n
  linarith [cnt_le F o n]

theorem held_congr {x y : Fin N} (h : G.Linked A x y) (o n : ℕ) :
    held G A F x o n = held G A F y o n := by
  unfold held
  congr 2
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hz ↦ h.symm.trans hz, fun hz ↦ h.trans hz⟩

/-- Different clusters have different points. -/
theorem held_add_le {x y : Fin N} (h : ¬G.Linked A x y) (o n : ℕ) :
    held G A F x o n + held G A F y o n ≤ cnt F o n := by
  rw [held, held, cnt, cnt, cnt, ← Nat.cast_add, ← card_union_of_disjoint]
  · exact Nat.cast_le.mpr (card_le_card (union_subset (inter_subset_inter_right inter_subset_left)
      (inter_subset_inter_right inter_subset_left)))
  · refine disjoint_left.mpr fun z hz hz' ↦ h ?_
    have h₁ : G.Linked A x z := (mem_filter.mp (mem_inter.mp (mem_inter.mp hz).1).2).2
    have h₂ : G.Linked A y z := (mem_filter.mp (mem_inter.mp (mem_inter.mp hz').1).2).2
    exact h₁.trans h₂.symm

/-- Some cluster has more than half of `F` in both halves of the block. -/
def Joint (G : Network (Fin N) E) (A : Finset E) (F : Finset (Fin N)) (o h : ℕ) : Prop :=
  ∃ x, cnt F o h / 2 < held G A F x o h ∧ cnt F (o + h) h / 2 < held G A F x (o + h) h

/-- Two different clusters have at least the proportion `μ` of the block. -/
def Twofold (G : Network (Fin N) E) (A : Finset E) (F : Finset (Fin N)) (μ : ℝ) (o n : ℕ) : Prop :=
  ∃ x y, ¬G.Linked A x y ∧ μ * n ≤ held G A F x o n ∧ μ * n ≤ held G A F y o n

/-- **The loss of a block and of its halves.** -/
theorem loss_le {o h : ℕ} (hh : 0 < h) {μ : ℝ} (hμ : 0 ≤ μ) :
    loss G A F o (h + h) ≤ (loss G A F o h + loss G A F (o + h) h) / 2 +
      if Joint G A F o h then 0 else μ + if Twofold G A F μ o (h + h) then 1 else 0 := by
  have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hR : 0 ≤ if Joint G A F o h then 0 else
      μ + if Twofold G A F μ o (h + h) then (1 : ℝ) else 0 := by
    split_ifs <;> linarith
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · have h₀ : loss G A F o (h + h) = 0 := by
      simp [loss, cnt, Finset.eq_empty_of_isEmpty]
    rw [h₀]
    have h₁ := loss_nonneg (G := G) (A := A) (F := F) o h
    have h₂ := loss_nonneg (G := G) (A := A) (F := F) (o + h) h
    linarith
  obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x ↦ held G A F x o h)
  obtain ⟨y, hy⟩ := exists_eq_ciSup_of_finite (f := fun x ↦ held G A F x (o + h) h)
  have hadd (z : Fin N) : held G A F z o (h + h) = held G A F z o h + held G A F z (o + h) h :=
    cnt_add _ _ _ _
  have hF := cnt_add F o h h
  have hs (z : Fin N) := held_le_iSup (G := G) (A := A) (F := F) z o (h + h)
  have hloss : loss G A F o (h + h) * (2 * h) = cnt F o h + cnt F (o + h) h -
      ⨆ z, held G A F z o (h + h) := by
    rw [loss, hF]
    push_cast
    field_simp
    ring
  have hloss₁ : loss G A F o h * h = cnt F o h - held G A F x o h := by
    rw [loss, ← hx, div_mul_cancel₀ _ hh'.ne']
  have hloss₂ : loss G A F (o + h) h * h = cnt F (o + h) h - held G A F y (o + h) h := by
    rw [loss, ← hy, div_mul_cancel₀ _ hh'.ne']
  have hmul {r : ℝ} (hr : loss G A F o (h + h) * (2 * h) ≤
      loss G A F o h * h + loss G A F (o + h) h * h + r * (2 * h)) :
      loss G A F o (h + h) ≤ (loss G A F o h + loss G A F (o + h) h) / 2 + r := by
    refine le_of_mul_le_mul_right (hr.trans_eq ?_) (by positivity : (0 : ℝ) < 2 * h)
    ring
  refine hmul ?_
  rw [hloss, hloss₁, hloss₂]
  by_cases hl : G.Linked A x y
  · have h₁ := hs x
    rw [hadd, held_congr hl (o + h) h] at h₁
    have := mul_nonneg hR (by positivity : (0 : ℝ) ≤ 2 * h)
    linarith
  have hJ : ¬Joint G A F o h := by
    rintro ⟨z, h₁, h₂⟩
    have hxz : G.Linked A x z := by
      by_contra hn
      have := held_add_le (F := F) hn o h
      have := held_le_iSup (G := G) (A := A) (F := F) z o h
      linarith
    have hyz : G.Linked A y z := by
      by_contra hn
      have := held_add_le (F := F) hn (o + h) h
      have := held_le_iSup (G := G) (A := A) (F := F) z (o + h) h
      linarith
    exact hl (hxz.trans hyz.symm)
  rw [ite_eq_right hJ]
  have h₁ := hs x
  have h₂ := hs y
  have c₁ := held_nonneg (G := G) (A := A) (F := F) x (o + h) h
  have c₂ := held_nonneg (G := G) (A := A) (F := F) y o h
  rw [hadd] at h₁ h₂
  by_cases hT : Twofold G A F μ o (h + h)
  · rw [ite_eq_left hT]
    have h₃ := (held_le (G := G) (A := A) (F := F) y (o + h) h).trans (cnt_le F (o + h) h)
    nlinarith
  · rw [ite_eq_right hT, add_zero]
    simp only [Twofold, not_exists, not_and, not_le] at hT
    have h₃ := hT x y hl
    rw [hadd, hadd] at h₃
    push_cast at h₃
    by_cases h₄ : μ * (h + h) ≤ held G A F x o h + held G A F x (o + h) h
    · have := h₃ h₄
      linarith
    · push Not at h₄
      linarith

/-- The bound for the loss, on the events `R` and `V`. -/
theorem loss_le_cases {o h : ℕ} (hh : 0 < h) {μ : ℝ} (hμ : 0 ≤ μ) (R V : Prop) :
    loss G A F o (h + h) ≤ 1 / 2 * (loss G A F o h + loss G A F (o + h) h) +
      ((if ¬R then 1 else 0) + (μ * (if R ∧ V then 1 else 0) +
        ((if (R ∧ V) ∧ Twofold G A F μ o (h + h) then 1 else 0) +
          if R ∧ ¬V ∧ ¬Joint G A F o h then 1 else 0))) := by
  have h₁ := loss_le (G := G) (A := A) (F := F) (o := o) hh hμ
  have h₂ := loss_le_one (G := G) (A := A) (F := F) o (h + h)
  have h₃ := loss_nonneg (G := G) (A := A) (F := F) o h
  have h₄ := loss_nonneg (G := G) (A := A) (F := F) (o + h) h
  by_cases hR : R <;> by_cases hV : V <;> by_cases hJ : Joint G A F o h <;>
    by_cases hT : Twofold G A F μ o (h + h) <;> simp [hR, hV, hJ, hT] at h₁ ⊢ <;> linarith

end Loss
/-! ### Two clusters in one block -/

theorem openProb_le (r : ℝ≥0) : (openProb r : ℝ) ≤ r := by
  change 1 - Real.exp (-r) ≤ r
  linarith [Real.add_one_le_exp (-(r : ℝ))]

theorem half_le_openProb {r : ℝ≥0} (h : (r : ℝ) ≤ 1) : (r : ℝ) / 2 ≤ openProb r := by
  have h₁ : (r : ℝ) / (1 + r) ≤ openProb r := by
    have h₂ := Real.add_one_le_exp (r : ℝ)
    have h₃ : Real.exp (-r) ≤ 1 / (1 + r) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h₄ : (r : ℝ) / (1 + r) = 1 - 1 / (1 + r) := by
      field_simp
      ring
    change _ ≤ 1 - Real.exp (-r)
    linarith
  exact (div_le_div_of_nonneg_left r.2 (by positivity) (by linarith)).trans h₁

variable {Γ : ℕ} {K : ℕ → ℝ≥0} {β : ℝ≥0} {L : ℕ} {h o : Fin Γ → ℕ} {F : Finset (Fin N)}

theorem mass_piece (T : Finset (Option (Fin Γ) × IntervalEdge N))
    (ω : Option (Fin Γ) × IntervalEdge N → Bool) (ξ : T → Bool) (x : Fin N) (o n : ℕ) :
    Weighted.mass (pieces (layered N Γ) T ω)
      (weightIn (piece (layered N Γ) T ω) F o n)
      (openBonds ξ) (piece (layered N Γ) T ω x) =
      held (layered N Γ) (openBonds (join T ξ ω)) F x o n := by
  rw [Weighted.mass, sum_cnt, held, cnt, inside]
  congr 3
  ext y
  simp only [mem_inter, mem_filter, mem_univ, true_and]
  rw [linked_join]

/-- **Two clusters in one block.** Given the edges that are not in the layer of the block, two
different clusters with proportion `μ` have a probability of order `β ^ (-1 / 2)`. -/
theorem given_two_le (ω : Option (Fin Γ) × IntervalEdge N → Bool) {b : Fin Γ} (hh : ∀ b, 0 < h b)
    {μ : ℝ} (hμ : 0 < μ) (hL : 2 * L ≤ μ ^ 2 / 2 * (h b + h b : ℕ)) (hβμ : 1 ≤ β * μ)
    (hβ : (β : ℝ) ≤ (h b + h b : ℕ) ^ 2) :
    given (layerRate K β L fun b ↦ h b + h b) (hidden F L o (fun b ↦ h b + h b) {b})
      (fun ω ↦ Twofold (layered N Γ) (openBonds ω) F μ (o b) (h b + h b)) ω ≤
      36 / (√(β * μ) * μ ^ 2) := by
  obtain ⟨T, hT⟩ : ∃ T, T = hidden F L o (fun b ↦ h b + h b) {b} := ⟨_, rfl⟩
  rw [← hT]
  set φ := piece (layered N Γ) T ω with hφ
  set H := pieces (layered N Γ) T ω with hH
  set n := h b + h b with hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.add_pos_left (hh b) _)
  have hβ₀ : (0 : ℝ) < β := by
    by_contra! hle
    nlinarith
  let ν (π : (layered N Γ).Cluster (visible T ω)) : ℝ :=
    weightIn φ F (o b) n π
  have hν (π) : 0 ≤ ν π := cnt_nonneg _ _ _
  have hhalf (π) : half (share φ F o h) b π = ν π / n := half_share φ b π
  have hsum (S : Finset ((layered N Γ).Cluster (visible T ω))) :
      ∑ π ∈ S, half (share φ F o h) b π = (∑ π ∈ S, ν π) / n := by
    rw [sum_div]
    exact sum_congr rfl fun π _ ↦ hhalf π
  have htot (S : Finset ((layered N Γ).Cluster (visible T ω))) : ∑ π ∈ S, ν π ≤ n := by
    rw [sum_cnt]
    exact Nat.cast_le.mpr (card_inside_le _ _ _ _)
  let u (e : T) : ℝ≥0 := layerRate K β L (fun b ↦ h b + h b) (e : Option (Fin Γ) × IntervalEdge N)
  have hu (e : T) : (u e : ℝ) ≤ 1 := by
    obtain ⟨⟨i, e⟩, he⟩ := e
    have he' := he
    rw [hT] at he'
    obtain ⟨b', hb', hi, -⟩ := (mem_filter.mp he').2
    obtain rfl := mem_singleton.mp hb'
    dsimp only at hi
    subst hi
    change ((part β L (fun b ↦ h b + h b) b' (separation e) : ℝ≥0) : ℝ) ≤ 1
    rw [part]
    split_ifs
    · push_cast
      refine div_le_one_of_le₀ ?_ (sq_nonneg _)
      exact_mod_cast hβ
    · simp
  have hq : 0 < √(β * μ) := Real.sqrt_pos.mpr (mul_pos hβ₀ hμ)
  have hq₂ : √(β * μ) ^ 2 = β * μ := Real.sq_sqrt (mul_pos hβ₀ hμ).le
  have key := Joining.prob_two_le H (u := u) (ν := ν) (κ := β / n) (t := μ * n)
    (r := β * μ ^ 2 / 4) hν (by positivity) (hβμ.trans_eq (by field_simp)) (fun π ↦ ?_)
    (by positivity) fun S S' hd hS hS' ↦ ?_
  · rw [given_eq]
    refine (Hidden.prob_mono fun ξ ⟨x, y, hxy, hx, hy⟩ ↦ ⟨φ x, φ y, ?_, ?_, ?_⟩).trans
      (key.trans ?_)
    · have hs : √(β / n / (μ * n)) = √(β * μ) / (μ * n) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ √(β * μ) / (μ * n)), div_pow, hq₂]
        congr 1
        field_simp
      rw [hs]
      obtain ⟨q, hqe⟩ : ∃ q, q = √(β * μ) := ⟨_, rfl⟩
      rw [← hqe] at hq hq₂ ⊢
      calc _ ≤ n * (9 * (q / (μ * n))) / (β * μ ^ 2 / 4) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (htot univ) ?_) ?_ <;>
              positivity
        _ = 36 * q / (β * μ * μ ^ 2) := by
            field_simp
            ring
        _ = _ := by
            rw [← hq₂]
            field_simp
    · exact fun hl ↦ hxy ((linked_join _ T ξ ω x y).mpr hl)
    · exact hx.trans_eq (mass_piece T ω ξ x _ _).symm
    · exact hy.trans_eq (mass_piece T ω ξ y _ _).symm
  · refine (sum_le_sum_of_subset_of_nonneg (Joining.touch_subset H π)
      fun e _ _ ↦ (openProb (u e)).2.1).trans ?_
    calc _ ≤ ∑ e ∈ between H {π} univ, (u e : ℝ) := sum_le_sum fun e _ ↦ openProb_le _
      _ ≤ _ := sum_between_le ω hT hh _ _
      _ ≤ _ := by
          rw [sum_singleton, sum_singleton, hsum, hhalf,
            show (β : ℝ) / n * ν π = β * (ν π / n) by ring]
          refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ?_ ?_) hβ₀.le
          · exact div_nonneg (hν π) hn₀.le
          · exact div_le_one_of_le₀ (htot univ) hn₀.le
  · have h₁ := le_sum_between (K := K) (β := β) ω hT hh (ε := μ ^ 2 / 2)
      (fun b' hb' ↦ by rw [mem_singleton.mp hb']; exact hL) S S' hd
    rw [sum_singleton, hsum, hsum] at h₁
    have h₂ : μ * μ ≤ (∑ π ∈ S, ν π) / n * ((∑ π ∈ S', ν π) / n) :=
      mul_le_mul ((le_div_iff₀ hn₀).mpr hS) ((le_div_iff₀ hn₀).mpr hS') hμ.le
        (div_nonneg (sum_nonneg fun π _ ↦ hν π) hn₀.le)
    calc β * μ ^ 2 / 4 = β * (μ * μ - μ ^ 2 / 2) / 2 := by ring
      _ ≤ (∑ e ∈ between H S S', (u e : ℝ)) / 2 := by
          refine div_le_div_of_nonneg_right (le_trans ?_ h₁) two_pos.le
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right h₂ _) hβ₀.le
      _ ≤ _ := by
          rw [sum_div]
          exact sum_le_sum fun e _ ↦ half_le_openProb (hu e)

end Chain
end StatMech.Excess
