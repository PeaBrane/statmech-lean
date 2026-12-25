module

public import StatMech.Percolation.Irregular.Joining

/-!
# A set that divides all blocks of a chain

The vertices of a finite network are pieces of clusters, and its edges are the edges that are not
revealed yet. For each index `b` in `s` the pieces have weights in the two halves of a block. The
weight of a piece in the block is the mean of the two. The edges between two sets of pieces have at
least `β` times the product of the weights, summed over `b`, up to a small error.

If in each half some cluster is likely to have almost all the weight, then the light pieces are
negligible, and there are at most `β |s| / κ` heavy ones. So it is unlikely that a union of clusters
divides all the blocks: the probability is at most `exp (-c β |s|)` (`prob_divide_le`).
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Joining
open Hidden (prob mem_openBonds prob_mono)
open Weighted (mass)

/-- A piece `π` with `β m(π) ≤ cutoff τ` is light. -/
def cutoff (τ : ℝ) : ℝ := 16 / τ ^ 2

/-- A block is good if some cluster has at least the proportion `1 - defect τ`. -/
def defect (τ : ℝ) : ℝ := Real.exp (-cutoff τ) / 200

theorem cutoff_pos {τ : ℝ} (hτ : 0 < τ) : 0 < cutoff τ := div_pos (by norm_num) (sq_pos_of_pos hτ)

theorem defect_pos (τ : ℝ) : 0 < defect τ := div_pos (Real.exp_pos _) (by norm_num)

theorem defect_le {τ : ℝ} (hτ : 0 < τ) : defect τ ≤ 1 / 200 :=
  div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cutoff_pos hτ).le))
    (by norm_num)

variable {W T ι : Type*} [Fintype W] [Fintype T] (H : Network W T) {u : T → ℝ≥0}

/-- The weight in the block. -/
def half (g : ι → Bool → W → ℝ) (b : ι) (π : W) : ℝ := (g b false π + g b true π) / 2

/-- The total weight of a piece. -/
def load (s : Finset ι) (g : ι → Bool → W → ℝ) (π : W) : ℝ := ∑ b ∈ s, half g b π

variable {s : Finset ι} {g : ι → Bool → W → ℝ} {β ϑ t τ : ℝ}

omit [Fintype W] in
theorem half_nonneg (hg : ∀ b c π, 0 ≤ g b c π) (b : ι) (π : W) : 0 ≤ half g b π :=
  div_nonneg (add_nonneg (hg _ _ _) (hg _ _ _)) two_pos.le

omit [Fintype W] in
theorem load_nonneg (hg : ∀ b c π, 0 ≤ g b c π) (π : W) : 0 ≤ load s g π :=
  sum_nonneg fun b _ ↦ half_nonneg hg b π

omit [Fintype W] in
theorem le_load (hg : ∀ b c π, 0 ≤ g b c π) {b : ι} (hb : b ∈ s) (c : Bool) (π : W) :
    g b c π ≤ 2 * load s g π := by
  have h₁ : half g b π ≤ load s g π := single_le_sum (fun b _ ↦ half_nonneg hg b π) hb
  have h₂ : g b c π ≤ 2 * half g b π := by
    have h₀ := hg b false π
    have h₁ := hg b true π
    unfold half
    cases c <;> linarith
  linarith

/-- The light pieces have a small part of each half. -/
theorem sum_light_le (hg : ∀ b c π, 0 ≤ g b c π) (hτ : 0 < τ) (ht : 25 * τ = t) (htϑ : t ≤ ϑ)
    (htot : ∀ b ∈ s, ∀ c, 99 / 100 * ϑ ≤ ∑ π, g b c π ∧ ∑ π, g b c π ≤ 101 / 100 * ϑ)
    (hstar : ∀ π, ∑ e ∈ star H π, (u e : ℝ) ≤ β * load s g π)
    (hpair : ∀ π π', π ≠ π' →
      ∑ e ∈ star H π ∩ star H π', (u e : ℝ) ≤ β * (load s g π * load s g π'))
    (hβ : 64 * cutoff τ ^ 2 ≤ β) (hβ' : 128 * cutoff τ * Real.exp (cutoff τ) ≤ β * τ)
    {b : ι} (hb : b ∈ s) {c : Bool}
    (hgood : 1 / 2 < prob u fun ω ↦ ∃ x, (1 - defect τ) * ∑ π, g b c π ≤
      mass H (g b c) (openBonds ω) x) :
    ∑ π with β * load s g π ≤ cutoff τ, g b c π ≤ ϑ / 50 := by
  by_contra! hξ
  set κ := cutoff τ with hκ
  have hκ₀ : 0 < κ := cutoff_pos hτ
  have hβ₀ : 0 < β := (by positivity : 0 < 64 * κ ^ 2).trans_le hβ
  set D : Finset W := {π | β * load s g π ≤ κ} with hD
  set ξ := ∑ π ∈ D, g b c π
  set tot := ∑ π, g b c π
  have hD' {π : W} (hπ : π ∈ D) : β * load s g π ≤ κ := (mem_filter.mp hπ).2
  have hξ₀ : τ / 2 ≤ ξ := by linarith
  have hmax (π : W) (hπ : π ∈ D) : g b c π ≤ 2 * κ / β := by
    rw [le_div_iff₀ hβ₀]
    nlinarith [le_load hg hb c π, hD' hπ]
  have key := prob_dust_le H (u := u) (D := D) (x := g b c) (a := 2 * κ / β) (κ₀ := κ)
    (κ₁ := κ ^ 2 / β) (fun π _ ↦ hg b c π) hmax (fun π hπ ↦ (hstar π).trans (hD' hπ))
    (fun π hπ π' hπ' hne ↦ (hpair π π' hne).trans (by
      rw [le_div_iff₀ hβ₀]
      have h := mul_le_mul (hD' hπ) (hD' hπ') (mul_nonneg hβ₀.le (load_nonneg hg π')) hκ₀.le
      calc _ = β * load s g π * (β * load s g π') := by ring
        _ ≤ κ * κ := h
        _ = κ ^ 2 := (sq κ).symm)) (by linarith)
  have hsmall : 2 * κ / β * Real.exp κ ≤ τ / 64 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ₀]
    linarith
  have h₁ : 2 * κ / β * Real.exp κ / ξ ≤ 1 / 32 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h₂ : Real.exp (κ ^ 2 / β) - 1 ≤ 1 / 32 := by
    have hx : κ ^ 2 / β ≤ 1 / 64 := by
      rw [div_le_iff₀ hβ₀]
      linarith
    have := Real.abs_exp_sub_one_le (x := κ ^ 2 / β) (by
      rw [abs_of_nonneg (by positivity)]
      linarith)
    rw [abs_of_nonneg (by positivity : 0 ≤ κ ^ 2 / β)] at this
    linarith [le_abs_self (Real.exp (κ ^ 2 / β) - 1)]
  have h₃ : 2 * κ / β ≤ τ / 64 := by
    refine le_trans (le_mul_of_one_le_right (by positivity) ?_) hsmall
    exact Real.one_le_exp hκ₀.le
  obtain ⟨htot₁, htot₂⟩ := htot b hb c
  change 99 / 100 * ϑ ≤ tot at htot₁
  change tot ≤ 101 / 100 * ϑ at htot₂
  have hη : defect τ ≤ 1 / 200 := defect_le hτ
  refine absurd hgood (not_lt.mpr ((prob_mono fun ω ⟨x, hx⟩ ↦ ?_).trans (key.trans (by linarith))))
  -- An isolated light piece is not in the large cluster.
  have hout : dust H D (g b c) ω + mass H (g b c) (openBonds ω) x ≤ tot := by
    rw [dust, ← sum_filter, mass, ← sum_union]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun π _ _ ↦ hg b c π
    · refine disjoint_left.mpr fun π hπ hπ' ↦ ?_
      obtain ⟨hπ, ha⟩ := mem_filter.mp hπ
      have hl : H.Linked (openBonds ω) x π := (mem_filter.mp hπ').2
      have hx' : x = π := ha.eq hl.symm
      have hm : mass H (g b c) (openBonds ω) x = g b c π := by
        rw [mass, sum_eq_single π]
        · exact fun y hy hne ↦ absurd (ha.eq (hx' ▸ (mem_filter.mp hy).2)) hne
        · exact fun h ↦ absurd (mem_filter.mpr ⟨mem_univ _, hl⟩) h
      have h₄ := hmax π hπ
      rw [hm] at hx
      nlinarith
  have hsum : dust H D (g b c) ω ≤ defect τ * tot := by linarith
  refine hsum.trans ?_
  have hexp := Real.exp_pos (-κ)
  have h₅ : defect τ * tot ≤ defect τ * (101 / 100 * ϑ) :=
    mul_le_mul_of_nonneg_left htot₂ (defect_pos τ).le
  have h₆ : defect τ = Real.exp (-κ) / 200 := rfl
  rw [h₆] at h₅ ⊢
  nlinarith

/-- **A set that divides all blocks of a chain.** The probability that a union of clusters and its
complement both have weight at least `ϑ / 25` in all blocks is exponentially small in `β |s|`. -/
theorem prob_divide_le (hg : ∀ b c π, 0 ≤ g b c π) (hτ : 0 < τ) (ht : 25 * τ = t) (htϑ : t ≤ ϑ)
    (htot : ∀ b ∈ s, ∀ c, 99 / 100 * ϑ ≤ ∑ π, g b c π ∧ ∑ π, g b c π ≤ 101 / 100 * ϑ)
    (hone : ∀ b ∈ s, ∀ c, ∑ π, g b c π ≤ 1)
    (hstar : ∀ π, ∑ e ∈ star H π, (u e : ℝ) ≤ β * load s g π)
    (hpair : ∀ π π', π ≠ π' →
      ∑ e ∈ star H π ∩ star H π', (u e : ℝ) ≤ β * (load s g π * load s g π'))
    (hcut : ∀ S S' : Finset W, Disjoint S S' →
      ∑ b ∈ s, β * ((∑ π ∈ S, half g b π) * (∑ π ∈ S', half g b π) - τ ^ 2 / 8) ≤
        ∑ e ∈ between H S S', (u e : ℝ))
    (hβ : 64 * cutoff τ ^ 2 ≤ β) (hβ' : 128 * cutoff τ * Real.exp (cutoff τ) ≤ β * τ)
    (hgood : ∀ b ∈ s, ∀ c, 1 / 2 < prob u fun ω ↦ ∃ x, (1 - defect τ) * ∑ π, g b c π ≤
      mass H (g b c) (openBonds ω) x) :
    prob u (fun ω ↦ ∃ S : Finset W, (∀ x y, H.Linked (openBonds ω) x y → (x ∈ S ↔ y ∈ S)) ∧
      ∀ b ∈ s, ϑ / 25 ≤ ∑ π ∈ S, half g b π ∧ ϑ / 25 ≤ ∑ π ∈ Sᶜ, half g b π) ≤
      Real.exp (-(τ ^ 2 / 16 * β * #s)) := by
  set κ := cutoff τ with hκ
  have hκ₀ : 0 < κ := cutoff_pos hτ
  have hβ₀ : 0 < β := (by positivity : 0 < 64 * κ ^ 2).trans_le hβ
  set D : Finset W := {π | β * load s g π ≤ κ} with hD
  have hlight (b : ι) (hb : b ∈ s) : ∑ π ∈ D, half g b π ≤ ϑ / 50 := by
    have h₁ := sum_light_le H hg hτ ht htϑ htot hstar hpair hβ hβ' hb (hgood b hb false)
    have h₂ := sum_light_le H hg hτ ht htϑ htot hstar hpair hβ hβ' hb (hgood b hb true)
    simp only [half, ← sum_div, sum_add_distrib]
    linarith
  -- Few heavy pieces.
  have hcard : (#Dᶜ : ℝ) ≤ τ ^ 2 / 16 * β * #s := by
    have h₁ : (#Dᶜ : ℝ) * κ ≤ β * #s := by
      calc _ = ∑ _π ∈ Dᶜ, κ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ π ∈ Dᶜ, β * load s g π := sum_le_sum fun π hπ ↦ by
            simp only [hD, mem_compl, mem_filter, mem_univ, true_and, not_le] at hπ
            exact hπ.le
        _ ≤ ∑ π, β * load s g π := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun π _ _ ↦ mul_nonneg hβ₀.le (load_nonneg hg π)
        _ = β * ∑ b ∈ s, ∑ π, half g b π := by
            rw [← mul_sum]
            simp only [load]
            rw [sum_comm]
        _ ≤ β * ∑ b ∈ s, 1 := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun b hb ↦ ?_) hβ₀.le
            simp only [half, ← sum_div, sum_add_distrib]
            linarith [hone b hb false, hone b hb true]
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
    have h₂ : κ * (τ ^ 2 / 16) = 1 := by
      rw [hκ, cutoff]
      field_simp
    calc (#Dᶜ : ℝ) = #Dᶜ * κ * (τ ^ 2 / 16) := by rw [mul_assoc, h₂, mul_one]
      _ ≤ β * #s * (τ ^ 2 / 16) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by ring
  have hτϑ : τ / 2 ≤ ϑ / 50 := by linarith
  have key := prob_cut_le H (u := u) Dᶜ
    (fun S ↦ ∀ b ∈ s, ϑ / 50 ≤ ∑ π ∈ S, half g b π ∧ ϑ / 50 ≤ ∑ π ∈ Dᶜ \ S, half g b π)
    (w := τ ^ 2 / 8 * β * #s) (fun S _ hS ↦ by
      refine le_trans ?_ (hcut S (Dᶜ \ S) disjoint_sdiff)
      calc _ = ∑ _b ∈ s, β * (τ / 2 * (τ / 2) - τ ^ 2 / 8) := by
            rw [sum_const, nsmul_eq_mul]
            ring
        _ ≤ _ := sum_le_sum fun b hb ↦ by
            obtain ⟨h₁, h₂⟩ := hS b hb
            refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hβ₀.le
            exact mul_le_mul (hτϑ.trans h₁) (hτϑ.trans h₂) (by positivity)
              ((by positivity : 0 ≤ τ / 2).trans (hτϑ.trans h₁)))
  have hsplit (b : ι) (hb : b ∈ s) (S : Finset W) (hS : ϑ / 25 ≤ ∑ π ∈ S, half g b π) :
      ϑ / 50 ≤ ∑ π ∈ Dᶜ ∩ S, half g b π := by
    have h₁ : ∑ π ∈ S, half g b π ≤ ∑ π ∈ D, half g b π + ∑ π ∈ Dᶜ ∩ S, half g b π := by
      rw [← sum_union (disjoint_compl_right.mono_right inter_subset_left)]
      refine sum_le_sum_of_subset_of_nonneg (fun π hπ ↦ ?_) fun π _ _ ↦ half_nonneg hg b π
      by_cases h : π ∈ D
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_compl.mpr h, hπ⟩)
    linarith [hlight b hb]
  calc _ ≤ prob u (fun ω ↦ ∃ S : Finset W,
        (∀ x y, H.Linked (openBonds ω) x y → (x ∈ S ↔ y ∈ S)) ∧ ∀ b ∈ s,
          ϑ / 50 ≤ ∑ π ∈ Dᶜ ∩ S, half g b π ∧ ϑ / 50 ≤ ∑ π ∈ Dᶜ \ (Dᶜ ∩ S), half g b π) := by
        refine prob_mono fun ω ⟨S, hS, h⟩ ↦ ⟨S, hS, fun b hb ↦ ?_⟩
        obtain ⟨h₁, h₂⟩ := h b hb
        refine ⟨hsplit b hb S h₁, ?_⟩
        rw [sdiff_inter_self_left, sdiff_eq_inter_compl]
        exact hsplit b hb Sᶜ h₂
    _ ≤ 2 ^ #Dᶜ * Real.exp (-(τ ^ 2 / 8 * β * #s)) := key
    _ ≤ Real.exp #Dᶜ * Real.exp (-(τ ^ 2 / 8 * β * #s)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [← mul_one (#Dᶜ : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
    _ ≤ _ := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)

end Joining
end StatMech.Excess
