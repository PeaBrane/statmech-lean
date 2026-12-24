module

public import StatMech.Percolation.SparseTail.Grid
public import StatMech.Percolation.PowersOfTwo.LargeClusters

/-!
# Percolation from one good block with few marked points

A block has marked points, which may be very few compared with its length. With high probability one
cluster of the block contains almost all rich marked points, and in two copies of the block a
positive proportion of the marked points is rich in both. There are couplings at distances `D j`,
`j ≥ j₀`, which grow at least like `D (j + 1) ≥ j⁴ D j`. The coupling at `D (j₀ + t)` may be as
small as `exp (-A t)`, up to a factor. If this factor, multiplied by the number of marked points, is
large, then there is an infinite cluster.

At the level `n` the block is repeated on a grid of `k² × k²` copies, `k = s + n`, at the distances
`D (j₀ + 2 n)` and `D (j₀ + 2 n + 1)`. The probability that a block of this level is not good is at
most `k⁻¹²`, and the proportion of lost points is at most `a / 8 - 1 / (k - 1)`. The number of
copies of the first block grows faster than exponentially, which compensates for the small
couplings.

* `Marks.Level`: the induction hypothesis at one level.
* `Marks.Level.succ`: the next level.
* `Marks.theta_pos`: the infinite cluster.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange
namespace StatMech.Excess
open TwoClusters (seenFrom connected_seenFrom)
open Renorm

/-- If `x + 1` lies in a cluster of `{1, …, V}` with at least `M` points, then the cluster of `0`
seen from `x + 1` has at least `M` points. -/
theorem seenFrom_mem_largeAt {V M t x : ℕ} {ω : Config 1} {T : Finset ℕ}
    (hT : ∀ y ∈ T, Renorm.Joined V ω t y) (hx : Renorm.Joined V ω t x) (hM : M ≤ #T) :
    seenFrom (x + 1) ω ∈ LargeAt M := by
  obtain ⟨T, hT', rfl⟩ := exists_subset_card_eq hM
  refine ⟨T.image fun y ↦ point (1 + (y : ℕ)) - point (x + 1 : ℕ), ?_, fun z hz ↦ ?_⟩
  · refine card_image_of_injective _ fun y y' hyy ↦ ?_
    have := point_injective (sub_left_injective hyy)
    omega
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨h₁, h₂, h₃⟩ := hx.symm.trans (hT y (hT' hy))
    refine connected_seenFrom ?_
    have := connected_of_linked h₃
    rwa [show ((x + 1 : ℕ) : ℤ) = 1 + (x : ℕ) by push_cast; ring]

namespace Marks

/-! ### Numbers -/

section Numbers

variable {k n t : ℕ} {a A G h r : ℝ}

/-- The proportion of lost points that is allowed at the level with grids of side `k²`. -/
def allowed (a : ℝ) (k : ℕ) : ℝ := a / 8 - 1 / ((k : ℝ) - 1)

theorem allowed_nonneg (ha : 0 < a) {s : ℕ} (hs : 4 ≤ s) (hsa : 16 / a ≤ (s : ℝ) - 1)
    (hk : s ≤ k) : 0 ≤ allowed a k := by
  have hs' : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hk' : (s : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 1 / ((k : ℝ) - 1) ≤ a / 16 := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ ha] at hsa
    nlinarith
  unfold allowed
  linarith

theorem allowed_le (hk : 4 ≤ k) : 8 * allowed a k ≤ a := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 ≤ 1 / ((k : ℝ) - 1) := by
    refine one_div_nonneg.mpr ?_
    linarith
  unfold allowed
  linarith

theorem allowed_succ (hk : 4 ≤ k) :
    allowed a k + 1 / ((k ^ 2 : ℕ) : ℝ) ^ 2 ≤ allowed a (k + 1) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (0 : ℝ) < k - 1 := by linarith
  have h₂ : 1 / ((k : ℝ) - 1) - 1 / k = 1 / ((k - 1) * k) := by field_simp; ring
  have h₃ : 1 / ((k ^ 2 : ℕ) : ℝ) ^ 2 ≤ 1 / (((k : ℝ) - 1) * k) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    have h₄ : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have h₅ : (k : ℝ) ^ 2 ≤ (k ^ 2) ^ 2 := le_self_pow₀ h₄ (by norm_num)
    have h₆ : ((k : ℝ) - 1) * k = k ^ 2 - k := by ring
    linarith
  unfold allowed
  push_cast at h₃ ⊢
  rw [add_sub_cancel_right]
  linarith

/-- Closed edges between two blocks. -/
theorem exp_neg_le (hA : 0 ≤ A) (hG : 0 < G) (hh : 0 < h) (ht : t ≤ 2 * n + 1)
    (hr : G * Real.exp (-(A * t)) ≤ r) :
    Real.exp (-(h * r)) ≤ Real.exp A / G * Real.exp (2 * A * n) / h := by
  have ht' : (t : ℝ) ≤ 2 * n + 1 := by exact_mod_cast ht
  have h₁ : G * Real.exp (-(A * (2 * n + 1))) ≤ r := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hG.le) hr
    exact neg_le_neg (mul_le_mul_of_nonneg_left ht' hA)
  have hy : 0 < h * (G * Real.exp (-(A * (2 * n + 1)))) := by positivity
  have h₂ : Real.exp (-(h * r)) ≤ (h * (G * Real.exp (-(A * (2 * n + 1)))))⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ hy ?_
    have := mul_le_mul_of_nonneg_left h₁ hh.le
    linarith [Real.add_one_le_exp (h * r)]
  refine h₂.trans_eq ?_
  have h₃ : Real.exp (A * (2 * n + 1)) = Real.exp A * Real.exp (2 * A * n) := by
    rw [← Real.exp_add]
    ring_nf
  rw [Real.exp_neg, h₃]
  field_simp

theorem succ_pow_le (hk : 4 ≤ k) : 2 * ((k : ℝ) + 1) ^ 12 ≤ (k : ℝ) ^ 16 := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : ((k : ℝ) + 1) ^ 12 ≤ (5 / 4 * k) ^ 12 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 12
  have h₂ : (4 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk' 4
  have h₃ : (0 : ℝ) ≤ (k : ℝ) ^ 12 := by positivity
  have h₄ := mul_le_mul_of_nonneg_left h₂ h₃
  rw [mul_pow] at h₁
  norm_num at h₁ h₄
  have h₅ : (k : ℝ) ^ 16 = k ^ 12 * k ^ 4 := by ring
  rw [h₅]
  linarith

theorem growth_le (hk : 4 ≤ k) (hkA : 27 * Real.exp (2 * A) ≤ (k : ℝ) ^ 4) :
    Real.exp (2 * A) * (4 * ((k : ℝ) + 1) ^ 4 * ((k : ℝ) + 2) ^ 12) ≤
      (k : ℝ) ^ 4 * (4 * (k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 12) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : ((k : ℝ) + 1) ^ 4 ≤ 3 * (k : ℝ) ^ 4 := by
    have h : ((k : ℝ) + 1) ^ 4 ≤ (5 / 4 * k) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    rw [mul_pow] at h
    norm_num at h
    have : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
    linarith
  have h₂ : ((k : ℝ) + 2) ^ 12 ≤ 9 * ((k : ℝ) + 1) ^ 12 := by
    have h : ((k : ℝ) + 2) ^ 12 ≤ (6 / 5 * (k + 1)) ^ 12 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 12
    rw [mul_pow] at h
    norm_num at h
    have : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 12 := by positivity
    linarith
  calc Real.exp (2 * A) * (4 * ((k : ℝ) + 1) ^ 4 * ((k : ℝ) + 2) ^ 12)
      ≤ Real.exp (2 * A) * (4 * (3 * (k : ℝ) ^ 4) * (9 * ((k : ℝ) + 1) ^ 12)) := by gcongr
    _ = 27 * Real.exp (2 * A) * (4 * (k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 12) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hkA (by positivity)

/-- The recursion for the probability of a block that is not good. -/
theorem recursion_le (hk : 4 ≤ k) {b ε : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / (k : ℝ) ^ 12)
    (hε : ε * (4 * (k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 12) ≤ 1) :
    (((k ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * b ^ 2 + ((k ^ 2 : ℕ) : ℝ) ^ 2 * (2 * ε) ≤
      1 / ((k : ℝ) + 1) ^ 12 := by
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hS : (0 : ℝ) < ((k : ℝ) + 1) ^ 12 := by positivity
  have h₁ : (((k ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * b ^ 2 ≤ 1 / (2 * ((k : ℝ) + 1) ^ 12) := by
    have h₂ : (((k ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * b ^ 2 ≤
        (((k ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * (1 / (k : ℝ) ^ 12) ^ 2 := by gcongr
    refine h₂.trans ?_
    have h₃ : (((k ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * (1 / (k : ℝ) ^ 12) ^ 2 = 1 / (k : ℝ) ^ 16 := by
      push_cast
      field_simp
    rw [h₃]
    exact one_div_le_one_div_of_le (by positivity) (succ_pow_le hk)
  have h₂ : ((k ^ 2 : ℕ) : ℝ) ^ 2 * (2 * ε) ≤ 1 / (2 * ((k : ℝ) + 1) ^ 12) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  have h₃ : 1 / (2 * ((k : ℝ) + 1) ^ 12) + 1 / (2 * ((k : ℝ) + 1) ^ 12) =
      1 / ((k : ℝ) + 1) ^ 12 := by field_simp; norm_num
  linarith

end Numbers

/-! ### The levels -/

variable {I : Type*} [Fintype I] (B : Marks I) {K : ℕ → ℝ≥0} {D : ℕ → ℕ} {a q A G z : ℝ}
  {s j₀ f n V M : ℕ} {O : Finset ℕ}

/-- The assumptions on the first block and on the couplings. -/
structure Start (K : ℕ → ℝ≥0) (D : ℕ → ℕ) (a q A G : ℝ) (s j₀ f : ℕ) : Prop where
  a_pos : 0 < a
  A_nonneg : 0 ≤ A
  G_pos : 0 < G
  s_ge : 4 ≤ s
  s_ge_a : 16 / a ≤ (s : ℝ) - 1
  s_ge_A : 27 * Real.exp (2 * A) ≤ (s : ℝ) ^ 4
  s_le : s ≤ j₀
  growth : ∀ j ≥ j₀, j ^ 4 * D j ≤ D (j + 1)
  size_le : B.size ≤ D j₀
  f_pos : 0 < f
  fiber : ∀ y, #{i | B.pos i = y} ≤ f
  good : (lineLaw K).real (B.Good B.size {0} (a / 16))ᶜ ≤ 1 / (s : ℝ) ^ 12
  thin : ∀ d ≥ B.size, (lineLaw K).real (B.Thin d a) ≤ q
  rate : ∀ t : ℕ, G * Real.exp (-(A * t)) ≤ K (D (j₀ + t)) * (a / 4 * (Fintype.card I / f))
  small : (16 * q + Real.exp A / G) * (4 * (s : ℝ) ^ 4 * ((s : ℝ) + 1) ^ 12) ≤ 1

/-- The induction hypothesis: a block at the level `n` of length `V`, with copies of the first block
at the positions `O`. -/
structure Level (K : ℕ → ℝ≥0) (D : ℕ → ℕ) (a A z : ℝ) (s j₀ n V : ℕ) (O : Finset ℕ) : Prop where
  placed : B.Placed O V
  nonempty : O.Nonempty
  le : V ≤ D (j₀ + 2 * n)
  card : z * Real.exp (2 * A * n) * (4 * ((s + n : ℕ) : ℝ) ^ 4 * (((s + n : ℕ) : ℝ) + 1) ^ 12) ≤ #O
  bad : (lineLaw K).real (B.Good V O (allowed a (s + n)))ᶜ ≤ 1 / ((s + n : ℕ) : ℝ) ^ 12

variable {B}

omit [Fintype I] in
theorem size_pos [Nonempty I] (B : Marks I) : 0 < B.size :=
  (Nat.zero_le _).trans_lt (B.pos_lt (Classical.arbitrary I))

theorem Start.q_nonneg (h : B.Start K D a q A G s j₀ f) : 0 ≤ q :=
  measureReal_nonneg.trans (h.thin _ le_rfl)

theorem Start.z_pos (h : B.Start K D a q A G s j₀ f) : 0 < 16 * q + Real.exp A / G := by
  have := h.q_nonneg
  have := h.G_pos
  positivity

theorem Start.q_le (h : B.Start K D a q A G s j₀ f) : 16 * q ≤ 1 / 4 := by
  have h₁ := h.z_pos
  have h₂ : (1 : ℝ) ≤ (s : ℝ) ^ 4 * ((s : ℝ) + 1) ^ 12 := by
    have hs : (4 : ℝ) ≤ s := by exact_mod_cast h.s_ge
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have h₃ := mul_le_mul_of_nonneg_left h₂ h₁.le
  have h₄ : 0 < Real.exp A / G := div_pos (Real.exp_pos _) h.G_pos
  linarith [h.small]

theorem Start.zero (h : B.Start K D a q A G s j₀ f) :
    B.Level K D a A (16 * q + Real.exp A / G) s j₀ 0 B.size {0} where
  placed := ⟨fun o ho ↦ by rw [mem_singleton.mp ho, zero_add], fun o ho o' ho' hne ↦
    (hne ((mem_singleton.mp ho).trans (mem_singleton.mp ho').symm)).elim⟩
  nonempty := singleton_nonempty 0
  le := h.size_le
  card := by simpa using h.small
  bad := by
    refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr (B.good_mono ?_))) h.good
    have hs : (4 : ℝ) ≤ s := by exact_mod_cast h.s_ge
    have h₁ : 1 / ((s : ℝ) - 1) ≤ a / 16 := by
      have := h.s_ge_a
      have ha := h.a_pos
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ ha] at this
      nlinarith
    rw [allowed, add_zero]
    linarith

/-- Two good neighbours of the level `n` are joined with high probability. -/
theorem Level.real_apart_le [Nonempty I] (h : B.Start K D a q A G s j₀ f)
    (hL : B.Level K D a A z s j₀ n V O) {t : ℕ} (ht : t ≤ 2 * n + 1) (hV : V ≤ D (j₀ + t)) :
    (lineLaw K).real (B.Apart V O (allowed a (s + n)) (D (j₀ + t))) ≤
      (16 * q + Real.exp A / G) * Real.exp (2 * A * n) / #O := by
  have hO : (0 : ℝ) < #O := Nat.cast_pos.mpr hL.nonempty.card_pos
  have hsize : B.size ≤ D (j₀ + t) := by
    obtain ⟨o, ho⟩ := hL.nonempty
    have := hL.placed.le o ho
    omega
  refine (B.real_apart_le hL.placed hL.nonempty hV h.a_pos.le (h.thin _ hsize)
    (by linarith [h.q_le]) (allowed_le (h.s_ge.trans (Nat.le_add_right _ _))) h.f_pos
    h.fiber).trans ?_
  have h₁ := exp_neg_le h.A_nonneg h.G_pos hO ht (h.rate t)
  have h₂ : (K (D (j₀ + t)) : ℝ) * (a / 4 * (#O * Fintype.card I) / f) =
      #O * (K (D (j₀ + t)) * (a / 4 * (Fintype.card I / f))) := by ring
  have h₃ : 16 * q / #O ≤ 16 * q * Real.exp (2 * A * n) / #O := by
    refine div_le_div_of_nonneg_right ?_ hO.le
    refine le_mul_of_one_le_right (by linarith [h.q_nonneg]) (Real.one_le_exp ?_)
    have := h.A_nonneg
    positivity
  rw [h₂]
  refine (add_le_add h₃ h₁).trans_eq ?_
  ring

theorem Start.growth' (h : B.Start K D a q A G s j₀ f) {j : ℕ} (hj : j₀ ≤ j) (hk : s + n ≤ j) :
    (s + n) ^ 2 * D j ≤ D (j + 1) := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (h.growth j hj)
  have := h.s_ge
  exact (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 4)).trans (Nat.pow_le_pow_left hk 4)

/-- **The next level.** -/
theorem Level.succ [Nonempty I] (h : B.Start K D a q A G s j₀ f)
    (hL : B.Level K D a A (16 * q + Real.exp A / G) s j₀ n V O) :
    ∃ V' O', B.Level K D a A (16 * q + Real.exp A / G) s j₀ (n + 1) V' O' := by
  have hs := h.s_ge
  have hj := h.s_le
  have hk : 4 ≤ s + n := by omega
  have hz := h.z_pos
  have hO : (0 : ℝ) < #O := Nat.cast_pos.mpr hL.nonempty.card_pos
  have hsize : 0 < V := by
    obtain ⟨o, ho⟩ := hL.nonempty
    have := hL.placed.le o ho
    have := B.size_pos
    omega
  have hD₀ : 0 < D (j₀ + 2 * n) := hsize.trans_le hL.le
  have hR : 2 ≤ (s + n) ^ 2 := by nlinarith
  have hD : (s + n) ^ 2 * D (j₀ + 2 * n) ≤ D (j₀ + (2 * n + 1)) :=
    h.growth' (by omega) (by omega)
  have hD' : D (j₀ + 2 * n) ≤ D (j₀ + (2 * n + 1)) :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans hD
  have hallow := allowed_nonneg h.a_pos hs h.s_ge_a (Nat.le_add_right s n)
  refine ⟨(s + n) ^ 2 * D (j₀ + (2 * n + 1)),
    spread ((s + n) ^ 2) (D (j₀ + 2 * n)) (D (j₀ + (2 * n + 1))) O, ?_, ?_, ?_, ?_, ?_⟩
  · exact B.placed_spread hL.placed hL.le hD
  · refine card_pos.mp ?_
    rw [B.card_spread hL.placed B.size_pos hL.le hD]
    exact Nat.mul_pos (by positivity) hL.nonempty.card_pos
  · exact h.growth' (by omega) (by omega)
  · rw [B.card_spread hL.placed B.size_pos hL.le hD]
    have h₁ : 27 * Real.exp (2 * A) ≤ ((s + n : ℕ) : ℝ) ^ 4 := h.s_ge_A.trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_add_right _ _)) 4)
    have h₂ := growth_le hk h₁
    have h₃ := mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ (16 * q + Real.exp A / G) * Real.exp (2 * A * n))
    have h₄ := mul_le_mul_of_nonneg_left hL.card (by positivity : 0 ≤ ((s + n : ℕ) : ℝ) ^ 4)
    have h₅ : Real.exp (2 * A * ((n + 1 : ℕ) : ℝ)) = Real.exp (2 * A * n) * Real.exp (2 * A) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    rw [h₅, show ((s + (n + 1) : ℕ) : ℝ) = ((s + n : ℕ) : ℝ) + 1 by push_cast; ring,
      show ((s + n : ℕ) : ℝ) + 1 + 1 = ((s + n : ℕ) : ℝ) + 2 by ring]
    push_cast at h₃ h₄ ⊢
    linarith
  · have hε₁ := hL.real_apart_le h (t := 2 * n) (by omega) hL.le
    have hε₂ := hL.real_apart_le h (t := 2 * n + 1) le_rfl (hL.le.trans hD')
    have h₁ := B.real_not_good_le hL.placed B.size_pos hR hL.le hD₀ hD hallow (allowed_succ hk)
      hε₁ hε₂
    refine h₁.trans ((recursion_le hk measureReal_nonneg hL.bad ?_).trans_eq ?_)
    · rw [div_mul_eq_mul_div, div_le_one hO]
      exact hL.card
    · push_cast
      ring_nf

/-! ### The infinite cluster -/

/-- The cluster of `0` is as large as the number of marked points of a level, with a probability
that does not depend on the level. -/
theorem Level.le_real_largeAt [Nonempty I] (h : B.Start K D a q A G s j₀ f)
    (hL : B.Level K D a A z s j₀ n V O) (hM : (M : ℝ) ≤ a / 4 * (#O * Fintype.card I) / f) :
    a / 8 ≤ (lineLaw K).real (LargeAt M) := by
  have ha := h.a_pos
  have hk : 4 ≤ s + n := h.s_ge.trans (Nat.le_add_right _ _)
  have hO : (0 : ℝ) < #O := Nat.cast_pos.mpr hL.nonempty.card_pos
  have hO₁ : (1 : ℝ) ≤ #O := by exact_mod_cast hL.nonempty.card_pos
  have hI : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hf : (0 : ℝ) < f := Nat.cast_pos.mpr h.f_pos
  set N : ℝ := #O * Fintype.card I with hN
  have hN₀ : 0 < N := by positivity
  set δ := allowed a (s + n)
  have hδ : 8 * δ ≤ a := allowed_le hk
  have hsize : B.size ≤ V := by
    obtain ⟨o, ho⟩ := hL.nonempty
    have := hL.placed.le o ho
    omega
  have h₁ : (lineLaw K).real (B.Good V O δ)ᶜ ≤ 1 / 4 := by
    refine hL.bad.trans ?_
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hk' : (4 : ℝ) ≤ ((s + n : ℕ) : ℝ) := by exact_mod_cast hk
    exact hk'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h₂ : (lineLaw K).real {ω | (#(B.common O V ω) : ℝ) < a / 2 * N} ≤ 1 / 4 := by
    refine (B.real_few_common_le hL.placed hL.nonempty le_rfl ha.le (h.thin V hsize)
      (by linarith [h.q_le])).trans ?_
    rw [div_le_iff₀ hO]
    linarith [h.q_le]
  let Y (e : ℕ × I) : Set (Config 1) := {ω | seenFrom (e.1 + B.pos e.2 + 1) ω ∈ LargeAt M}
  have hY (e : ℕ × I) : MeasurableSet (Y e) := measurable_seenFrom _ (measurableSet_largeAt M)
  have hmarkov := Interface.card_events_markov (μ := lineLaw K) (O ×ˢ (univ : Finset I)) (Y := Y) hY
    (p := (lineLaw K).real (LargeAt M))
    (fun e _ ↦ (real_seenFrom K _ (measurableSet_largeAt M)).le) (t := a / 4 * N) (by positivity)
  have hcover : (Set.univ : Set (Config 1)) ⊆ ((B.Good V O δ)ᶜ ∪
      {ω | (#(B.common O V ω) : ℝ) < a / 2 * N}) ∪
        {ω | a / 4 * N ≤ #{e ∈ O ×ˢ (univ : Finset I) | ω ∈ Y e}} := by
    intro ω _
    by_cases hg : ω ∈ B.Good V O δ
    swap
    · exact .inl (.inl hg)
    by_cases hc : (#(B.common O V ω) : ℝ) < a / 2 * N
    · exact .inl (.inr hc)
    refine .inr ?_
    set t := B.top V O δ ω
    set T : Finset (ℕ × I) := {e ∈ O ×ˢ univ | Renorm.Joined V ω t (e.1 + B.pos e.2)}
    have hsub : B.common O V ω ⊆ T ∪ B.lost V O ω t := by
      intro e he
      obtain ⟨hp, h₃, -⟩ := mem_filter.mp he
      by_cases h₄ : Renorm.Joined V ω t (e.1 + B.pos e.2)
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, h₄⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, h₃, h₄⟩)
    have hT : a / 4 * N ≤ #T := by
      have h₃ : (#(B.common O V ω) : ℝ) ≤ #T + #(B.lost V O ω t) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      have h₄ : (#(B.lost V O ω t) : ℝ) ≤ δ * N := B.small_top hg
      have h₅ := mul_le_mul_of_nonneg_right hδ hN₀.le
      linarith [not_lt.mp hc]
    have hcard : M ≤ #(T.image fun e ↦ e.1 + B.pos e.2) := by
      have h₃ : (#T : ℝ) ≤ f * #(T.image fun e ↦ e.1 + B.pos e.2) := by
        exact_mod_cast B.card_marks_le hL.placed h.fiber (filter_subset _ _ : T ⊆ O ×ˢ univ)
      have h₄ : (M : ℝ) ≤ #(T.image fun e ↦ e.1 + B.pos e.2) := by
        refine hM.trans ?_
        rw [div_le_iff₀' hf]
        exact hT.trans h₃
      exact_mod_cast h₄
    refine hT.trans (Nat.cast_le.mpr (card_le_card fun e he ↦ ?_))
    obtain ⟨he, hj⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨he, seenFrom_mem_largeAt (T := T.image fun e ↦ e.1 + B.pos e.2)
      (fun y hy ↦ ?_) hj hcard⟩
    obtain ⟨e', he', rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp he').2
  have h₃ := (measureReal_mono (μ := lineLaw K) hcover).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [probReal_univ] at h₃
  have h₄ : 1 / 2 ≤ N * (lineLaw K).real (LargeAt M) / (a / 4 * N) := by
    refine le_trans (by linarith) (hmarkov.trans_eq ?_)
    rw [card_product, card_univ]
    push_cast
    rfl
  rw [le_div_iff₀ (by positivity)] at h₄
  refine le_of_mul_le_mul_left ?_ hN₀
  linarith

/-- **Percolation from one good block with few marked points.** -/
theorem theta_pos [Nonempty I] (h : B.Start K D a q A G s j₀ f) : 0 < theta K := by
  have hz := h.z_pos
  have ha := h.a_pos
  have hf : (0 : ℝ) < f := Nat.cast_pos.mpr h.f_pos
  have hI : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hlevels (n : ℕ) : ∃ V O, B.Level K D a A (16 * q + Real.exp A / G) s j₀ n V O := by
    induction n with
    | zero => exact ⟨_, _, h.zero⟩
    | succ n ih =>
      obtain ⟨V, O, hL⟩ := ih
      exact hL.succ h
  refine (by positivity : 0 < a / 8).trans_le (ge_of_tendsto' (tendsto_large K) fun M ↦ ?_)
  rw [← lineLaw_largeAt]
  obtain ⟨n, hn⟩ := exists_nat_ge (f * M / (a / 4 * (16 * q + Real.exp A / G)))
  obtain ⟨V, O, hL⟩ := hlevels n
  refine hL.le_real_largeAt h ?_
  have h₁ : (16 * q + Real.exp A / G) * n ≤ #O := by
    refine le_trans ?_ hL.card
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    have h₂ : 1 ≤ Real.exp (2 * A * n) := by
      refine Real.one_le_exp ?_
      have := h.A_nonneg
      positivity
    have h₃ : (n : ℝ) ≤ ((s + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n s
    have h₄ : (1 : ℝ) ≤ ((s + n : ℕ) : ℝ) := by
      have := h.s_ge
      exact_mod_cast (by omega : 1 ≤ s + n)
    have h₅ : ((s + n : ℕ) : ℝ) ≤ ((s + n : ℕ) : ℝ) ^ 4 := le_self_pow₀ h₄ (by norm_num)
    have h₆ : (1 : ℝ) ≤ (((s + n : ℕ) : ℝ) + 1) ^ 12 := one_le_pow₀ (by linarith)
    calc (n : ℝ) ≤ 1 * (((s + n : ℕ) : ℝ) ^ 4 * 1) := by linarith
      _ ≤ Real.exp (2 * A * n) * (4 * ((s + n : ℕ) : ℝ) ^ 4 * (((s + n : ℕ) : ℝ) + 1) ^ 12) := by
        gcongr
        linarith
  rw [div_le_iff₀ (by positivity)] at hn
  rw [le_div_iff₀ hf]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ a / 4)
  have h₃ := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ a / 4 * (#O : ℝ))
  linarith

end Marks
end StatMech.Excess
