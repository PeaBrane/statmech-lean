module

public import StatMech.Percolation.PowersOfTwo.Columns

/-!
# A grid of columns and blocks

The interval `{1, …, N}` is cut into long blocks of length `D`, these into short blocks of length
`D₀`, and these into columns with spacing `L`. The numbers `L / Q`, `D₀ / L` and `D / D₀` are powers
of two, and `N / D` is any number `G ≥ 4`. The points of the grid are the multiples of `Q`. A change
of a binary digit of the number of a column, of a point in it, or of a short block is a translation.

* `Grid`: the lengths.
* `sum_cut_le`: the split pairs in the grid.
* `interval_subset`: the intervals consist of blocks.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
namespace StatMech.Excess
open Anchors Columns Majority
open Renorm (Joined)
open CubeSplit (toggle)

/-- The lengths `Q`, `L = Q 2^r`, `D₀ = L 2^m`, `D = D₀ 2^p` and `N = D G`, the half-width `R` of
the windows and the two sizes. -/
structure Grid where
  (Q r m p G R n M : ℕ)
  hQ : 0 < Q
  hr : 1 ≤ r
  hm : 2 ≤ m
  hp : 1 ≤ p
  hG : 4 ≤ G
  hR : 4 * R ≤ Q * 2 ^ r

namespace Grid

variable (g : Grid) {K : ℕ → ℝ≥0} {u u' z z' w w' c x d : ℕ} {ω : Config 1} {δ : ℝ}

/-- The spacing of a column. -/
def L : ℕ := g.Q * 2 ^ g.r
/-- The length of a short block. -/
def D₀ : ℕ := g.L * 2 ^ g.m
/-- The length of a long block. -/
def D : ℕ := g.D₀ * 2 ^ g.p
/-- The length of the interval. -/
def N : ℕ := g.D * g.G
/-- The number of short blocks. -/
def W : ℕ := 2 ^ g.p * g.G
/-- The probability that a point is rich. -/
def rich (K : ℕ → ℝ≥0) : ℝ := (lineLaw K).real (Rich g.R g.n 0)
/-- The first point of a column. -/
def base (u w : ℕ) : ℕ := g.Q * (u + 1) + g.D₀ * w
/-- The points of a grid. -/
def site (u z w : ℕ) : ℕ := g.base u w + g.L * z

theorem N_eq : g.N = g.D₀ * g.W := by rw [N, D, W, mul_assoc]

theorem two_le_L : 2 ≤ g.L := by
  have h₁ : 2 ^ 1 ≤ 2 ^ g.r := Nat.pow_le_pow_right two_pos g.hr
  exact (Nat.mul_le_mul g.hQ h₁).trans' (by norm_num)

theorem N_cast : (g.N : ℝ) = g.Q * 2 ^ g.r * 2 ^ g.m * g.W := by
  rw [N_eq, D₀, L]
  push_cast
  ring

theorem W_pos : 0 < g.W := Nat.mul_pos (by positivity) (by have := g.hG; omega)

/-! ### Points of the grid -/

theorem site_bounds (hu : u < 2 ^ g.r) (hz : z < 2 ^ g.m) :
    g.D₀ * w < g.site u z w ∧ g.site u z w ≤ g.D₀ * w + g.D₀ := by
  have h₁ := Nat.mul_le_mul_left g.Q hu
  have h₂ := Nat.mul_le_mul_left g.L hz
  have h₃ : 0 < g.Q * (u + 1) := Nat.mul_pos g.hQ (Nat.succ_pos u)
  rw [Nat.mul_succ] at h₂
  change g.Q * (u + 1) ≤ g.L at h₁
  change g.L * z + g.L ≤ g.D₀ at h₂
  unfold site base
  omega

/-- Two numbers with the same remainder in `{1, …, A}`. -/
theorem digits {A a a' b b' : ℕ} (ha : 0 < a) (haA : a ≤ A) (ha' : 0 < a') (haA' : a' ≤ A)
    (h : A * b + a = A * b' + a') : a = a' ∧ b = b' := by
  rcases lt_trichotomy b b' with hlt | rfl | hlt
  · have := Nat.mul_le_mul_left A (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega
  · exact ⟨by omega, rfl⟩
  · have := Nat.mul_le_mul_left A (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega

theorem site_injective (hu : u < 2 ^ g.r) (hu' : u' < 2 ^ g.r) (hz : z < 2 ^ g.m)
    (hz' : z' < 2 ^ g.m) (h : g.site u z w = g.site u' z' w') : u = u' ∧ z = z' ∧ w = w' := by
  have h₁ := g.site_bounds (w := 0) hu hz
  have h₂ := g.site_bounds (w := 0) hu' hz'
  have hs (u z w : ℕ) : g.site u z w = g.D₀ * w + g.site u z 0 := by
    unfold site base
    ring
  rw [hs, hs u'] at h
  simp only [mul_zero, zero_add] at h₁ h₂
  obtain ⟨h₃, h₄⟩ := digits h₁.1 h₁.2 h₂.1 h₂.2 h
  have hs' (u z : ℕ) : g.site u z 0 = g.L * z + g.Q * (u + 1) := by
    unfold site base
    ring
  rw [hs', hs'] at h₃
  obtain ⟨h₅, h₆⟩ := digits (Nat.mul_pos g.hQ (Nat.succ_pos u)) (Nat.mul_le_mul_left g.Q hu)
    (Nat.mul_pos g.hQ (Nat.succ_pos u')) (Nat.mul_le_mul_left g.Q hu') h₃
  have := Nat.eq_of_mul_eq_mul_left g.hQ h₅
  exact ⟨by omega, h₆, h₄⟩

theorem site_le (hu : u < 2 ^ g.r) (hz : z < 2 ^ g.m) (hw : w < g.W) : g.site u z w ≤ g.N := by
  have h := Nat.mul_le_mul_left g.D₀ (Nat.succ_le_of_lt hw)
  rw [Nat.mul_succ, ← N_eq] at h
  exact (g.site_bounds hu hz).2.trans h

theorem site_pos (u z w : ℕ) : 1 ≤ g.site u z w := by
  have h₃ : 0 < g.Q * (u + 1) := Nat.mul_pos g.hQ (Nat.succ_pos u)
  unfold site base
  omega

/-! ### Split pairs -/

/-- The probability of a split pair at a point of the grid, if the pair lies in `{1, …, N}`. -/
def cut (K : ℕ → ℝ≥0) (d x : ℕ) : ℝ :=
  if x + d ≤ g.N then (lineLaw K).real (Split g.N g.R g.n g.M d x) else 0

theorem cut_nonneg (K : ℕ → ℝ≥0) (d x : ℕ) : 0 ≤ g.cut K d x := by
  unfold cut
  split_ifs
  exacts [measureReal_nonneg, le_rfl]

/-- The sum over the points of the grid is at most `N` times the density. -/
theorem sum_cut_le (K : ℕ → ℝ≥0) (d : ℕ) :
    ∑ w ∈ range g.W, ∑ u : Fin g.r → Bool, ∑ z : Fin g.m → Bool,
      g.cut K d (g.site (num u) (num z) w) ≤ g.N * splitDensity K g.N g.R g.n g.M d := by
  have hN : (0 : ℝ) < g.N := by
    have : 1 ≤ g.N := (g.site_pos 0 0 0).trans (g.site_le (by positivity) (by positivity) g.W_pos)
    exact_mod_cast this
  let f (a : ℕ × (Fin g.r → Bool) × (Fin g.m → Bool)) : ℕ := g.site (num a.2.1) (num a.2.2) a.1
  let I : Finset (ℕ × (Fin g.r → Bool) × (Fin g.m → Bool)) := range g.W ×ˢ (univ ×ˢ univ)
  have h₀ : ∑ w ∈ range g.W, ∑ u : Fin g.r → Bool, ∑ z : Fin g.m → Bool,
      g.cut K d (g.site (num u) (num z) w) = ∑ a ∈ I, g.cut K d (f a) := by
    simp only [I, sum_product, f]
  have hinj : Set.InjOn f I := fun a _ a' _ h ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := g.site_injective (num_lt a.2.1) (num_lt a'.2.1) (num_lt a.2.2)
      (num_lt a'.2.2) h
    exact Prod.ext h₃ (Prod.ext (num_injective h₁) (num_injective h₂))
  rw [h₀, splitDensity, mul_div_cancel₀ _ hN.ne', ← sum_image (f := g.cut K d) hinj]
  have h₁ : ∑ x ∈ Icc 1 (g.N - d), (lineLaw K).real (Split g.N g.R g.n g.M d x) =
      ∑ x ∈ Icc 1 (g.N - d), g.cut K d x := sum_congr rfl fun x hx ↦ by
    have := mem_Icc.mp hx
    rw [cut, ite_eq_left (by omega)]
  rw [h₁]
  rw [← sum_filter_ne_zero]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ g.cut_nonneg K d x
  obtain ⟨hx, hne⟩ := mem_filter.mp hx
  obtain ⟨a, -, rfl⟩ := mem_image.mp hx
  have h₂ : f a + d ≤ g.N := by
    by_contra h
    exact hne (by rw [cut, ite_eq_right h])
  exact mem_Icc.mpr ⟨g.site_pos _ _ _, Nat.le_sub_of_add_le h₂⟩

/-! ### Columns and blocks of the grid -/

/-- A column of the grid. -/
def col (u : Fin g.r → Bool) (w : ℕ) : Finset ℕ := column (g.base (num u) w) g.L g.m

/-- A short block. -/
def block (w : ℕ) : Finset ℕ := univ.biUnion fun u ↦ g.col u w

/-- The multiples of `Q` in a long block. -/
def interval (c : ℕ) : Finset ℕ := {x ∈ Ioc (g.D * c) (g.D * c + g.D) | g.Q ∣ x}

theorem mem_col {u : Fin g.r → Bool} :
    x ∈ g.col u w ↔ ∃ z : Fin g.m → Bool, g.site (num u) (num z) w = x := mem_column

theorem sum_col (u : Fin g.r → Bool) (w : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ g.col u w, f x = ∑ z : Fin g.m → Bool, f (g.site (num u) (num z) w) :=
  sum_column (by have := g.two_le_L; omega) f

theorem col_disjoint {u u' : Fin g.r → Bool} (h : u ≠ u') : Disjoint (g.col u w) (g.col u' w) := by
  refine disjoint_left.mpr fun x hx hx' ↦ ?_
  obtain ⟨z, rfl⟩ := g.mem_col.mp hx
  obtain ⟨z', hz'⟩ := g.mem_col.mp hx'
  have := g.site_injective (num_lt u') (num_lt u) (num_lt z') (num_lt z) hz'
  exact h (num_injective this.1.symm)

theorem sum_block (w : ℕ) (f : ℕ → ℝ) : ∑ x ∈ g.block w, f x =
    ∑ u : Fin g.r → Bool, ∑ z : Fin g.m → Bool, f (g.site (num u) (num z) w) := by
  rw [block, sum_biUnion fun u _ u' _ h ↦ g.col_disjoint h]
  exact sum_congr rfl fun u _ ↦ g.sum_col u w f

theorem card_block_le (w : ℕ) : (#(g.block w) : ℝ) ≤ 2 ^ g.r * 2 ^ g.m := by
  have h : (#(g.block w) : ℝ) ≤ ∑ u : Fin g.r → Bool, (#(g.col u w) : ℝ) := by
    exact_mod_cast card_biUnion_le
  refine (h.trans (sum_le_sum fun u _ ↦ card_column_le _ _ _)).trans_eq ?_
  simp

/-- The multiples of `Q` in a long block are the points of its short blocks. -/
theorem interval_subset (c : ℕ) :
    g.interval c ⊆ univ.biUnion fun v : Fin g.p → Bool ↦ g.block (num v + 2 ^ g.p * c) := by
  intro x hx
  obtain ⟨hx, t, rfl⟩ := mem_filter.mp hx
  obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hx
  have ht : 0 < t := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h₁
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hD : g.D = g.Q * (2 ^ g.r * 2 ^ g.m * 2 ^ g.p) := by
    unfold D D₀ L
    ring
  set A := 2 ^ g.r with hA
  set B := 2 ^ g.m with hB
  set P := 2 ^ g.p with hP
  have hA₀ : 0 < A := by positivity
  have hB₀ : 0 < B := by positivity
  rw [hD, mul_assoc] at h₁
  have h₃ : A * B * P * c < t + 1 := Nat.lt_of_mul_lt_mul_left h₁
  have h₄ : t + 1 ≤ A * B * P * c + A * B * P := by
    refine Nat.le_of_mul_le_mul_left (h₂.trans_eq ?_) g.hQ
    rw [hD]
    ring
  obtain ⟨u, hu⟩ := exists_num (m := g.r) (Nat.mod_lt t hA₀)
  obtain ⟨z, hz⟩ := exists_num (m := g.m) (Nat.mod_lt (t / A) hB₀)
  have h₅ : A * B * (P * c) ≤ t := by
    rw [← mul_assoc]
    omega
  have h₆ : P * c ≤ t / A / B := by
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  have h₇ : t / A / B < P * c + P := by
    rw [Nat.div_div_eq_div_mul]
    refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr (Nat.lt_of_succ_le (h₄.trans_eq ?_))
    ring
  obtain ⟨v, hv⟩ := exists_num (m := g.p) (a := t / A / B - P * c) (by omega)
  refine mem_biUnion.mpr ⟨v, mem_univ _, mem_biUnion.mpr ⟨u, mem_univ _, g.mem_col.mpr ⟨z, ?_⟩⟩⟩
  have h₈ : num v + 2 ^ g.p * c = t / A / B := by
    rw [hv]
    exact Nat.sub_add_cancel h₆
  rw [h₈, hu, hz]
  have e₁ := Nat.mod_add_div t A
  have e₂ := Nat.mod_add_div (t / A) B
  unfold site base D₀ L
  rw [← hA, ← hB]
  calc g.Q * (t % A + 1) + g.Q * A * B * (t / A / B) + g.Q * A * (t / A % B) =
        g.Q * (t % A + A * (t / A % B + B * (t / A / B)) + 1) := by ring
    _ = _ := by rw [e₂, e₁]

end Grid
end StatMech.Excess
