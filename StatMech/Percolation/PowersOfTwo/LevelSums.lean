module

public import StatMech.Percolation.PowersOfTwo.Levels

/-!
# Anchors of short and long blocks

The interval `{1, …, N}` with its grid of long blocks, short blocks and columns. Given bounds for
the probability that a point is defective and for the density of split pairs, most columns have an
anchor. So most short blocks have one, and most long blocks. All bounds are averages over the
columns or blocks in `{1, …, N}`.

* `sum_col_le`: the columns.
* `sum_block_le`: the short blocks.
* `sum_interval_le`: the long blocks.
* `exists_interval`: a long block that is neither the first nor the last.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
open StatMech.Network (openBonds)
namespace StatMech.Excess.Grid
open Anchors Columns Majority
open Renorm (Joined)
open CubeSplit (toggle)

variable (g : Grid) {K : ℕ → ℝ≥0} {u z w c x d : ℕ} {ω : Config 1} {δ s₁ s₂ A B b : ℝ}

/-! ### Translations of the grid -/

theorem site_toggle {v : Fin g.r → Bool} {i : Fin g.r} (h : v i = false) (z w : ℕ) :
    g.site (num (toggle v i)) z w = g.site (num v) z w + g.Q * 2 ^ (i : ℕ) := by
  rw [num_toggle h]
  unfold site base
  ring

theorem site_toggle' {v : Fin g.m → Bool} {i : Fin g.m} (h : v i = false) (u w : ℕ) :
    g.site u (num (toggle v i)) w = g.site u (num v) w + g.L * 2 ^ (i : ℕ) := by
  rw [num_toggle h]
  unfold site
  ring

theorem site_add (u z w a : ℕ) : g.site u z (w + a) = g.site u z w + g.D₀ * a := by
  unfold site base
  ring

/-- The sum over the long blocks and their short blocks is a sum over the short blocks. -/
theorem sum_parts_le {f : ℕ → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∑ c ∈ range g.G, ∑ v : Fin g.p → Bool, f (num v + 2 ^ g.p * c) ≤ ∑ w ∈ range g.W, f w := by
  let e (a : ℕ × (Fin g.p → Bool)) : ℕ := num a.2 + 2 ^ g.p * a.1
  have hinj : Set.InjOn e (range g.G ×ˢ univ : Finset (ℕ × (Fin g.p → Bool))) := fun a _ a' _ h ↦ by
    have h' : 2 ^ g.p * a.1 + (num a.2 + 1) = 2 ^ g.p * a'.1 + (num a'.2 + 1) := by
      change num a.2 + 2 ^ g.p * a.1 = num a'.2 + 2 ^ g.p * a'.1 at h
      omega
    obtain ⟨h₁, h₂⟩ := digits (Nat.succ_pos _) (num_lt a.2) (Nat.succ_pos _) (num_lt a'.2) h'
    exact Prod.ext h₂ (num_injective (Nat.succ_injective h₁))
  have h₀ : ∑ c ∈ range g.G, ∑ v : Fin g.p → Bool, f (num v + 2 ^ g.p * c) =
      ∑ a ∈ range g.G ×ˢ univ, f (e a) := by simp only [sum_product, e]
  rw [h₀, ← sum_image (f := f) hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ hf x
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  have h₁ := Nat.mul_le_mul_left (2 ^ g.p) (Nat.succ_le_of_lt (mem_range.mp (mem_product.mp ha).1))
  have h₂ := num_lt a.2
  rw [Nat.mul_succ] at h₁
  refine mem_range.mpr ?_
  unfold W
  change num a.2 + 2 ^ g.p * a.1 < _
  omega

/-- A sum over the edges of cubes. -/
theorem sum_edges_le {r W : ℕ} {F : ℕ → (Fin r → Bool) × Fin r → ℝ}
    {X : Fin r → ℕ → (Fin r → Bool) → ℝ} {E a S : ℝ} (ha : 0 < a)
    (h : ∀ w ∈ range W, ∀ e, F w e ≤ E + X e.2 w e.1 / a)
    (hX : ∀ i, ∑ w ∈ range W, ∑ v, X i w v ≤ S) :
    ∑ w ∈ range W, ∑ e, F w e ≤ W * 2 ^ r * (r * E) + r * S / a := by
  calc ∑ w ∈ range W, ∑ e, F w e
      ≤ ∑ w ∈ range W, ∑ e : (Fin r → Bool) × Fin r, (E + X e.2 w e.1 / a) :=
        sum_le_sum fun w hw ↦ sum_le_sum fun e _ ↦ h w hw e
    _ = W * 2 ^ r * (r * E) + (∑ i, ∑ w ∈ range W, ∑ v, X i w v) / a := by
        rw [sum_comm (s := univ) (t := range W), sum_div]
        simp only [sum_add_distrib, Fintype.sum_prod_type, sum_const, card_univ, card_range,
          Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        congr 1
        · ring
        · refine sum_congr rfl fun w _ ↦ ?_
          rw [sum_comm, sum_div]
          exact sum_congr rfl fun i _ ↦ (sum_div _ _ _).symm
    _ ≤ W * 2 ^ r * (r * E) + (∑ _i : Fin r, S) / a := by
        gcongr with i
        exact hX i
    _ = _ := by simp

/-! ### Columns -/

theorem card_cube (r : ℕ) : (#(univ : Finset (Fin r → Bool)) : ℝ) = 2 ^ r := by simp

/-- **Most columns have an anchor.** -/
theorem sum_col_le {p₀ : ℝ} (hp₀ : 0 < p₀) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (g : Grid) {K : ℕ → ℝ≥0} {D₁ s₁ : ℝ}, p₀ ≤ g.rich K →
      (∀ x : ℕ, (lineLaw K).real (Defective g.R g.n g.M x) ≤ D₁) →
      (∀ i < g.m, splitDensity K g.N g.R g.n g.M (g.L * 2 ^ i) ≤ s₁) →
      ∑ w ∈ range g.W, ∑ u, (lineLaw K).real
          (Good g.N g.R g.n g.M (g.col u w) (C * 2 ^ g.m / g.m))ᶜ ≤
        g.W * 2 ^ g.r * (C * Real.exp (-(c * g.m)) + g.m ^ 4 * D₁ + 2 * g.m ^ 5 * g.Q * s₁) := by
  obtain ⟨c, C, hc, hC, h⟩ := real_column_not_good_le hp₀
  refine ⟨c, C, hc, hC, fun g {K D₁ s₁} hp hD hs ↦ ?_⟩
  set E := C * Real.exp (-(c * g.m)) with hE
  have h₁ (w : ℕ) (hw : w ∈ range g.W) (u : Fin g.r → Bool) : (lineLaw K).real
      (Good g.N g.R g.n g.M (g.col u w) (C * 2 ^ g.m / g.m))ᶜ ≤ E + g.m ^ 4 / 2 ^ g.m *
        (2 ^ g.m * D₁ + ∑ i : Fin g.m, 2 * ∑ z : Fin g.m → Bool,
          g.cut K (g.L * 2 ^ (i : ℕ)) (g.site (num u) (num z) w)) := by
    have hN (z : Fin g.m → Bool) := g.site_le (num_lt u) (num_lt z) (mem_range.mp hw)
    have hb : 1 ≤ g.base (num u) w := by
      have := g.site_pos (num u) 0 w
      simpa [site] using this
    refine (h hp g.hm g.two_le_L g.hR hb hN).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    rw [sum_add_distrib, sum_comm]
    refine add_le_add ((sum_le_sum fun z _ ↦ hD _).trans_eq ?_) (sum_le_sum fun i _ ↦ ?_)
    · rw [sum_const, nsmul_eq_mul, card_cube]
    · rw [sum_real_cut]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ ?_) zero_le_two
      split_ifs with hz
      · have hle := g.site_le (num_lt u) (num_lt (toggle z i)) (mem_range.mp hw)
        rw [g.site_toggle' hz] at hle
        rw [cut, ite_eq_left hle]
        rfl
      · exact g.cut_nonneg _ _ _
  refine (sum_le_sum fun w hw ↦ sum_le_sum fun u _ ↦ h₁ w hw u).trans ?_
  have h₂ : ∑ w ∈ range g.W, ∑ u : Fin g.r → Bool, ∑ i : Fin g.m, 2 * ∑ z : Fin g.m → Bool,
      g.cut K (g.L * 2 ^ (i : ℕ)) (g.site (num u) (num z) w) ≤ 2 * (g.m * (g.N * s₁)) := by
    have h₃ : ∑ w ∈ range g.W, ∑ u : Fin g.r → Bool, ∑ i : Fin g.m, 2 * ∑ z : Fin g.m → Bool,
        g.cut K (g.L * 2 ^ (i : ℕ)) (g.site (num u) (num z) w) =
          2 * ∑ i : Fin g.m, ∑ w ∈ range g.W, ∑ u : Fin g.r → Bool, ∑ z : Fin g.m → Bool,
            g.cut K (g.L * 2 ^ (i : ℕ)) (g.site (num u) (num z) w) := by
      rw [sum_comm (s := univ) (t := range g.W), mul_sum]
      refine sum_congr rfl fun w _ ↦ ?_
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
    rw [h₃]
    have h₅ (i : Fin g.m) := (g.sum_cut_le K (g.L * 2 ^ (i : ℕ))).trans
      (mul_le_mul_of_nonneg_left (hs i i.2) (Nat.cast_nonneg _))
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ ↦ h₅ i).trans_eq ?_) zero_le_two
    simp
  have h₄ : ∑ w ∈ range g.W, ∑ u : Fin g.r → Bool, (E + g.m ^ 4 / 2 ^ g.m *
      (2 ^ g.m * D₁ + ∑ i : Fin g.m, 2 * ∑ z : Fin g.m → Bool,
        g.cut K (g.L * 2 ^ (i : ℕ)) (g.site (num u) (num z) w))) =
      g.W * 2 ^ g.r * (E + g.m ^ 4 / 2 ^ g.m * (2 ^ g.m * D₁)) + g.m ^ 4 / 2 ^ g.m *
        ∑ w ∈ range g.W, ∑ u : Fin g.r → Bool, ∑ i : Fin g.m, 2 * ∑ z : Fin g.m → Bool,
          g.cut K (g.L * 2 ^ (i : ℕ)) (g.site (num u) (num z) w) := by
    simp only [mul_add, sum_add_distrib, sum_const, card_range, card_cube, nsmul_eq_mul, mul_sum]
    ring
  rw [h₄]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) _).trans_eq ?_
  rw [N_cast]
  field_simp

/-! ### Rich pairs in a short block -/

/-- At least `ϑ² 2^(r + m) / 16` points of a short block belong to a rich pair at a long distance,
except with probability `2 exp (-ϑ² 2^m / 8)`. -/
theorem real_few_block_pairs_le (hϑ : 0 < g.rich K) (hd : 2 ^ g.m * g.L ≤ d) (w : ℕ) :
    (lineLaw K).real {ω | (#(pairs g.R g.n (g.block w) d ω) : ℝ) ≤
        g.rich K ^ 2 / 16 * (2 ^ g.r * 2 ^ g.m)} ≤
      2 * Real.exp (-(g.rich K ^ 2 / 8 * 2 ^ g.m)) := by
  set a := g.rich K ^ 2 / 8 * 2 ^ g.m with ha
  have ha₀ : 0 < a := by positivity
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin g.r → Bool) → Set (Config 1), ∀ u, Y u =
      {ω | (#(pairs g.R g.n (g.col u w) d ω) : ℝ) ≤ a} := ⟨_, fun _ ↦ rfl⟩
  have h₁ := real_many_le (lineLaw K) univ Y (a := 2 ^ g.r / 2) (by positivity)
  have h₂ : (∑ u, (lineLaw K).real (Y u)) / (2 ^ g.r / 2) ≤ 2 * Real.exp (-a) := by
    rw [div_le_iff₀ (by positivity)]
    refine (sum_le_sum fun u _ ↦ ?_).trans_eq (b := ∑ _u : Fin g.r → Bool, Real.exp (-a)) ?_
    · rw [hY]
      exact real_few_pairs_le K g.hR g.two_le_L (.inr hd) (by have := g.hm; omega) _ _
    · rw [sum_const, nsmul_eq_mul, card_cube]
      ring
  refine (measureReal_mono fun ω hω ↦ ?_).trans (h₁.trans h₂)
  have hω : (#(pairs g.R g.n (g.block w) d ω) : ℝ) ≤ g.rich K ^ 2 / 16 * (2 ^ g.r * 2 ^ g.m) := hω
  by_contra hno
  have hno : (#{u | ω ∈ Y u} : ℝ) < 2 ^ g.r / 2 := not_le.mp hno
  have hsub : (univ.biUnion fun u ↦ pairs g.R g.n (g.col u w) d ω) ⊆
      pairs g.R g.n (g.block w) d ω := fun x hx ↦ by
    obtain ⟨u, hu, hx⟩ := mem_biUnion.mp hx
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨u, hu, hx⟩, hx'⟩
  have hcard : ∑ u, (#(pairs g.R g.n (g.col u w) d ω) : ℝ) ≤
      #(pairs g.R g.n (g.block w) d ω) := by
    have hdis (u : Fin g.r → Bool) (_ : u ∈ univ) (u' : Fin g.r → Bool) (_ : u' ∈ univ)
        (h : u ≠ u') : Disjoint (pairs g.R g.n (g.col u w) d ω) (pairs g.R g.n (g.col u' w) d ω) :=
      (g.col_disjoint h).mono (filter_subset _ _) (filter_subset _ _)
    have := card_le_card hsub
    rw [card_biUnion hdis] at this
    exact_mod_cast this
  have hlow : ∑ u, (if ω ∈ Y u then 0 else a) ≤ ∑ u, (#(pairs g.R g.n (g.col u w) d ω) : ℝ) :=
    sum_le_sum fun u _ ↦ by
      split_ifs with h
      · positivity
      · rw [hY] at h
        exact (not_le.mp h).le
  have hcount : ∑ u, (if ω ∈ Y u then 0 else a) = (2 ^ g.r - #{u | ω ∈ Y u}) * a := by
    have h₃ (u : Fin g.r → Bool) : (if ω ∈ Y u then 0 else a) = a - if ω ∈ Y u then a else 0 := by
      split_ifs <;> simp
    simp only [h₃]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_cube, ← sum_filter, sum_const,
      nsmul_eq_mul, sub_mul]
  have h₅ : (2 ^ g.r / 2 : ℝ) * a < (2 ^ g.r - #{u | ω ∈ Y u}) * a :=
    mul_lt_mul_of_pos_right (by linarith) ha₀
  have h₆ : g.rich K ^ 2 / 16 * (2 ^ g.r * 2 ^ g.m) = 2 ^ g.r / 2 * a := by
    rw [ha]
    ring
  linarith

/-! ### Short blocks -/

theorem good_mono {N R n M : ℕ} {S : Finset ℕ} {b b' : ℝ} (h : b ≤ b') :
    Good N R n M S b ⊆ Good N R n M S b' := fun _ ⟨t, h₁, h₂, h₃⟩ ↦ ⟨t, h₁, h₂, h₃.trans h⟩

theorem one_le_of_mem_block (hx : x ∈ g.block w) : 1 ≤ x := by
  obtain ⟨u, -, hx⟩ := mem_biUnion.mp hx
  obtain ⟨z, rfl⟩ := g.mem_col.mp hx
  exact g.site_pos _ _ _

/-- **Most short blocks have an anchor.** -/
theorem sum_block_le (hϑ : 0 < g.rich K) (hδ : 0 < δ) (hδ' : 4 * δ < 1) (hb : 0 ≤ b)
    (hb₁ : b ≤ δ * 2 ^ g.m) (hb₂ : 2 * b ≤ g.rich K ^ 2 / 16 * 2 ^ g.m)
    (hs : ∀ i < g.r, splitDensity K g.N g.R g.n g.M (g.Q * 2 ^ i) ≤ s₁)
    (hA : ∑ w ∈ range g.W, ∑ u, (lineLaw K).real (Good g.N g.R g.n g.M (g.col u w) b)ᶜ ≤
      g.W * 2 ^ g.r * A) :
    ∑ w ∈ range g.W, (lineLaw K).real
        (Good g.N g.R g.n g.M (g.block w) (3 * δ * (2 ^ g.r * 2 ^ g.m)))ᶜ ≤
      g.W * (4 * √g.r / δ * (A + g.r * (Real.exp (-(g.rich K ^ 2 / 8 * 2 ^ g.m)) +
        16 * g.Q * s₁ / g.rich K ^ 2))) := by
  set a := g.rich K ^ 2 / 16 * 2 ^ g.m with ha
  have ha₀ : 0 < a := by positivity
  set E := Real.exp (-(g.rich K ^ 2 / 8 * 2 ^ g.m)) with hE
  let F (w : ℕ) (e : (Fin g.r → Bool) × Fin g.r) : ℝ := if e.1 e.2 = false then
    (lineLaw K).real {ω | (#(pairs g.R g.n (g.col e.1 w) (g.Q * 2 ^ (e.2 : ℕ)) ω) : ℝ) ≤
      2 * b + a} + (∑ x ∈ g.col e.1 w, (lineLaw K).real
        (Split g.N g.R g.n g.M (g.Q * 2 ^ (e.2 : ℕ)) x)) / a else 0
  have h₁ (w : ℕ) : (lineLaw K).real
      (Good g.N g.R g.n g.M (g.block w) (3 * δ * (2 ^ g.r * 2 ^ g.m)))ᶜ ≤
        4 * √g.r / (δ * 2 ^ g.r) * (∑ u, (lineLaw K).real
          (Good g.N g.R g.n g.M (g.col u w) b)ᶜ + ∑ e, F w e) := by
    refine (measureReal_mono (Set.compl_subset_compl.mpr (good_mono ?_))).trans
      (real_not_good_le K (by have := g.hr; omega) hδ hδ' (S := fun u ↦ g.col u w)
        (d := fun i ↦ g.Q * 2 ^ (i : ℕ)) (T := g.block w) (σ := 2 ^ g.m) (fun u x hx ↦ ?_)
        (fun u i hi x hx ↦ ?_) Subset.rfl (fun u ↦ card_column_le _ _ _) hb ha₀)
    · have := mul_le_mul_of_nonneg_left hb₁ (by positivity : (0 : ℝ) ≤ 2 ^ g.r)
      linarith
    · obtain ⟨z, rfl⟩ := g.mem_col.mp hx
      exact g.site_pos _ _ _
    · obtain ⟨z, rfl⟩ := g.mem_col.mp hx
      exact g.mem_col.mpr ⟨z, g.site_toggle hi _ _⟩
  have h₂ : ∑ w ∈ range g.W, ∑ e, F w e ≤ g.W * 2 ^ g.r * (g.r * E) + g.r * (g.N * s₁) / a := by
    refine sum_edges_le (X := fun i w u ↦ ∑ z : Fin g.m → Bool,
      g.cut K (g.Q * 2 ^ (i : ℕ)) (g.site (num u) (num z) w)) ha₀ (fun w hw e ↦ ?_)
      fun i ↦ (g.sum_cut_le K _).trans (mul_le_mul_of_nonneg_left (hs i i.2) (Nat.cast_nonneg _))
    have h₀ : 0 ≤ ∑ z : Fin g.m → Bool,
        g.cut K (g.Q * 2 ^ (e.2 : ℕ)) (g.site (num e.1) (num z) w) :=
      sum_nonneg fun z _ ↦ g.cut_nonneg _ _ _
    by_cases he : e.1 e.2 = false
    swap
    · simp only [F, ite_eq_right he]
      positivity
    simp only [F, ite_eq_left he]
    refine add_le_add ((measureReal_mono fun ω hω ↦ ?_).trans (real_few_pairs_le K g.hR g.two_le_L
      (d := g.Q * 2 ^ (e.2 : ℕ)) (.inl ?_) (by have := g.hm; omega) (g.base (num e.1) w) g.n))
      (div_le_div_of_nonneg_right ?_ ha₀.le)
    · refine le_trans (show (#_ : ℝ) ≤ _ from hω) ?_
      change _ ≤ g.rich K ^ 2 / 8 * 2 ^ g.m
      linarith
    · have := Nat.mul_le_mul_left g.Q (Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt e.2.2))
      rw [pow_succ] at this
      change _ ≤ g.Q * 2 ^ g.r
      linarith
    · rw [sum_col]
      refine sum_le_sum fun z _ ↦ ?_
      have hle := g.site_le (num_lt (toggle e.1 e.2)) (num_lt z) (mem_range.mp hw)
      rw [g.site_toggle he] at hle
      rw [cut, ite_eq_left hle]
  have hW : (0 : ℝ) < g.W := Nat.cast_pos.mpr g.W_pos
  calc _ ≤ ∑ w ∈ range g.W, 4 * √g.r / (δ * 2 ^ g.r) * (∑ u, (lineLaw K).real
          (Good g.N g.R g.n g.M (g.col u w) b)ᶜ + ∑ e, F w e) := sum_le_sum fun w _ ↦ h₁ w
    _ ≤ 4 * √g.r / (δ * 2 ^ g.r) * (g.W * 2 ^ g.r * A +
          (g.W * 2 ^ g.r * (g.r * E) + g.r * (g.N * s₁) / a)) := by
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add hA h₂) (by positivity)
    _ = _ := by
        rw [N_cast, ha]
        field_simp

/-! ### Long blocks -/

/-- **Most long blocks have an anchor.** -/
theorem sum_interval_le (hϑ : 0 < g.rich K) (hδ : 0 < δ) (hδ' : 4 * δ < 1)
    (hδ₂ : 192 * δ ≤ g.rich K ^ 2)
    (hs : ∀ i < g.p, splitDensity K g.N g.R g.n g.M (g.D₀ * 2 ^ i) ≤ s₂)
    (hB : ∑ w ∈ range g.W, (lineLaw K).real
      (Good g.N g.R g.n g.M (g.block w) (3 * δ * (2 ^ g.r * 2 ^ g.m)))ᶜ ≤ g.W * B) :
    ∑ c ∈ range g.G, (lineLaw K).real
        (Good g.N g.R g.n g.M (g.interval c) (5 * δ * (2 ^ g.r * 2 ^ g.m * 2 ^ g.p)))ᶜ ≤
      g.G * (4 * √g.p / δ * (B + g.p * (2 * Real.exp (-(g.rich K ^ 2 / 8 * 2 ^ g.m)) +
        32 * g.Q * s₂ / g.rich K ^ 2))) := by
  set T : ℝ := 2 ^ g.r * 2 ^ g.m with hT
  have hT₀ : 0 < T := by positivity
  set a := g.rich K ^ 2 / 32 * T with ha
  have ha₀ : 0 < a := by positivity
  set E := Real.exp (-(g.rich K ^ 2 / 8 * 2 ^ g.m)) with hE
  let w (v : Fin g.p → Bool) (c : ℕ) : ℕ := num v + 2 ^ g.p * c
  have hw {v : Fin g.p → Bool} {c : ℕ} (hc : c ∈ range g.G) : w v c < g.W := by
    have h₁ := Nat.mul_le_mul_left (2 ^ g.p) (Nat.succ_le_of_lt (mem_range.mp hc))
    have h₂ := num_lt v
    rw [Nat.mul_succ] at h₁
    change num v + 2 ^ g.p * c < 2 ^ g.p * g.G
    omega
  have hw' {v : Fin g.p → Bool} {i : Fin g.p} (hi : v i = false) (c : ℕ) :
      w (toggle v i) c = w v c + 2 ^ (i : ℕ) := by
    simp only [w, num_toggle hi]
    ring
  let F (c : ℕ) (e : (Fin g.p → Bool) × Fin g.p) : ℝ := if e.1 e.2 = false then
    (lineLaw K).real {ω | (#(pairs g.R g.n (g.block (w e.1 c)) (g.D₀ * 2 ^ (e.2 : ℕ)) ω) : ℝ) ≤
      2 * (3 * δ * T) + a} + (∑ x ∈ g.block (w e.1 c), (lineLaw K).real
        (Split g.N g.R g.n g.M (g.D₀ * 2 ^ (e.2 : ℕ)) x)) / a else 0
  have h₁ (c : ℕ) : (lineLaw K).real
      (Good g.N g.R g.n g.M (g.interval c) (5 * δ * (T * 2 ^ g.p)))ᶜ ≤
        4 * √g.p / (δ * 2 ^ g.p) * (∑ v, (lineLaw K).real
          (Good g.N g.R g.n g.M (g.block (w v c)) (3 * δ * T))ᶜ + ∑ e, F c e) := by
    refine (measureReal_mono (Set.compl_subset_compl.mpr (good_mono (le_of_eq ?_)))).trans
      (real_not_good_le K (by have := g.hp; omega) hδ hδ' (S := fun v ↦ g.block (w v c))
        (d := fun i ↦ g.D₀ * 2 ^ (i : ℕ)) (T := g.interval c) (σ := T)
        (fun v x hx ↦ g.one_le_of_mem_block hx) (fun v i hi x hx ↦ ?_) (g.interval_subset c)
        (fun v ↦ g.card_block_le _) (by positivity) ha₀)
    · ring
    · obtain ⟨u, hu, hx⟩ := mem_biUnion.mp hx
      obtain ⟨z, rfl⟩ := g.mem_col.mp hx
      refine mem_biUnion.mpr ⟨u, hu, g.mem_col.mpr ⟨z, ?_⟩⟩
      rw [hw' hi, site_add]
  have h₂ : ∑ c ∈ range g.G, ∑ e, F c e ≤
      g.G * 2 ^ g.p * (g.p * (2 * E)) + g.p * (g.N * s₂) / a := by
    refine sum_edges_le (X := fun i c v ↦ ∑ u : Fin g.r → Bool, ∑ z : Fin g.m → Bool,
      g.cut K (g.D₀ * 2 ^ (i : ℕ)) (g.site (num u) (num z) (w v c))) ha₀ (fun c hc e ↦ ?_)
      fun i ↦ ((g.sum_parts_le fun w ↦ sum_nonneg fun u _ ↦ sum_nonneg fun z _ ↦
        g.cut_nonneg K (g.D₀ * 2 ^ (i : ℕ)) (g.site (num u) (num z) w)).trans
          (g.sum_cut_le K _)).trans (mul_le_mul_of_nonneg_left (hs i i.2) (Nat.cast_nonneg _))
    have h₀ : 0 ≤ ∑ u : Fin g.r → Bool, ∑ z : Fin g.m → Bool,
        g.cut K (g.D₀ * 2 ^ (e.2 : ℕ)) (g.site (num u) (num z) (w e.1 c)) :=
      sum_nonneg fun u _ ↦ sum_nonneg fun z _ ↦ g.cut_nonneg _ _ _
    by_cases he : e.1 e.2 = false
    swap
    · simp only [F, ite_eq_right he]
      positivity
    simp only [F, ite_eq_left he]
    refine add_le_add ((measureReal_mono fun ω hω ↦ ?_).trans (g.real_few_block_pairs_le hϑ
      (d := g.D₀ * 2 ^ (e.2 : ℕ)) ?_ (w e.1 c))) (div_le_div_of_nonneg_right ?_ ha₀.le)
    · refine le_trans (show (#_ : ℝ) ≤ _ from hω) ?_
      have := mul_le_mul_of_nonneg_right hδ₂ hT₀.le
      change _ ≤ g.rich K ^ 2 / 16 * T
      linarith
    · rw [mul_comm (2 ^ g.m)]
      exact Nat.le_mul_of_pos_right g.D₀ (by positivity)
    · rw [sum_block]
      refine sum_le_sum fun u _ ↦ sum_le_sum fun z _ ↦ ?_
      have hle := g.site_le (num_lt u) (num_lt z) (hw (v := toggle e.1 e.2) hc)
      rw [hw' he, site_add] at hle
      rw [cut, ite_eq_left hle]
  have h₃ := (g.sum_parts_le fun w ↦ measureReal_nonneg (μ := lineLaw K)
    (s := (Good g.N g.R g.n g.M (g.block w) (3 * δ * T))ᶜ)).trans hB
  have hG : (0 : ℝ) < g.G := Nat.cast_pos.mpr (by have := g.hG; omega)
  calc _ ≤ ∑ c ∈ range g.G, 4 * √g.p / (δ * 2 ^ g.p) * (∑ v, (lineLaw K).real
          (Good g.N g.R g.n g.M (g.block (w v c)) (3 * δ * T))ᶜ + ∑ e, F c e) :=
        sum_le_sum fun c _ ↦ h₁ c
    _ ≤ 4 * √g.p / (δ * 2 ^ g.p) * (g.W * B +
          (g.G * 2 ^ g.p * (g.p * (2 * E)) + g.p * (g.N * s₂) / a)) := by
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add h₃ h₂) (by positivity)
    _ = _ := by
        have hW : (g.W : ℝ) = 2 ^ g.p * g.G := by simp [W]
        rw [N_cast, ha, hW, hT]
        field_simp

/-- **A long block with an anchor.** There is a long block, neither the first nor the last, in which
some cluster of `{1, …, N}` contains all but few of the rich multiples of `Q`. -/
theorem exists_interval {η b : ℝ} (h : ∑ c ∈ range g.G, (lineLaw K).real
      (Good g.N g.R g.n g.M (g.interval c) b)ᶜ ≤ g.G * η) :
    ∃ c, 1 ≤ c ∧ c + 2 ≤ g.G ∧ 1 - 2 * η ≤ (lineLaw K).real {ω | ∃ t : Fin g.N,
      (#(missed g.N g.Q g.R g.n (g.D * c) g.D ω t) : ℝ) ≤ b} := by
  have hG := g.hG
  obtain ⟨c, hc, hle⟩ : ∃ c ∈ Ico 1 (g.G - 1), (lineLaw K).real
      (Good g.N g.R g.n g.M (g.interval c) b)ᶜ ≤ 2 * η := by
    by_contra! hno
    have hne : (Ico 1 (g.G - 1)).Nonempty := ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have h₁ := sum_lt_sum_of_nonempty hne hno
    have h₂ : ∑ c ∈ Ico 1 (g.G - 1), (lineLaw K).real
        (Good g.N g.R g.n g.M (g.interval c) b)ᶜ ≤ g.G * η :=
      (sum_le_sum_of_subset_of_nonneg (fun c hc ↦ mem_range.mpr (by
        have := mem_Ico.mp hc; omega)) fun _ _ _ ↦ measureReal_nonneg).trans h
    have hη : 0 ≤ η := by
      have h₃ : 0 ≤ (g.G : ℝ) * η := (sum_nonneg fun _ _ ↦ measureReal_nonneg).trans h
      exact nonneg_of_mul_nonneg_right h₃ (Nat.cast_pos.mpr (by omega))
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at h₁
    have h₄ : (g.G : ℝ) ≤ (g.G - 1 - 1 : ℕ) * 2 := by
      exact_mod_cast (by omega : g.G ≤ (g.G - 1 - 1) * 2)
    have := mul_le_mul_of_nonneg_right h₄ hη
    linarith
  have hc := mem_Ico.mp hc
  refine ⟨c, hc.1, by omega, ?_⟩
  have h₁ : (1 : ℝ) ≤ (lineLaw K).real (Good g.N g.R g.n g.M (g.interval c) b) +
      (lineLaw K).real (Good g.N g.R g.n g.M (g.interval c) b)ᶜ := by
    refine le_trans ?_ (measureReal_union_le _ _)
    rw [Set.union_compl_self, probReal_univ]
  refine le_trans (by linarith) (measureReal_mono fun ω hω ↦ ?_)
  obtain ⟨t, ht, -, hb⟩ := hω
  refine ⟨⟨t, ht⟩, le_trans (Nat.cast_le.mpr ?_) hb⟩
  refine card_le_card_of_injOn (fun i : Fin g.N ↦ (i : ℕ) + 1) (fun i hi ↦ ?_)
    fun i _ j _ h ↦ Fin.ext (Nat.succ_injective h)
  obtain ⟨-, h₂, h₃, h₄, h₅, h₆⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨Nat.lt_succ_of_le h₂, Nat.succ_le_of_lt h₃⟩, h₄⟩, ?_, ?_⟩
  · push_cast
    exact h₅
  · rintro ⟨h₇, h₈, hl⟩
    exact h₆ hl

end StatMech.Excess.Grid
