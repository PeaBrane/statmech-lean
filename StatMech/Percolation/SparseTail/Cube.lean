module

public import StatMech.Percolation.SparseTail.Fibres

/-!
# One cluster in a sparse cube

The points `(u, z)` of the cube `{0, 1}^k × {0, 1}^m` are mapped to
`y + 1 + ∑ i, u i * F i + ∑ j, z j * E j`. Here `F i` is much smaller than `E 0`, or it is one of
the `E j`. For fixed `u` the points form a fibre. Each fibre has an anchor with high probability. If
the anchors of two neighbouring fibres lie in different clusters, then there are many split pairs. A
set of fibres and its complement have many neighbours, by Harper's inequality. So one cluster
contains almost all rich points of the cube, if the mean numbers of defective points and of split
pairs are small. The position `y` is chosen such that the number of split pairs is not much larger
than its average.

* `SparseCube.Shape`: the assumptions on the steps.
* `SparseCube.real_not_captured_le`: the cube at a given position.
* `SparseCube.exists_position`: the choice of the position.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
namespace StatMech.Excess.SparseCube
open Anchors Digits Fibres Majority
open Renorm (Joined local_rich)
open CubeSplit (toggle)

variable {K : ℕ → ℝ≥0} {N R n M m k y d : ℕ} {E : ℕ → ℕ} {F : Fin k → ℕ} {ω : Config 1}
  {δ β ρ : ℝ}

/-- The assumptions on the steps, the window and the length of the interval. -/
structure Shape (N R m k : ℕ) (E : ℕ → ℕ) (F : Fin k → ℕ) : Prop where
  m_pos : 1 ≤ m
  k_pos : 0 < k
  growth : ∀ j < m, 3 * E j ≤ E (j + 1)
  window : 8 * R < E 0
  steps : ∀ i, 4 * F i ≤ E 0 ∨ ∃ j < m, F i = E j
  total : ∀ (u : Fin k → Bool) (z : Fin m → Bool), 4 * (lift F u + offset E z) ≤ N

/-- The point of the cube, counted from `0`. -/
def place (F : Fin k → ℕ) (E : ℕ → ℕ) (y : ℕ) (c : (Fin k → Bool) × (Fin m → Bool)) : ℕ :=
  y + lift F c.1 + offset E c.2

/-- The fibre of `u`. -/
def slice (F : Fin k → ℕ) (E : ℕ → ℕ) (m y : ℕ) (u : Fin k → Bool) : Finset ℕ :=
  fibre E m (y + 1 + lift F u)

/-- The interval `{1, …, N}` with `y + 1` in its second quarter. -/
def Middle (N y : ℕ) : Prop := N < 4 * (y + 1) ∧ 2 * (y + 1) ≤ N

theorem Shape.window_le (h : Shape N R m k E F) : 32 * R < N := by
  have h₁ := h.total (fun _ ↦ false) fun j ↦ decide ((j : ℕ) = 0)
  have h₂ : offset E (fun j : Fin m ↦ decide ((j : ℕ) = 0)) = E 0 := by
    rw [offset, lift, sum_eq_single (⟨0, h.m_pos⟩ : Fin m)]
    · simp
    · intro j _ hj
      have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [this]
    · simp
  have h₃ := h.window
  rw [h₂] at h₁
  omega

theorem Shape.place_le (h : Shape N R m k E F) (hy : Middle N y)
    (c : (Fin k → Bool) × (Fin m → Bool)) :
    y ≤ place F E y c ∧ 4 * (place F E y c + 1) ≤ 3 * N := by
  have := h.total c.1 c.2
  obtain ⟨h₁, h₂⟩ := hy
  unfold place
  omega

/-- Some cluster of `{1, …, N}` contains all but `b` of the rich points of the cube. -/
def Captured (N R n m : ℕ) (F : Fin k → ℕ) (E : ℕ → ℕ) (y : ℕ) (b : ℝ) : Set (Config 1) :=
  {ω | ∃ t, (#{c : (Fin k → Bool) × (Fin m → Bool) | ω ∈ Rich R n ((place F E y c : ℤ) + 1) ∧
    ¬Joined N ω t (place F E y c)} : ℝ) ≤ b}

theorem mem_slice (u : Fin k → Bool) (z : Fin m → Bool) :
    place F E y (u, z) + 1 ∈ slice F E m y u :=
  mem_fibre.mpr ⟨z, by simp only [place]; omega⟩

/-- The rich points of one fibre outside the cluster of its anchor. -/
theorem card_left_le (h : Shape N R m k E F) {t : ℕ} {u : Fin k → Bool} {b : ℝ}
    (hu : ω ∈ Good N R n M (slice F E m y u) b)
    (ht : Joined N ω t (anchor N R n M (slice F E m y u) b ω)) :
    (#{z : Fin m → Bool | ω ∈ Rich R n ((place F E y (u, z) : ℤ) + 1) ∧
      ¬Joined N ω t (place F E y (u, z))} : ℝ) ≤ b := by
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun z : Fin m → Bool ↦ place F E y (u, z) + 1) (fun z hz ↦ ?_) fun z _ z' _ hzz ↦ ?_))
    (main_anchor hu).2.2
  · obtain ⟨h₁, h₂⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_slice u z, by push_cast; exact h₁, fun hj ↦ h₂ ?_⟩
    rw [Nat.add_sub_cancel] at hj
    exact ht.trans hj
  · have h₀ : 0 < E 0 := (Nat.zero_le _).trans_lt h.window
    refine offset_injective (w := y + lift F u + 1) h.growth h₀ ?_
    simp only [place] at hzz ⊢
    omega

/-- Two neighbouring fibres whose anchors lie in different clusters. -/
theorem real_neighbours_le (h : Shape N R m k E F)
    (hδ₁ : 32 * δ ≤ (lineLaw K).real (Rich R n 0) ^ 2) (hϑ : 0 < (lineLaw K).real (Rich R n 0))
    {u : Fin k → Bool} {i : Fin k} (hi : u i = false) :
    (lineLaw K).real {ω | ω ∈ Good N R n M (slice F E m y u) (δ * 2 ^ m) ∧
        ω ∈ Good N R n M (slice F E m y (toggle u i)) (δ * 2 ^ m) ∧
        ¬Joined N ω (anchor N R n M (slice F E m y u) (δ * 2 ^ m) ω)
          (anchor N R n M (slice F E m y (toggle u i)) (δ * 2 ^ m) ω)} ≤
      Real.exp (-((lineLaw K).real (Rich R n 0) ^ 2 / 8 * 2 ^ m)) +
        (∑ x ∈ slice F E m y u, (lineLaw K).real (Split N R n M (F i) x)) /
          ((lineLaw K).real (Rich R n 0) ^ 2 / 16 * 2 ^ m) := by
  set ϑ := (lineLaw K).real (Rich R n 0)
  refine (real_unrelated_le K (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (by positivity : 0 < ϑ ^ 2 / 16 * 2 ^ m)).trans (add_le_add_left ((measureReal_mono
      fun ω hω ↦ ?_).trans (real_few_fibre_pairs_le K n (y + 1 + lift F u) h.m_pos h.growth
        h.window (h.steps i))) _)
  · obtain ⟨z, rfl⟩ := mem_fibre.mp hx
    omega
  · obtain ⟨z, rfl⟩ := mem_fibre.mp hx
    refine mem_fibre.mpr ⟨z, ?_⟩
    rw [lift_toggle hi]
    omega
  · have hω : (#(pairs R n (slice F E m y u) (F i) ω) : ℝ) ≤ _ := hω
    refine hω.trans ?_
    have := mul_le_mul_of_nonneg_right hδ₁ (by positivity : (0 : ℝ) ≤ 2 ^ m)
    linarith

/-- **The cube at a given position.** -/
theorem real_not_captured_le (K : ℕ → ℝ≥0) (h : Shape N R m k E F) (hδ : 0 < δ) (n M y : ℕ)
    (hδ₁ : 32 * δ ≤ (lineLaw K).real (Rich R n 0) ^ 2) :
    (lineLaw K).real (Captured N R n m F E y (3 * δ * (2 ^ k * 2 ^ m)))ᶜ ≤
      4 * √k / (δ * 2 ^ k) * (∑ u, (lineLaw K).real (Good N R n M (slice F E m y u) (δ * 2 ^ m))ᶜ +
        ∑ e : (Fin k → Bool) × Fin k,
          (Real.exp (-((lineLaw K).real (Rich R n 0) ^ 2 / 8 * 2 ^ m)) +
            (∑ x ∈ slice F E m y e.1, (lineLaw K).real (Split N R n M (F e.2) x)) /
              ((lineLaw K).real (Rich R n 0) ^ 2 / 16 * 2 ^ m))) := by
  set ϑ := (lineLaw K).real (Rich R n 0) with hϑdef
  have hϑ₁ : ϑ ^ 2 ≤ 1 := pow_le_one₀ measureReal_nonneg measureReal_le_one
  have hϑ : 0 < ϑ := by
    refine lt_of_le_of_ne measureReal_nonneg fun h₀ ↦ ?_
    rw [← h₀] at hδ₁
    linarith
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((real_no_majority_le (lineLaw K) h.k_pos
    (Good := fun u ↦ Good N R n M (slice F E m y u) (δ * 2 ^ m))
    (r := fun ω u u' ↦ Joined N ω (anchor N R n M (slice F E m y u) (δ * 2 ^ m) ω)
      (anchor N R n M (slice F E m y u') (δ * 2 ^ m) ω))
    (fun ω u hu ↦ .refl (main_anchor hu).1) (fun _ _ _ h ↦ h.symm) (fun _ _ _ _ h h' ↦ h.trans h')
    hδ (by linarith)).trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (sum_le_sum fun e _ ↦ ?_) _) (by positivity)))
  · rintro ⟨u, hu, hcard⟩
    refine hω ⟨anchor N R n M (slice F E m y u) (δ * 2 ^ m) ω, ?_⟩
    set t := anchor N R n M (slice F E m y u) (δ * 2 ^ m) ω with ht
    obtain ⟨P, hP⟩ : ∃ P : (Fin k → Bool) → Prop, ∀ u', P u' ↔
        (ω ∈ Good N R n M (slice F E m y u') (δ * 2 ^ m) ∧
          Joined N ω t (anchor N R n M (slice F E m y u') (δ * 2 ^ m) ω)) :=
      ⟨_, fun _ ↦ Iff.rfl⟩
    have hle (u' : Fin k → Bool) :
        (#{z : Fin m → Bool | ω ∈ Rich R n ((place F E y (u', z) : ℤ) + 1) ∧
          ¬Joined N ω t (place F E y (u', z))} : ℝ) ≤ δ * 2 ^ m + if ¬P u' then 2 ^ m else 0 := by
      by_cases hu' : P u'
      · rw [ite_eq_right (not_not.mpr hu'), add_zero]
        exact card_left_le h ((hP u').mp hu').1 ((hP u').mp hu').2
      · rw [ite_eq_left hu']
        refine le_trans (Nat.cast_le.mpr (card_le_univ _)) ?_
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        exact le_add_of_nonneg_left (by positivity)
    have hcard' : (#{u' | ¬P u'} : ℝ) ≤ 2 * (δ * 2 ^ k) := by
      refine le_of_eq_of_le (congrArg (fun S : Finset _ ↦ (#S : ℝ)) ?_) hcard
      ext u'
      simp only [mem_filter, mem_univ, true_and, hP, ht]
    have hsum : (#{c : (Fin k → Bool) × (Fin m → Bool) |
        ω ∈ Rich R n ((place F E y c : ℤ) + 1) ∧ ¬Joined N ω t (place F E y c)} : ℝ) =
        ∑ u', (#{z : Fin m → Bool | ω ∈ Rich R n ((place F E y (u', z) : ℤ) + 1) ∧
          ¬Joined N ω t (place F E y (u', z))} : ℝ) := by
      simp only [card_filter, Fintype.sum_prod_type]
      push_cast
      rfl
    rw [hsum]
    refine (sum_le_sum fun u' _ ↦ hle u').trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard' (by positivity : (0 : ℝ) ≤ 2 ^ m)
    push_cast
    linarith
  · by_cases he : e.1 e.2 = false
    · refine (measureReal_mono fun ω hω ↦ ?_).trans (real_neighbours_le h hδ₁ hϑ he)
      exact hω.2
    · have h₀ : {ω : Config 1 | e.1 e.2 = false ∧ ω ∈ Good N R n M (slice F E m y e.1) (δ * 2 ^ m) ∧
          ω ∈ Good N R n M (slice F E m y (toggle e.1 e.2)) (δ * 2 ^ m) ∧
          ¬Joined N ω (anchor N R n M (slice F E m y e.1) (δ * 2 ^ m) ω)
            (anchor N R n M (slice F E m y (toggle e.1 e.2)) (δ * 2 ^ m) ω)} = ∅ := by
        ext ω
        simp [he]
      rw [h₀, measureReal_empty]
      have : 0 ≤ ∑ x ∈ slice F E m y e.1, (lineLaw K).real (Split N R n M (F e.2) x) :=
        sum_nonneg fun _ _ ↦ measureReal_nonneg
      positivity

/-! ### The position -/

/-- The points in the middle half of the interval. -/
def core (N : ℕ) : Finset ℕ := {x ∈ range (N + 1) | N < 4 * x ∧ 4 * x ≤ 3 * N}

/-- The possible positions of the cube. -/
def positions (N : ℕ) : Finset ℕ := {y ∈ range N | Middle N y}

theorem le_card_positions (hN : 8 ≤ N) : (N : ℝ) / 8 ≤ #(positions N) := by
  have h : N ≤ 8 * #(positions N) := by
    have h₁ : Ico (N / 4) (N / 2) ⊆ positions N := fun y hy ↦ by
      obtain ⟨h₁, h₂⟩ := mem_Ico.mp hy
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩ <;> omega
    have h₂ := card_le_card h₁
    rw [Nat.card_Ico] at h₂
    omega
  have : (N : ℝ) ≤ 8 * #(positions N) := by exact_mod_cast h
  linarith

/-- The sum over the positions of a function of one point of the cube. -/
theorem sum_positions_le (h : Shape N R m k E F) {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (c : (Fin k → Bool) × (Fin m → Bool)) :
    ∑ y ∈ positions N, f (place F E y c + 1) ≤ ∑ x ∈ core N, f x := by
  rw [← sum_image (f := f) (g := fun y ↦ place F E y c + 1) fun y _ y' _ hyy ↦ by
    simp only [place] at hyy
    omega]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ hf x
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  have hy := (mem_filter.mp hy).2
  obtain ⟨h₁, h₂⟩ := h.place_le hy c
  have := hy.1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, h₂⟩

/-- The split pairs inside the fibres, summed over the positions. -/
theorem sum_cut_le (K : ℕ → ℝ≥0) (h : Shape N R m k E F) (n M : ℕ)
    (hE : ∀ j < m, ∑ x ∈ core N, (lineLaw K).real (Split N R n M (E j) x) ≤ N * β) :
    ∑ y ∈ positions N, ∑ u : Fin k → Bool, ∑ z : Fin m → Bool, ∑ i,
      (lineLaw K).real (Cut N R n M (y + 1 + lift F u) E z i) ≤
        2 * m * (2 ^ k * 2 ^ m) * (N * β) := by
  let g (i : Fin m) (x : ℕ) : ℝ := (lineLaw K).real (Split N R n M (E i) x)
  have hg (i : Fin m) (x : ℕ) : 0 ≤ g i x := measureReal_nonneg
  have h₁ (y : ℕ) : ∑ u : Fin k → Bool, ∑ z : Fin m → Bool, ∑ i,
      (lineLaw K).real (Cut N R n M (y + 1 + lift F u) E z i) ≤
        ∑ i, ∑ c : (Fin k → Bool) × (Fin m → Bool), 2 * g i (place F E y c + 1) := by
    rw [sum_comm (s := (univ : Finset (Fin m)))]
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun u _ ↦ ?_
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin m → Bool))) (t := (univ : Finset (Fin m)))]
    refine sum_le_sum fun i _ ↦ (sum_real_cut_le K i).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [g, place]
    rw [show y + lift F u + offset E z + 1 = y + 1 + lift F u + offset E z by omega]
  refine (sum_le_sum fun y _ ↦ h₁ y).trans ?_
  rw [sum_comm]
  have h₂ (i : Fin m) : ∑ y ∈ positions N, ∑ c : (Fin k → Bool) × (Fin m → Bool),
      2 * g i (place F E y c + 1) ≤ 2 ^ k * 2 ^ m * (2 * (N * β)) := by
    rw [sum_comm]
    refine (sum_le_sum fun c _ ↦ ?_).trans_eq (b := ∑ _c : (Fin k → Bool) × (Fin m → Bool),
      2 * (N * β)) (by simp [Fintype.card_prod])
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_positions_le h (hg i) c).trans (hE i i.2)) two_pos.le
  refine (sum_le_sum fun i _ ↦ h₂ i).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The split pairs between the fibres, summed over the positions. -/
theorem sum_slice_le (K : ℕ → ℝ≥0) (h : Shape N R m k E F) (n M : ℕ)
    (hF : ∀ i, ∑ x ∈ core N, (lineLaw K).real (Split N R n M (F i) x) ≤ N * β) :
    ∑ y ∈ positions N, ∑ e : (Fin k → Bool) × Fin k, ∑ x ∈ slice F E m y e.1,
      (lineLaw K).real (Split N R n M (F e.2) x) ≤ k * (2 ^ k * 2 ^ m) * (N * β) := by
  let g (i : Fin k) (x : ℕ) : ℝ := (lineLaw K).real (Split N R n M (F i) x)
  have hg (i : Fin k) (x : ℕ) : 0 ≤ g i x := measureReal_nonneg
  have h₁ (y : ℕ) : ∑ e : (Fin k → Bool) × Fin k, ∑ x ∈ slice F E m y e.1, g e.2 x =
      ∑ i, ∑ c : (Fin k → Bool) × (Fin m → Bool), g i (place F E y c + 1) := by
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [slice, sum_fibre h.growth ((Nat.zero_le _).trans_lt h.window)]
    refine sum_congr rfl fun z _ ↦ congrArg (g i) ?_
    simp only [place]
    omega
  rw [sum_congr rfl fun y _ ↦ h₁ y, sum_comm]
  have h₂ (i : Fin k) : ∑ y ∈ positions N, ∑ c : (Fin k → Bool) × (Fin m → Bool),
      g i (place F E y c + 1) ≤ 2 ^ k * 2 ^ m * (N * β) := by
    rw [sum_comm]
    refine (sum_le_sum fun c _ ↦ (sum_positions_le h (hg i) c).trans (hF i)).trans_eq ?_
    simp [Fintype.card_prod]
  refine (sum_le_sum fun i _ ↦ h₂ i).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The choice of the position.** Let `ρ` bound the probability of a defective point, `η` the
probability that random sites fail, and `N β` the mean number of split pairs for each step. For some
position one cluster contains almost all rich points of the cube, with high probability. -/
theorem exists_position (K : ℕ → ℝ≥0) (h : Shape N R m k E F) (hN : 8 ≤ N) (hδ : 0 < δ) (n M : ℕ)
    (hδ₁ : 32 * δ ≤ (lineLaw K).real (Rich R n 0) ^ 2) {τ η : ℝ} (hτ : 0 < τ)
    (hfib : ∀ y u, Middle N y → (lineLaw K).real (Good N R n M (slice F E m y u) (δ * 2 ^ m))ᶜ ≤
      η + m / (τ * 2 ^ m) * ∑ z : Fin m → Bool,
        (ρ + ∑ i, (lineLaw K).real (Cut N R n M (y + 1 + lift F u) E z i)))
    (hE : ∀ j < m, ∑ x ∈ core N, (lineLaw K).real (Split N R n M (E j) x) ≤ N * β)
    (hF : ∀ i, ∑ x ∈ core N, (lineLaw K).real (Split N R n M (F i) x) ≤ N * β) :
    ∃ y, Middle N y ∧ (lineLaw K).real (Captured N R n m F E y (3 * δ * (2 ^ k * 2 ^ m)))ᶜ ≤
      4 * √k / δ * (η + m / τ * (ρ + 32 * m * β) + k *
        (Real.exp (-((lineLaw K).real (Rich R n 0) ^ 2 / 8 * 2 ^ m)) +
          256 * β / (lineLaw K).real (Rich R n 0) ^ 2)) := by
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr h.m_pos
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr h.k_pos
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hβ : 0 ≤ β := by
    have := (sum_nonneg fun _ _ ↦ measureReal_nonneg).trans (hF ⟨0, h.k_pos⟩)
    exact nonneg_of_mul_nonneg_right this hN₀
  set ϑ := (lineLaw K).real (Rich R n 0)
  have hϑ : 0 < ϑ ^ 2 := by linarith
  set T₁ : ℕ → ℝ := fun y ↦ ∑ u : Fin k → Bool, ∑ z : Fin m → Bool, ∑ i,
    (lineLaw K).real (Cut N R n M (y + 1 + lift F u) E z i)
  set T₂ : ℕ → ℝ := fun y ↦ ∑ e : (Fin k → Bool) × Fin k, ∑ x ∈ slice F E m y e.1,
    (lineLaw K).real (Split N R n M (F e.2) x)
  set C : ℝ := 2 ^ k * 2 ^ m
  have hC : 0 < C := by positivity
  have h₁ : ∑ y ∈ positions N, T₁ y ≤ 2 * m * C * (N * β) := sum_cut_le K h n M hE
  have h₂ : ∑ y ∈ positions N, T₂ y ≤ k * C * (N * β) := sum_slice_le K h n M hF
  have hcard := le_card_positions hN
  obtain ⟨y, hy, hle⟩ := exists_le_of_sum_le (s := positions N)
    (f := fun y ↦ T₁ y / (2 * m) + T₂ y / k) (g := fun _ ↦ 16 * C * β)
    (card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hcard))) (by
      rw [sum_add_distrib, ← sum_div, ← sum_div, sum_const, nsmul_eq_mul]
      have h₃ : (∑ y ∈ positions N, T₁ y) / (2 * m) ≤ C * (N * β) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h₄ : (∑ y ∈ positions N, T₂ y) / k ≤ C * (N * β) := by
        rw [div_le_iff₀ hk₀]
        linarith
      have h₅ := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 16 * C * β)
      linarith)
  have hy : Middle N y := (mem_filter.mp hy).2
  have hT₁ : 0 ≤ T₁ y := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    measureReal_nonneg
  have hT₂ : 0 ≤ T₂ y := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ measureReal_nonneg
  have h₃ : T₁ y ≤ 32 * m * C * β := by
    have h₄ : T₁ y / (2 * m) ≤ 16 * C * β := le_trans (le_add_of_nonneg_right (by positivity)) hle
    rw [div_le_iff₀ (by positivity)] at h₄
    linarith
  have h₄ : T₂ y ≤ 16 * k * C * β := by
    have h₅ : T₂ y / k ≤ 16 * C * β := le_trans (le_add_of_nonneg_left (by positivity)) hle
    rw [div_le_iff₀ hk₀] at h₅
    linarith
  refine ⟨y, hy, (real_not_captured_le K h hδ n M y hδ₁).trans ?_⟩
  set X := Real.exp (-(ϑ ^ 2 / 8 * 2 ^ m))
  have h₅ : ∑ u, (lineLaw K).real (Good N R n M (slice F E m y u) (δ * 2 ^ m))ᶜ ≤
      2 ^ k * (η + m / τ * (ρ + 32 * m * β)) := by
    refine (sum_le_sum fun u _ ↦ hfib y u hy).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h₆ : m / (τ * 2 ^ m) * (2 ^ k * (2 ^ m * ρ) + T₁ y) ≤
        m / (τ * 2 ^ m) * (2 ^ k * (2 ^ m * ρ) + 32 * m * C * β) :=
      mul_le_mul_of_nonneg_left (add_le_add_right h₃ _) (by positivity)
    refine (add_le_add_right h₆ _).trans_eq ?_
    simp only [C]
    field_simp
  have h₆ : ∑ e : (Fin k → Bool) × Fin k, (X +
      (∑ x ∈ slice F E m y e.1, (lineLaw K).real (Split N R n M (F e.2) x)) /
        (ϑ ^ 2 / 16 * 2 ^ m)) ≤ 2 ^ k * (k * (X + 256 * β / ϑ ^ 2)) := by
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h₇ : T₂ y / (ϑ ^ 2 / 16 * 2 ^ m) ≤ 16 * k * C * β / (ϑ ^ 2 / 16 * 2 ^ m) :=
      div_le_div_of_nonneg_right h₄ (by positivity)
    refine (add_le_add_right h₇ _).trans_eq ?_
    simp only [C]
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (add_le_add h₅ h₆) (by positivity)).trans_eq ?_
  field_simp

end StatMech.Excess.SparseCube
