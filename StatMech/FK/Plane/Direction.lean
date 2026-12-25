module

public import StatMech.FK.Plane.Cross
public import StatMech.FK.Plane.Window

/-!
# One direction

Suppose that small boxes are joined to the same side of the rectangles `Om m` and `Om n` with high
probability, and that the window of `Om n` is not much larger than the window of `Om m`. Then two
boxes at a distance of order `n` are joined with high probability (`Model.exists_direction`). To see
this, translate `Om n` so that the two sides are on one line and a part of its window is inside the
window of `Om m`. A path in the translate of `Om n` that ends there comes close to one of the paths
in `Om m` that end outside of the window, and the gluing lemma applies.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain

section Pieces
variable {J : Sym2 Pt → ℝ≥0} {q : ℝ} {hq : 1 ≤ q} {L u n : ℕ} {σ : ℤ}

theorem prod_not_exit_le (hun : u ≤ n) (s : ℤ) (d N : ℕ) :
    ∏ i ∈ range N, pr J hq (Om n)
      (fun ω ↦ ¬ Exit L u σ n (Set.Ico (s + i * d) (s + i * d + d)) ω) ≤
      pr J hq (Om n) fun ω ↦ ¬ Exit L u σ n (Set.Ico s (s + N * d)) ω := by
  induction N with
  | zero =>
    rw [prod_range_zero, not_exit_eq_one hun fun y _ _ hy ↦ ?_]
    simp only [Set.mem_Ico, Nat.cast_zero, zero_mul] at hy
    omega
  | succ N ih =>
    rw [prod_range_succ]
    refine (mul_le_mul_of_nonneg_right ih pr_nonneg).trans (not_exit_mul_le hun fun y _ _ hy ↦ ?_)
    simp only [Set.mem_Ico, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hy ⊢
    omega

/-- One of `N` parts of an interval is joined to the box with high probability. -/
theorem exists_piece (hun : u ≤ n) {s t : ℤ} {d N : ℕ} (hN : 1 ≤ N) (ht : t < s + N * d) {μ : ℝ}
    (hμ : 0 ≤ μ)
    (h : pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n (Set.Icc s t) ω) ≤ μ ^ N) :
    ∃ i : ℕ, pr J hq (Om n)
      (fun ω ↦ ¬ Exit L u σ n (Set.Ico (s + i * d) (s + i * d + d)) ω) ≤ μ := by
  by_contra! h'
  have h₁ : μ ^ N < ∏ i ∈ range N, pr J hq (Om n)
      (fun ω ↦ ¬ Exit L u σ n (Set.Ico (s + i * d) (s + i * d + d)) ω) := by
    rcases hμ.eq_or_lt with rfl | hμ
    · rw [zero_pow (by omega)]
      exact prod_pos fun i _ ↦ h' i
    · rw [← card_range N, ← prod_const, card_range]
      exact prod_lt_prod_of_nonempty₀ (fun _ _ ↦ hμ) (fun i _ ↦ h' i) ⟨0, mem_range.mpr hN⟩
  refine h₁.not_ge ((prod_not_exit_le hun s d N).trans
    ((not_exit_mono hun fun y _ _ hy ↦ ?_).trans h))
  simp only [Set.mem_Icc, Set.mem_Ico] at hy ⊢
  omega

end Pieces

variable {J : Sym2 Pt → ℝ≥0} {a b : ℝ} {c L R : ℕ}

theorem hgt_mono {m n : ℕ} (h : m ≤ n) : hgt m ≤ hgt n := by
  rw [hgt, hgt]
  exact_mod_cast Nat.mul_le_mul_left 54 (Nat.pow_le_pow_left h 3)

/-- A chain that ends inside the window comes close to a path that ends outside. -/
theorem Model.close_of_exits (hJ : Model J a b c L R) {u m : ℕ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hm : u + 6 * L < m) {ω : Finset (Sym2 Pt)} (hω : Short L ω) {s t H : ℤ}
    (hs : Exit L u σ m (Set.Iic s) ω) (ht : Exit L u σ m (Set.Ici t) ω) (hH : hgt m ≤ H)
    {Y : Set Pt} (hY : ∀ w ∈ Y, σ * w 0 ≤ m ∧ -H ≤ w 1 ∧ w 1 ≤ H)
    (hYu : ∀ w ∈ Y, w ∉ box 0 (u + 8 * L)) {x y : Pt} (hxy : Chain J Y x y) (hxY : x ∈ Y)
    (hyY : y ∈ Y) (hx : σ * x 0 < -m) (hy : m - L < σ * y 0) (hys : s + 3 * L ≤ y 1)
    (hyt : y 1 + 3 * L ≤ t) : ∃ x' ∈ (box 0 u : Set Pt), ∃ z, Conn (Om m) ω x' z ∧
      ∃ y' ∈ Y, dist z y' ≤ ((8 * L : ℕ) : ℝ) := by
  obtain ⟨a₁, ha₁, x₁, ⟨hx₁, hs⟩, h₁⟩ := hs
  obtain ⟨a₂, ha₂, x₂, ⟨hx₂, ht⟩, h₂⟩ := ht
  have hh := le_hgt m
  have hbox : ∀ x ∈ box 0 u, x ∈ (Om m : Set Pt) := fun x hx ↦ by
    have h₃ := abs_le.mp (mem_box.mp hx 0)
    have h₄ := abs_le.mp (mem_box.mp hx 1)
    simp only [Pi.zero_apply] at h₃ h₄
    rw [mem_coe, mem_Om]
    omega
  let K : Set Pt := {z | Conn (Om m) ω a₁ z ∨ Conn (Om m) ω a₂ z}
  have hK : ∀ w ∈ K, w ∈ Om m := by
    rintro w (hw | hw)
    exacts [hw.mem (hbox _ ha₁), hw.mem (hbox _ ha₂)]
  have hx₁' := mem_Om.mp (hK x₁ (.inl h₁))
  have hx₂' := mem_Om.mp (hK x₂ (.inr h₂))
  have hsteps : Steps L Y x y := by
    clear hyY hy hys hyt
    induction hxy with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨h.1, h.2.1, hJ.range _ _ h.2.2⟩
  obtain ⟨z, hz, w, hw, hzw⟩ := cross_window (K := K) (Y := Y) hσ hJ.one_le hm (H := H)
    (fun w hw ↦ by
      have h₃ := mem_Om.mp (hK w hw)
      rcases hσ with rfl | rfl <;> omega)
    (h₁.steps hω fun w hw ↦ .inl hw) (h₂.steps hω fun w hw ↦ .inr hw) ha₁ ha₂ (.inl .refl)
    (.inr .refl) hx₁ hx₂ hs ht (by omega) (by omega) hY hYu hsteps hxY hyY hx hy hys hyt
  have hd : dist z w ≤ ((8 * L : ℕ) : ℝ) := dist_le_iff.mpr fun i ↦ by exact_mod_cast hzw i
  rcases hz with hz | hz
  exacts [⟨a₁, ha₁, z, hz, w, hw, hd⟩, ⟨a₂, ha₂, z, hz, w, hw, hd⟩]

/-- The rectangle for the connection in one direction. -/
def Dom (n : ℕ) : Finset Pt := rect (-(2 * n)) (2 * n) (-(3 * hgt n)) (3 * hgt n)

/-- The translate of `Om n` by `v` has its side on the line of the side of `Om m`. -/
structure Placed (M u L R m n : ℕ) (σ : ℤ) (v : Pt) : Prop where
  sign : σ = 1 ∨ σ = -1
  large : 2 * M + 4 * u + 32 * L + R < m
  four : 4 * m ≤ n
  fst : v 0 = σ * (m - n)
  snd : |v 1| ≤ 2 * hgt n

/-- The translate of `Om n` by `v`. -/
def Moved (n : ℕ) (v : Pt) : Set Pt := {w | w + -v ∈ Om n}

namespace Placed
variable {M u m n : ℕ} {σ : ℤ} {v : Pt}

theorem abs_fst (h : Placed M u L R m n σ v) : |v 0| = n - m := by
  have h₁ := h.four
  rw [h.fst, abs_mul]
  rcases h.sign with rfl | rfl
  · rw [abs_one, one_mul, abs_sub_comm, abs_of_nonneg (by omega)]
  · rw [abs_neg, abs_one, one_mul, abs_sub_comm, abs_of_nonneg (by omega)]

theorem moved_subset (h : Placed M u L R m n σ v) : Moved n v ⊆ Dom n := fun w hw ↦ by
  have h₂ : -n ≤ w 0 - v 0 ∧ w 0 - v 0 ≤ n ∧ -hgt n ≤ w 1 - v 1 ∧ w 1 - v 1 ≤ hgt n :=
    mem_Om.mp hw
  have h₁ := abs_le.mp h.snd
  have h₃ := h.abs_fst
  have h₄ := h.four
  rw [mem_coe, Dom, mem_rect]
  rcases abs_cases (v 0) with h₅ | h₅ <;> omega

theorem moved_le (h : Placed M u L R m n σ v) {w : Pt} (hw : w ∈ Moved n v) : σ * w 0 ≤ m := by
  have h₂ : -n ≤ w 0 - v 0 ∧ w 0 - v 0 ≤ n ∧ -hgt n ≤ w 1 - v 1 ∧ w 1 - v 1 ≤ hgt n :=
    mem_Om.mp hw
  have h₁ := h.fst
  rcases h.sign with rfl | rfl <;> omega

theorem box_le (h : Placed M u L R m n σ v) {x : Pt} (hx : x ∈ box v u) :
    σ * x 0 ≤ m - n + u ∧ m - n - u ≤ σ * x 0 := by
  have h₂ := abs_le.mp (mem_box.mp hx 0)
  have h₁ := h.fst
  rcases h.sign with rfl | rfl <;> omega

theorem box_moved (h : Placed M u L R m n σ v) {x : Pt} (hx : x ∈ box v u) :
    x ∈ {w | w ∈ Moved n v ∧ w ∉ box 0 (u + 8 * L)} := by
  have h₁ := h.fst
  have h₂ := abs_le.mp (mem_box.mp hx 0)
  have h₃ := abs_le.mp (mem_box.mp hx 1)
  have h₄ := le_hgt n
  have h₅ := h.large
  have h₆ := h.four
  refine ⟨?_, fun h₇ ↦ ?_⟩
  · change x + -v ∈ Om n
    rw [mem_Om, Pi.add_apply, Pi.add_apply, Pi.neg_apply, Pi.neg_apply]
    omega
  · have h₈ := abs_le.mp (mem_box.mp h₇ 0)
    have h₉ := h.box_le hx
    simp only [Pi.zero_apply] at h₈
    rcases h.sign with rfl | rfl <;> omega

theorem om_subset (h : Placed M u L R m n σ v) {x y : Pt} (hx : x ∈ Om m)
    (hy : dist y x ≤ (R : ℝ)) : y ∈ Dom n := by
  have h₂ := mem_Om.mp hx
  have h₃ := abs_le.mp (dist_le_iff.mp hy 0)
  have h₄ := abs_le.mp (dist_le_iff.mp hy 1)
  have h₅ := h.large
  have h₆ := h.four
  have h₇ := le_hgt n
  have h₈ : hgt m ≤ hgt n := hgt_mono (by omega)
  rw [Dom, mem_rect]
  omega

/-- The gluing lemma for `Om m` and the translate of `Om n`. -/
theorem glue (h : Placed M u L R m n σ v) (hJ : Model J a b c L R) {q κ : ℝ} {hq : 1 ≤ q}
    (hκ : 0 ≤ κ) (hglue : Glues J hq κ (8 * L : ℕ) R) {s t : ℤ} {μ : ℝ} {B : Set Pt}
    (hB : ∀ y ∈ B, m - L < σ * y 0 ∧ s + 3 * L ≤ y 1 ∧ y 1 + 3 * L ≤ t)
    (hs : pr J hq (Om m) (fun ω ↦ ¬ Exit L u σ m (Set.Iic s) ω) ≤ μ)
    (ht : pr J hq (Om m) (fun ω ↦ ¬ Exit L u σ m (Set.Ici t) ω) ≤ μ) :
    pr J hq (Dom n) (fun ω ↦
      Meet {w | w ∈ Moved n v ∧ w ∉ box 0 (u + 8 * L)} (box v u) B ω ∧
        ¬ Meet (Dom n) (box 0 u) (box v u) ω) ≤ 4 * (2 * μ) ^ κ := by
  have h₅ := h.large
  have h₆ := h.four
  have h₇ := le_hgt n
  have h₈ : hgt m ≤ hgt n := hgt_mono (by omega)
  have hP : pr J hq (Dom n) (fun ω ↦ ¬ (Exit L u σ m (Set.Iic s) ω ∧ Exit L u σ m (Set.Ici t) ω)) ≤
      2 * μ := by
    have hmD : Om m ⊆ Dom n := fun x hx ↦ h.om_subset hx (by rw [dist_self]; positivity)
    have h₂ (I : Set ℤ) : pr J hq (Dom n) (fun ω ↦ ¬ Exit L u σ m I ω) ≤
        pr J hq (Om m) fun ω ↦ ¬ Exit L u σ m I ω := by
      rw [pr_not, pr_not]
      exact sub_le_sub_left (pr_mono_set hmD monotone_exit) 1
    calc _ ≤ pr J hq (Dom n) (fun ω ↦ ¬ Exit L u σ m (Set.Iic s) ω ∨
          ¬ Exit L u σ m (Set.Ici t) ω) := pr_mono fun ω _ h ↦ not_and_or.mp h
      _ ≤ _ := pr_or_le.trans (add_le_add ((h₂ _).trans hs) ((h₂ _).trans ht))
      _ = 2 * μ := by ring
  refine (hglue (Dom n) (Om m) {w | w ∈ Moved n v ∧ w ∉ box 0 (u + 8 * L)} (Dom n) (box 0 u)
    (box v u) B
    (fun x hx ↦ ?_) (fun x hx ↦ h.box_moved hx) (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_)
    (fun x hx ↦ h.om_subset hx (by rw [dist_self]; positivity)) (fun x hx ↦ h.moved_subset hx.1)
    subset_rfl (fun x hx y hy ↦ h.om_subset hx hy)
    (fun ω ↦ Exit L u σ m (Set.Iic s) ω ∧ Exit L u σ m (Set.Ici t) ω)
    fun ω hω hP Y hY x hx y hy hxY hyY hxy ↦ ?_).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pr_nonneg hP hκ) (by norm_num))
  · have h₂ := abs_le.mp (mem_box.mp hx 0)
    have h₃ := abs_le.mp (mem_box.mp hx 1)
    have h₄ := le_hgt m
    simp only [Pi.zero_apply] at h₂ h₃
    rw [mem_coe, mem_Om]
    omega
  · rw [lt_dist_iff]
    by_contra! h₂
    refine hy.2 (mem_box.mpr fun i ↦ ?_)
    have h₃ := abs_le.mp (mem_box.mp hx i)
    have h₄ := abs_le.mp (h₂ i)
    rw [abs_le]
    push_cast at h₄ ⊢
    omega
  · rw [lt_dist_iff]
    refine ⟨0, ?_⟩
    have h₂ := mem_Om.mp hx
    have h₃ := h.box_le hy
    rcases abs_cases (x 0 - y 0) with h₄ | h₄ <;> rcases h.sign with rfl | rfl <;> omega
  · refine hJ.close_of_exits h.sign (by omega) (hJ.short hω) (H := 3 * hgt n) hP.1 hP.2 (by omega)
      (fun w hw ↦ ⟨h.moved_le (hY hw).1, ?_⟩) (fun w hw ↦ (hY hw).2) hxy hxY hyY ?_ (hB y hy).1
      (hB y hy).2.1 (hB y hy).2.2
    · have h₂ := mem_rect.mp (h.moved_subset (hY hw).1)
      omega
    · have h₂ := h.box_le hx
      omega

/-- The exit from the translate of `Om n`. -/
theorem not_meet_le (h : Placed M u L R m n σ v) (hJ : Model J a b c L R) {q : ℝ} {hq : 1 ≤ q}
    {I : Set ℤ} : pr J hq (Dom n)
      (fun ω ↦ ¬ Meet (Moved n v) (box v u) {w | m - L < σ * w 0 ∧ w 1 - v 1 ∈ I} ω) ≤
        pr J hq (Om n) fun ω ↦ ¬ Exit L u σ n I ω := by
  rw [pr_not, pr_not]
  have h₀ (x : Pt) (hx : x ∈ Om n) : x + v ∈ Moved n v := by
    change x + v + -v ∈ Om n
    rwa [add_neg_cancel_right]
  refine sub_le_sub_left (pr_shift_le hJ.inv v (fun x hx ↦ h.moved_subset (h₀ x hx)) monotone_meet
    fun ω hω ↦ hω.shift (z := v) h₀ (fun x hx ↦ ?_) fun x hx ↦ ?_) 1
  · have h₂ := add_mem_box (w := v) hx
    rwa [zero_add] at h₂
  · obtain ⟨h₂, h₃⟩ := hx
    have h₁ := h.fst
    change m - L < σ * (x 0 + v 0) ∧ x 1 + v 1 - v 1 ∈ I
    rw [add_sub_cancel_right]
    refine ⟨?_, h₃⟩
    rcases h.sign with rfl | rfl <;> omega

/-- A path in the translate meets the box around the origin or stays outside of it. -/
theorem big (h : Placed M u L R m n σ v) {B : Set Pt} {ω : Finset (Sym2 Pt)}
    (h₁ : Meet (Moved n v) (box v u) B ω)
    (h₂ : Meet {w | w ∈ Moved n v ∧ w ∉ box 0 (u + 8 * L)} (box v u) B ω →
      Meet (Dom n) (box 0 u) (box v u) ω) : Big M (u + 8 * L) (Dom n) 0 v ω := by
  have h₅ := h.large
  have h₆ := h.four
  obtain ⟨x, hx, y, hy, hxy⟩ := h₁
  refine Meet.big (i := 0) ?_ (by
    rw [Pi.zero_apply, zero_sub, abs_neg, h.abs_fst]
    push_cast
    omega)
  rcases hxy.exists_exit (S' := {w | w ∈ Moved n v ∧ w ∉ box 0 (u + 8 * L)}) (h.box_moved hx) with
    h₃ | ⟨z, w, h₃, hz, hw, hw', hzw⟩
  · obtain ⟨x', hx', y', hy', h₄⟩ := h₂ ⟨x, hx, y, hy, h₃.mono Set.inter_subset_right subset_rfl⟩
    exact ⟨x', box_mono (by omega) hx', y', box_mono (by omega) hy', h₄⟩
  · have hw₂ : w ∈ box 0 (u + 8 * L) := by
      by_contra h₄
      exact hw' ⟨hw, h₄⟩
    have h₄ : Conn (Dom n) ω x w :=
      (h₃.mono (Set.inter_subset_left.trans h.moved_subset) subset_rfl).trans
        (.single ⟨h.moved_subset hz.1, h.moved_subset hw, hzw⟩)
    exact ⟨w, hw₂, x, box_mono (by omega) hx, h₄.symm⟩

end Placed

/-- **One direction.** -/
theorem Model.exists_direction (hJ : Model J a b c L R) {q κ : ℝ} {hq : 1 ≤ q} (hκ : 0 ≤ κ)
    (hglue : Glues J hq κ (8 * L : ℕ) R) {M u m n N : ℕ} {σ s t s' t' : ℤ} {μ μ₁ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hm : 2 * M + 4 * u + 32 * L + R < m) (hmn : 4 * m ≤ n) (hN : 1 ≤ N)
    (hμ₀ : 0 ≤ μ₁) (hμ₁ : μ₁ < 1) (hst : s + 100 * L < t) (hs : -hgt m ≤ s) (ht : t ≤ hgt m)
    (hs' : -hgt n ≤ s') (hst' : t' - s' ≤ N * (t - s))
    (hE₁ : pr J hq (Om m) (fun ω ↦ ¬ Exit L u σ m (Set.Iic s) ω) ≤ μ)
    (hE₂ : pr J hq (Om m) (fun ω ↦ ¬ Exit L u σ m (Set.Ici t) ω) ≤ μ)
    (hE₃ : pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n (Set.Icc s' t') ω) ≤ μ₁ ^ (4 * N)) :
    ∃ v : Pt, n ≤ 2 * |v 0| ∧ |v 0| ≤ n ∧ |v 1| ≤ 2 * hgt n ∧
      pr J hq (Dom n) (fun ω ↦ ¬ Big M (u + 8 * L) (Dom n) 0 v ω) ≤ μ₁ + 4 * (2 * μ) ^ κ := by
  have hL := hJ.one_le
  have hun : u ≤ n := by omega
  have hhn := le_hgt n
  have hmn' : hgt m ≤ hgt n := hgt_mono (by omega)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = (t - s) / 2 := ⟨((t - s) / 2).toNat, by omega⟩
  have hNd : t' < s' + (4 * N : ℕ) * d := by
    have h₂ : (t - s) + 1 ≤ 4 * (d : ℤ) := by omega
    have h₃ : (N : ℤ) * (t - s + 1) ≤ N * (4 * d) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    have h₄ : (1 : ℤ) ≤ N := by exact_mod_cast hN
    push_cast
    nlinarith
  obtain ⟨i, hi⟩ := exists_piece hun (by omega) hNd hμ₀ hE₃
  set r : ℤ := s' + i * d with hr
  have hr₀ : -hgt n ≤ r := by
    have : (0 : ℤ) ≤ i * d := by positivity
    omega
  have hr₁ : r ≤ hgt n := by
    by_contra! h₂
    rw [not_exit_eq_one hun fun y _ hy hy' ↦ by
      simp only [Set.mem_Ico] at hy'
      omega] at hi
    linarith
  let v : Pt := ![σ * (m - n), s + 3 * L - r]
  have hv₁ : v 1 = s + 3 * L - r := rfl
  have hv : Placed M u L R m n σ v := ⟨hσ, hm, hmn, rfl, by
    rw [hv₁, abs_le]
    omega⟩
  have hv₀ := hv.abs_fst
  refine ⟨v, by omega, by omega, hv.snd, ?_⟩
  refine (pr_mono fun ω _ h ↦ ?_).trans (pr_or_le.trans (add_le_add ((hv.not_meet_le hJ).trans hi)
    (hv.glue hJ hκ hglue (B := {w | m - L < σ * w 0 ∧ w 1 - v 1 ∈ Set.Ico r (r + d)})
      (fun y hy ↦ ?_) hE₁ hE₂)))
  · by_contra! h'
    exact h (hv.big h'.1 h'.2)
  · obtain ⟨h₁, h₂⟩ := hy
    simp only [Set.mem_Ico] at h₂
    omega

end StatMech.FKDomain
