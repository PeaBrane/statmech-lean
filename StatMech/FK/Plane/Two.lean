module

public import StatMech.FK.Plane.Scales

/-!
# Two directions

There are infinitely many `n` such that a small box is joined with high probability to the boxes
around `(4 n, 0)` and around `(0, n ^ 3)`, in a rectangle whose sides are multiples of `n` and
`n ^ 3` (`Arms.exists_two`). The second connection is `Arms.exists_vertical`. For the first one,
vertical connections form a long vertical path at the distance `4 n` from the origin. The box around
the origin is joined to one side of `Om (8 n)`, and such a path crosses the vertical path.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
namespace StatMech.FKDomain

theorem Big.chain_up {L M u : ℕ} {D : Set Pt} {ω : Finset (Sym2 Pt)} (hω : Short L ω) (huM : u ≤ M)
    {z : ℕ → Pt} {w : Pt} {j : ℕ} (hM : ∀ i < j, (box (z i) M : Set Pt) ⊆ D)
    (hU : ∀ i < j, Uniq L (z i) u M ω) (h : ∀ i < j, Big M u D (z i) (z (i + 1)) ω)
    (h₀ : Big M u D w (z 0) ω) : Big M u D w (z j) ω := by
  induction j with
  | zero => exact h₀
  | succ j ih =>
    exact (ih (fun i hi ↦ hM i (by omega)) (fun i hi ↦ hU i (by omega))
      fun i hi ↦ h i (by omega)).trans hω le_rfl huM (hM j (by omega)) (hU j (by omega))
        (h j (by omega))

theorem hgt_eight {H : ℕ} (hH : H = 27648) (n : ℕ) : hgt (8 * n) = H * (n : ℤ) ^ 3 := by
  rw [hgt, hH]
  push_cast
  ring

/-- The points on a vertical line at the distance `4 n` from the origin. -/
def post (H : ℕ) (σ : ℤ) (n i : ℕ) : Pt := ![σ * (4 * n), ((i : ℤ) - (H + 1)) * (n : ℤ) ^ 3]

/-- The vertical strip that contains the points `post H σ n i`. -/
def strip (H : ℕ) (σ : ℤ) (n : ℕ) : Finset Pt := rect (σ * (4 * n) - n) (σ * (4 * n) + n)
  (-(H * (n : ℤ) ^ 3 + 55 * (n : ℤ) ^ 3)) (H * (n : ℤ) ^ 3 + 55 * (n : ℤ) ^ 3)

/-- The rectangle for the second gluing. -/
def wide (H n : ℕ) : Finset Pt := rect (-(9 * n)) (9 * n) (-(H * (n : ℤ) ^ 3 + 56 * (n : ℤ) ^ 3))
  (H * (n : ℤ) ^ 3 + 56 * (n : ℤ) ^ 3)

variable {J : Sym2 Pt → ℝ≥0} {a b q : ℝ} {c L R M M' u n H : ℕ} {hq : 1 ≤ q} {σ : ℤ}

theorem post_bounds (H : ℕ) (σ : ℤ) (n : ℕ) {i : ℕ} (hi : i ≤ 2 * H + 2) :
    -(H * (n : ℤ) ^ 3 + (n : ℤ) ^ 3) ≤ post H σ n i 1 ∧
      post H σ n i 1 ≤ H * (n : ℤ) ^ 3 + (n : ℤ) ^ 3 := by
  have h₀ : (0 : ℤ) ≤ (n : ℤ) ^ 3 := by positivity
  have h₁ : post H σ n i 1 = ((i : ℤ) - (H + 1)) * (n : ℤ) ^ 3 := rfl
  rw [h₁, show -(H * (n : ℤ) ^ 3 + (n : ℤ) ^ 3) = -(H + 1) * (n : ℤ) ^ 3 by ring,
    show H * (n : ℤ) ^ 3 + (n : ℤ) ^ 3 = (H + 1) * (n : ℤ) ^ 3 by ring]
  constructor <;> refine mul_le_mul_of_nonneg_right ?_ h₀ <;> omega

theorem le_cube (n : ℕ) : (n : ℤ) ≤ (n : ℤ) ^ 3 := by
  exact_mod_cast Nat.le_self_pow (by norm_num) n

theorem om_post {i : ℕ} (hi : i ≤ 2 * H + 2) {x : Pt} (hx : x ∈ Om n) :
    x + post H σ n i ∈ strip H σ n := by
  have h₁ := mem_Om.mp hx
  have h₂ := post_bounds H σ n hi
  have h₃ : hgt n = 54 * (n : ℤ) ^ 3 := rfl
  have h₄ : post H σ n i 0 = σ * (4 * n) := rfl
  rw [strip, mem_rect, Pi.add_apply, Pi.add_apply, h₄]
  omega

theorem box_post (hn : M ≤ n) {i : ℕ} (hi : i ≤ 2 * H + 2) :
    box (post H σ n i) M ⊆ strip H σ n := fun x hx ↦ by
  have h₁ : x + -post H σ n i ∈ Om n := by
    have h₂ := abs_le.mp (mem_box.mp hx 0)
    have h₃ := abs_le.mp (mem_box.mp hx 1)
    have h₄ := le_hgt n
    rw [mem_Om, Pi.add_apply, Pi.add_apply, Pi.neg_apply, Pi.neg_apply]
    omega
  have h₂ := om_post (σ := σ) hi h₁
  rwa [neg_add_cancel_right] at h₂

theorem strip_subset (hσ : σ = 1 ∨ σ = -1) {x y : Pt} (hx : x ∈ strip H σ n)
    (hy : ∀ i, |y i - x i| ≤ (n : ℤ)) : y ∈ wide H n := by
  have h₁ := mem_rect.mp hx
  have h₂ := abs_le.mp (hy 0)
  have h₃ := abs_le.mp (hy 1)
  have h₄ := le_cube n
  rw [wide, mem_rect]
  rcases hσ with rfl | rfl <;> omega

/-- All connections along the vertical line, and uniqueness at its points. -/
def Posts (H L M u : ℕ) (σ : ℤ) (n : ℕ) (ω : Finset (Sym2 Pt)) : Prop :=
  ∀ i ≤ 2 * H + 1, Big M u (strip H σ n) (post H σ n i) (post H σ n (i + 1)) ω ∧
    Uniq L (post H σ n i) u M ω

theorem Model.not_posts_le (hJ : Model J a b c L R) (hσ : σ = 1 ∨ σ = -1) (hMn : M' ≤ n)
    {η ε : ℝ}
    (hU : ∀ (z : Pt) (D : Finset Pt), box z M' ⊆ D → pr J hq D (fun ω ↦ ¬ Uniq L z u M ω) ≤ ε)
    (hη : pr J hq (Om n) (fun ω ↦ ¬ Big M u (Om n) 0 (up (n ^ 3)) ω) ≤ η) :
    pr J hq (wide H n) (fun ω ↦ ¬ Posts H L M u σ n ω) ≤ (2 * H + 2 : ℕ) * (η + ε) := by
  have hsub : strip H σ n ⊆ wide H n := fun x hx ↦ strip_subset hσ hx fun i ↦ by
    rw [sub_self, abs_zero]
    positivity
  have hi {i : ℕ} (hi : i < 2 * H + 2) : pr J hq (wide H n) (fun ω ↦
      ¬ Big M u (strip H σ n) (post H σ n i) (post H σ n (i + 1)) ω ∨
        ¬ Uniq L (post H σ n i) u M ω) ≤
        η + ε := by
    refine pr_or_le.trans (add_le_add ?_ (hU _ _ ((box_post hMn hi.le).trans hsub)))
    refine le_trans ?_ hη
    have h₁ := pr_not_big_shift (hq := hq) (M := M) (u := u) hJ.inv (post H σ n i) (z := 0)
      (z' := up (n ^ 3)) (D₀ := Om n) (D := strip H σ n) fun x hx ↦ om_post hi.le hx
    rw [zero_add, show up (n ^ 3) + post H σ n i = post H σ n (i + 1) by
      ext k
      fin_cases k
      · exact zero_add _
      · change ((n ^ 3 : ℕ) : ℤ) + ((i : ℤ) - (H + 1)) * (n : ℤ) ^ 3 =
          (((i + 1 : ℕ) : ℤ) - (H + 1)) * (n : ℤ) ^ 3
        push_cast
        ring] at h₁
    refine le_trans ?_ h₁
    rw [pr_not, pr_not]
    exact sub_le_sub_left (pr_mono_set hsub monotone_big) 1
  refine (pr_mono fun ω _ h ↦ ?_).trans ((pr_exists_le (Finset.range (2 * H + 2)) _).trans
    ((sum_le_card_nsmul _ _ _ fun i h ↦ hi (mem_range.mp h)).trans_eq
      (by rw [card_range, nsmul_eq_mul])))
  by_contra! h'
  exact h fun i hi ↦ h' i (mem_range.mpr (by omega))

/-- A chain from the box around the origin to the side of `Om (8 n)` comes close to the vertical
path. -/
theorem Model.close_of_posts (hJ : Model J a b c L R) (hH : H = 27648)
    (hσ : σ = 1 ∨ σ = -1) (huM : u ≤ M)
    (hn : 2 * M + 2 * u + 8 * L + R < n) {ω : Finset (Sym2 Pt)} (hω : Short L ω)
    (h : Posts H L M u σ n ω) {Y : Set Pt} (hY : Y ⊆ Om (8 * n)) {x y : Pt} (hx : x ∈ box 0 u)
    (hy : (8 * n : ℕ) - L < σ * y 0) (hxY : x ∈ Y) (hyY : y ∈ Y) (hxy : Chain J Y x y) :
    ∃ x' ∈ (box (post H σ n 0) u : Set Pt), ∃ z, Conn (strip H σ n) ω x' z ∧
      ∃ y' ∈ Y, dist z y' ≤ ((8 * L : ℕ) : ℝ) := by
  have hsteps : Steps L Y x y := by
    clear hyY hy
    induction hxy with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨h.1, h.2.1, hJ.range _ _ h.2.2⟩
  have hbox {i : ℕ} (hi : i ≤ 2 * H + 2) : box (post H σ n i) M ⊆ strip H σ n :=
    box_post (by omega) hi
  have h₁ : Big M u (strip H σ n) (post H σ n 1) (post H σ n (2 * H + 1 + 1)) ω :=
    Big.chain_up (z := fun i ↦ post H σ n (i + 1)) (j := 2 * H + 1) hω huM
      (fun i hi ↦ by exact_mod_cast hbox (by omega)) (fun i hi ↦ (h (i + 1) (by omega)).2)
      (fun i hi ↦ (h (i + 1) (by omega)).1)
      (Big.trans hω le_rfl huM (by exact_mod_cast hbox (by omega)) (h 0 (by omega)).2
        (h 0 (by omega)).1.symm (h 0 (by omega)).1)
  obtain ⟨x', hx', w, hw, hxw⟩ := (Big.trans hω le_rfl huM (by exact_mod_cast hbox (by omega))
    (h 1 (by omega)).2 (h 0 (by omega)).1 h₁).meet
  let P : Set Pt := {z | Conn (strip H σ n) ω x' z}
  have hx'S : x' ∈ strip H σ n := hbox (by omega) (box_mono huM hx')
  have hP {z : Pt} (hz : z ∈ P) : σ * (4 * n) - n ≤ z 0 ∧ z 0 ≤ σ * (4 * n) + n := by
    have h₂ := mem_rect.mp (show z ∈ strip H σ n from Conn.mem hz hx'S)
    exact ⟨h₂.1, h₂.2.1⟩
  have hY' {z : Pt} (hz : z ∈ Y) : -(H * (n : ℤ) ^ 3) ≤ z 1 ∧ z 1 ≤ H * (n : ℤ) ^ 3 := by
    have h₂ := mem_Om.mp (hY hz)
    rw [hgt_eight hH] at h₂
    exact ⟨h₂.2.2.1, h₂.2.2.2⟩
  have hc := le_cube n
  have hx₀ := abs_le.mp (mem_box.mp hx 0)
  have hx'₁ := abs_le.mp (mem_box.mp hx' 1)
  have hw₁ := abs_le.mp (mem_box.mp hw 1)
  have hp₀ : post H σ n 0 1 = -(H * (n : ℤ) ^ 3 + (n : ℤ) ^ 3) := by
    change (((0 : ℕ) : ℤ) - (H + 1)) * (n : ℤ) ^ 3 = _
    push_cast
    ring
  have hp₁ : post H σ n (2 * H + 1 + 1) 1 = H * (n : ℤ) ^ 3 + (n : ℤ) ^ 3 := by
    change (((2 * H + 1 + 1 : ℕ) : ℤ) - (H + 1)) * (n : ℤ) ^ 3 = _
    push_cast
    ring
  rw [hp₀] at hx'₁
  rw [hp₁] at hw₁
  simp only [Pi.zero_apply] at hx₀
  have hsP : Steps L P x' w := hxw.steps hω fun w hw ↦ hw
  obtain ⟨z, hz, y', hy', hzy⟩ : ∃ z ∈ P, ∃ y' ∈ Y, ∀ k, |z k - y' k| ≤ 2 * (L : ℤ) := by
    rcases hσ with rfl | rfl
    · refine exists_near_of_cross hsP hsteps .refl hxY (fun z hz ↦ ?_) (fun z hz ↦ ?_)
        (fun z hz ↦ ?_) fun z hz ↦ ?_
      · have := hP hz
        omega
      · have := hP hz
        omega
      · have := hY' hz
        omega
      · have := hY' hz
        omega
    · refine exists_near_of_cross hsP hsteps.symm .refl hyY (fun z hz ↦ ?_) (fun z hz ↦ ?_)
        (fun z hz ↦ ?_) fun z hz ↦ ?_
      · have := hP hz
        omega
      · have := hP hz
        omega
      · have := hY' hz
        omega
      · have := hY' hz
        omega
  exact ⟨x', hx', z, hz, y', hy', dist_le_iff.mpr fun k ↦ (hzy k).trans (by push_cast; omega)⟩

/-- The gluing lemma for the vertical path and `Om (8 n)`. -/
theorem Model.glue_posts (hJ : Model J a b c L R) (hH : H = 27648) (hσ : σ = 1 ∨ σ = -1)
    (huM : u ≤ M)
    (hn : 2 * M + 2 * u + 8 * L + R < n) {κ : ℝ} (hglue : Glues J hq κ (8 * L : ℕ) R) :
    pr J hq (wide H n) (fun ω ↦ Exit L u σ (8 * n) Set.univ ω ∧
      ¬ Meet (wide H n) (box (post H σ n 0) u) (box 0 u) ω) ≤
        4 * pr J hq (wide H n) (fun ω ↦ ¬ Posts H L M u σ n ω) ^ κ := by
  have hc := le_cube n
  have hp₀ : post H σ n 0 1 = -(H * (n : ℤ) ^ 3 + (n : ℤ) ^ 3) := by
    change (((0 : ℕ) : ℤ) - (H + 1)) * (n : ℤ) ^ 3 = _
    push_cast
    ring
  refine hglue (wide H n) (strip H σ n) (Om (8 * n)) (wide H n) (box (post H σ n 0) u) (box 0 u)
    _
    (fun x hx ↦ box_post (by omega) (by omega) hx) (fun x hx ↦ ?_)
    (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_) (fun x hx ↦ strip_subset hσ hx fun i ↦ ?_)
    (fun x hx ↦ ?_) subset_rfl (fun x hx y hy ↦ strip_subset hσ hx fun i ↦ ?_) _
    fun ω hω hP Y hY x hx y hy hxY hyY hxy ↦
      hJ.close_of_posts hH hσ huM hn (hJ.short hω) hP hY hx hy.1 hxY hyY hxy
  · have h₁ := abs_le.mp (mem_box.mp hx 0)
    have h₂ := abs_le.mp (mem_box.mp hx 1)
    have h₃ : (n : ℤ) ^ 3 ≤ H * (n : ℤ) ^ 3 :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ H))
    simp only [Pi.zero_apply] at h₁ h₂
    rw [mem_coe, mem_Om, hgt_eight hH]
    push_cast
    omega
  · rw [lt_dist_iff]
    refine ⟨1, ?_⟩
    have h₁ := abs_le.mp (mem_box.mp hx 1)
    have h₂ := mem_Om.mp hy
    rw [hgt_eight hH] at h₂
    rw [hp₀] at h₁
    rcases abs_cases (x 1 - y 1) with h₃ | h₃ <;> push_cast at h₁ h₂ ⊢ <;> omega
  · rw [lt_dist_iff]
    refine ⟨0, ?_⟩
    have h₁ := mem_rect.mp hx
    have h₂ := abs_le.mp (mem_box.mp hy 0)
    simp only [Pi.zero_apply] at h₂
    rcases abs_cases (x 0 - y 0) with h₃ | h₃ <;> rcases hσ with rfl | rfl <;> omega
  · rw [sub_self, abs_zero]
    positivity
  · have h₁ := mem_Om.mp hx
    rw [hgt_eight hH] at h₁
    rw [mem_coe, wide, mem_rect]
    push_cast at h₁ ⊢
    omega
  · exact (dist_le_iff.mp hy i).trans (by omega)

/-- The connection to the middle of the vertical path. -/
theorem Model.not_big_post_le (hJ : Model J a b c L R) (hH : H = 27648) (hσ : σ = 1 ∨ σ = -1)
    (huM : u ≤ M) (hMM : M ≤ M') (hn : 2 * M + M' + 2 * u + 8 * L + R < n) {κ η ε : ℝ}
    (hκ : 0 ≤ κ) (hglue : Glues J hq κ (8 * L : ℕ) R)
    (hU : ∀ (z : Pt) (D : Finset Pt), box z M' ⊆ D → pr J hq D (fun ω ↦ ¬ Uniq L z u M ω) ≤ ε)
    (hη : pr J hq (Om n) (fun ω ↦ ¬ Big M u (Om n) 0 (up (n ^ 3)) ω) ≤ η)
    (hside : pr J hq (Om (8 * n)) (fun ω ↦ ¬ Exit L u σ (8 * n) Set.univ ω) ≤ ε) :
    pr J hq (wide H n) (fun ω ↦ ¬ Big M u (wide H n) 0 (post H σ n (H + 1)) ω) ≤
      ε + ((2 * H + 2 : ℕ) * (η + ε) + 4 * ((2 * H + 2 : ℕ) * (η + ε)) ^ κ) := by
  have hposts := hJ.not_posts_le (hq := hq) hσ (M' := M') (M := M) (u := u) (n := n) (H := H)
    (by omega) hU hη
  have hOm : Om (8 * n) ⊆ wide H n := fun x hx ↦ by
    have h₁ := mem_Om.mp hx
    have h₂ : (0 : ℤ) ≤ (n : ℤ) ^ 3 := by positivity
    rw [hgt_eight hH] at h₁
    rw [wide, mem_rect]
    push_cast at h₁ ⊢
    omega
  have hstrip : (strip H σ n : Set Pt) ⊆ wide H n := fun x hx ↦ strip_subset hσ hx fun i ↦ by
    rw [sub_self, abs_zero]
    positivity
  have h₁ : pr J hq (wide H n) (fun ω ↦ ¬ Exit L u σ (8 * n) Set.univ ω) ≤ ε := by
    refine le_trans ?_ hside
    rw [pr_not, pr_not]
    exact sub_le_sub_left (pr_mono_set hOm monotone_exit) 1
  refine (pr_mono fun ω hω h ↦ ?_).trans (pr_or_le.trans (add_le_add h₁ (pr_or_le.trans
    (add_le_add hposts ((hJ.glue_posts hH hσ huM (by omega) hglue).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pr_nonneg hposts hκ) (by norm_num)))))))
  by_contra! h'
  obtain ⟨h₂, h₃, h₄⟩ := h'
  have h₅ : Big M u (wide H n) (post H σ n 0) 0 ω := (h₄ h₂).big (i := 0) (by
    change _ < |σ * (4 * n) - 0|
    rw [sub_zero, abs_mul]
    rcases hσ with rfl | rfl <;> simp only [abs_one, abs_neg, one_mul] <;>
      rw [abs_of_nonneg (by positivity)] <;> omega)
  exact h (h₅.symm.chain_up (hJ.short hω) huM
    (fun i hi ↦ subset_trans (by exact_mod_cast box_post (by omega) (by omega)) hstrip)
    (fun i hi ↦ (h₃ i (by omega)).2) fun i hi ↦ (h₃ i (by omega)).1.mono hstrip subset_rfl)

/-- The point at the distance `x` to the right of the origin. -/
def across (x : ℕ) : Pt := ![x, 0]

/-- The rectangle for the two directions. -/
def Both (C n : ℕ) : Finset Pt := rect (-(16 * n)) (16 * n) (-(C * (n : ℤ) ^ 3)) (C * (n : ℤ) ^ 3)

theorem not_big_both_le (hJ : ∀ z x y, J s(x + z, y + z) = J s(x, y)) (hσ : σ = 1 ∨ σ = -1) :
    pr J hq (Both (H + 56) n) (fun ω ↦ ¬ Big M u (Both (H + 56) n) 0 (across (4 * n)) ω) ≤
      pr J hq (wide H n) (fun ω ↦ ¬ Big M u (wide H n) 0 (post H σ n (H + 1)) ω) := by
  have hz₀ : post H σ n (H + 1) 0 = σ * (4 * n) := rfl
  have hz₁ : post H σ n (H + 1) 1 = 0 := by
    change (((H + 1 : ℕ) : ℤ) - (H + 1)) * (n : ℤ) ^ 3 = 0
    push_cast
    ring
  have hC : ((H + 56 : ℕ) : ℤ) * (n : ℤ) ^ 3 = H * (n : ℤ) ^ 3 + 56 * (n : ℤ) ^ 3 := by
    push_cast
    ring
  have hx₀ : across (4 * n) 0 = 4 * n := by
    change ((4 * n : ℕ) : ℤ) = _
    push_cast
    rfl
  rcases hσ with rfl | rfl
  · have hz : post H 1 n (H + 1) = across (4 * n) := by
      ext k
      fin_cases k
      · exact (hz₀.trans (one_mul _)).trans hx₀.symm
      · exact hz₁
    rw [hz]
    have h₁ := pr_not_big_shift (hq := hq) (M := M) (u := u) hJ 0 (z := 0)
      (z' := across (4 * n)) (D₀ := wide H n) (D := Both (H + 56) n) fun x hx ↦ by
        have h₂ := mem_rect.mp hx
        rw [add_zero x, Both, mem_rect, hC]
        omega
    rwa [add_zero (0 : Pt), add_zero (across (4 * n))] at h₁
  · have hz : post H (-1) n (H + 1) + across (4 * n) = 0 := by
      ext k
      fin_cases k
      · change post H (-1) n (H + 1) 0 + across (4 * n) 0 = 0
        rw [hz₀, hx₀]
        ring
      · exact (add_zero _).trans hz₁
    have h₁ := pr_not_big_shift (hq := hq) (M := M) (u := u) hJ (across (4 * n)) (z := 0)
      (z' := post H (-1) n (H + 1)) (D₀ := wide H n) (D := Both (H + 56) n) fun x hx ↦ by
        have h₂ := mem_rect.mp hx
        have h₃ : (x + across (4 * n)) 0 = x 0 + 4 * n := congrArg (x 0 + ·) hx₀
        have h₄ : (x + across (4 * n)) 1 = x 1 := add_zero _
        rw [Both, mem_rect, h₃, h₄, hC]
        omega
    rw [zero_add (across (4 * n)), hz] at h₁
    exact (pr_mono fun ω _ h h' ↦ h h'.symm).trans h₁

/-- **Two directions.** -/
theorem Arms.exists_two {M M' : ℕ → ℕ} {ε : ℕ → ℝ} (h : Arms J hq L M M' ε)
    (hJ : Model J a b c L R) {κ : ℝ} (hκ : 0 < κ) (hglue : Glues J hq κ (8 * L : ℕ) R) :
    ∃ C : ℕ, 56 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ u in atTop, ∃ᶠ n in atTop,
      pr J hq (Both C n) (fun ω ↦ ¬ Big (M u) u (Both C n) 0 (across (4 * n)) ω) ≤ δ ∧
      pr J hq (Both C n) (fun ω ↦ ¬ Big (M u) u (Both C n) 0 (up (n ^ 3)) ω) ≤ δ := by
  obtain ⟨H, hH⟩ : ∃ H, H = 27648 := ⟨_, rfl⟩
  refine ⟨H + 56, by omega, fun δ hδ ↦ ?_⟩
  let g (θ : ℝ) : ℝ := θ + ((2 * H + 2 : ℕ) * (θ + θ) + 4 * ((2 * H + 2 : ℕ) * (θ + θ)) ^ κ)
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have h₁ : ContinuousAt g 0 := by
      refine continuousAt_id.add ((by fun_prop : ContinuousAt (fun θ : ℝ ↦
        ((2 * H + 2 : ℕ) : ℝ) * (θ + θ)) 0).add (continuousAt_const.mul
          (ContinuousAt.rpow_const (f := fun θ : ℝ ↦ ((2 * H + 2 : ℕ) : ℝ) * (θ + θ))
            (by fun_prop) (.inr hκ.le))))
    have h₂ : g 0 = 0 := by
      change 0 + (((2 * H + 2 : ℕ) : ℝ) * (0 + 0) +
        4 * (((2 * H + 2 : ℕ) : ℝ) * (0 + 0)) ^ κ) = 0
      rw [add_zero, mul_zero, Real.zero_rpow hκ.ne', mul_zero, add_zero, add_zero]
    have h₃ := h₁.tendsto
    rwa [h₂] at h₃
  obtain ⟨θ, ⟨h₁, h₂⟩, hθ⟩ : ∃ θ : ℝ, (g θ ≤ δ ∧ θ ≤ δ) ∧ 0 < θ :=
    ((((hg.eventually_le_const hδ).and (eventually_le_nhds hδ)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  filter_upwards [h.exists_vertical hJ hκ hglue hθ, h.uniq, h.side,
    h.tendsto.eventually_le_const hθ] with u hv hU hside hε
  have h8 : Tendsto (fun n : ℕ ↦ 8 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  refine (hv.and_eventually ((h8.eventually hside).and
    (eventually_gt_atTop (2 * M u + M' u + 2 * u + 8 * L + R)))).mono
      fun n ⟨hn, ⟨σ, hσ, hs⟩, hn'⟩ ↦ ?_
  refine ⟨((not_big_both_le hJ.inv hσ).trans (hJ.not_big_post_le hH hσ (h.le u) (h.le' u) hn' hκ.le
    hglue (fun z D hD ↦ (hU z D hD).trans hε) (hn _ le_rfl) (hs.trans hε))).trans h₁, ?_⟩
  have h₃ := pr_not_big_shift (hq := hq) (M := M u) (u := u) hJ.inv 0 (z := 0) (z' := up (n ^ 3))
    (D₀ := Om n) (D := Both (H + 56) n) fun x hx ↦ by
      have h₄ := mem_Om.mp hx
      have h₅ : hgt n = 54 * (n : ℤ) ^ 3 := rfl
      have h₆ := le_cube n
      have h₇ : (0 : ℤ) ≤ H * (n : ℤ) ^ 3 := by positivity
      have hC : ((H + 56 : ℕ) : ℤ) * (n : ℤ) ^ 3 = H * (n : ℤ) ^ 3 + 56 * (n : ℤ) ^ 3 := by
        push_cast
        ring
      rw [add_zero, Both, mem_rect, hC]
      omega
  rw [add_zero, add_zero] at h₃
  exact (h₃.trans (hn _ le_rfl)).trans h₂

end StatMech.FKDomain
