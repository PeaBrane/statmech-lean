module

public import StatMech.FK.Plane.Events

/-!
# A path that ends between two others

In a strip, two paths go from a small box to the right side of the strip. A third path comes from
the left of the strip, avoids a neighborhood of the small box, and ends on the right side between
the ends of the first two paths. Then it comes close to one of them (`cross_window`). The two paths,
the box and some straight lines to the right of the strip form a path from below to above the third
one, so this follows from `exists_near_of_cross`.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.FKDomain

variable {L n u : ℕ} {K Y : Set Pt}

/-- The case of the right side. -/
theorem cross_window_right (hL : 1 ≤ L) (hn : u + 6 * L < n) {H s t : ℤ}
    (hK : ∀ w ∈ K, -n ≤ w 0 ∧ w 0 ≤ n) {a₁ x₁ a₂ x₂ : Pt} (h₁ : Steps L K a₁ x₁)
    (h₂ : Steps L K a₂ x₂) (ha₁ : a₁ ∈ box 0 u) (ha₂ : a₂ ∈ box 0 u) (hK₁ : a₁ ∈ K) (hK₂ : a₂ ∈ K)
    (hx₁ : n - L < x₁ 0) (hx₂ : n - L < x₂ 0) (hs : x₁ 1 ≤ s) (ht : t ≤ x₂ 1) (hs' : -H ≤ x₁ 1)
    (ht' : x₂ 1 ≤ H) (hY : ∀ w ∈ Y, w 0 ≤ n ∧ -H ≤ w 1 ∧ w 1 ≤ H)
    (hYu : ∀ w ∈ Y, w ∉ box 0 (u + 8 * L)) {x y : Pt} (hxy : Steps L Y x y) (hxY : x ∈ Y)
    (hyY : y ∈ Y) (hx : x 0 < -n) (hy : n - L < y 0) (hys : s + 3 * L ≤ y 1)
    (hyt : y 1 + 3 * L ≤ t) : ∃ z ∈ K, ∃ w ∈ Y, ∀ i, |z i - w i| ≤ 8 * L := by
  have hx₁K : x₁ ∈ K := by
    rcases Relation.ReflTransGen.cases_tail h₁ with rfl | ⟨_, _, h⟩
    exacts [hK₁, h.2.1]
  have hx₂K : x₂ ∈ K := by
    rcases Relation.ReflTransGen.cases_tail h₂ with rfl | ⟨_, _, h⟩
    exacts [hK₂, h.2.1]
  set X : ℤ := n + 3 * L with hX
  let lineIn (y₀ : ℤ) : Set Pt := {w | w 1 = y₀ ∧ n - L < w 0 ∧ w 0 ≤ X}
  let low : Set Pt := {w | w 0 = X ∧ w 1 ≤ x₁ 1}
  let high : Set Pt := {w | w 0 = X ∧ x₂ 1 ≤ w 1}
  let P : Set Pt := (K ∪ box 0 u) ∪ ((lineIn (x₁ 1) ∪ lineIn (x₂ 1)) ∪ (low ∪ high))
  let Q : Set Pt := Y ∪ lineIn (y 1)
  have hline (p : Pt) (hp : n - L < p 0) (hp' : p 0 ≤ n) :
      Steps L (lineIn (p 1)) p ![X, p 1] := by
    refine steps_line hL 0 (fun i hi ↦ ?_) fun w hw h₃ h₄ ↦ ?_
    · obtain rfl : i = 1 := by omega
      rfl
    · simp only [Matrix.cons_val_zero] at h₃ h₄
      exact ⟨hw 1 (by decide), by omega, by omega⟩
  have hP : Steps L P ![X, -H - 1] ![X, H] := by
    have e₁ : Steps L P ![X, -H - 1] ![X, x₁ 1] := by
      refine steps_line hL 1 (fun i hi ↦ ?_) fun w hw h₃ h₄ ↦ .inr (.inr (.inl ?_))
      · obtain rfl : i = 0 := by omega
        rfl
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₃ h₄
        exact ⟨hw 0 (by decide), by omega⟩
    have e₂ : Steps L P ![X, x₁ 1] x₁ :=
      (hline x₁ hx₁ (hK _ hx₁K).2).symm.mono fun w hw ↦ .inr (.inl (.inl hw))
    have e₃ : Steps L P x₁ a₁ := h₁.symm.mono fun w hw ↦ .inl (.inl hw)
    have e₄ : Steps L P a₁ a₂ := (steps_box hL ha₁ ha₂).mono fun w hw ↦ .inl (.inr hw)
    have e₅ : Steps L P a₂ x₂ := h₂.mono fun w hw ↦ .inl (.inl hw)
    have e₆ : Steps L P x₂ ![X, x₂ 1] :=
      (hline x₂ hx₂ (hK _ hx₂K).2).mono fun w hw ↦ .inr (.inl (.inr hw))
    have e₇ : Steps L P ![X, x₂ 1] ![X, H] := by
      refine steps_line hL 1 (fun i hi ↦ ?_) fun w hw h₃ h₄ ↦ .inr (.inr (.inr ?_))
      · obtain rfl : i = 0 := by omega
        rfl
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₃ h₄
        exact ⟨hw 0 (by decide), by omega⟩
    exact (((((e₁.trans e₂).trans e₃).trans e₄).trans e₅).trans e₆).trans e₇
  have hQ : Steps L Q x ![X, y 1] := (Steps.mono (T := Q) (fun w hw ↦ .inl hw) hxy).trans
    (Steps.mono (T := Q) (fun w hw ↦ .inr hw) (hline y hy (hY y hyY).1))
  have hleft : ∀ p ∈ P, x 0 < p 0 := fun p hp ↦ by
    rcases hp with (hp | hp) | ((⟨hp₁, hp₂, hp₃⟩ | ⟨hp₁, hp₂, hp₃⟩) | (⟨hp₁, -⟩ | ⟨hp₁, -⟩))
    · have := (hK p hp).1
      omega
    · have h₃ := abs_le.mp (mem_box.mp hp 0)
      simp only [Pi.zero_apply] at h₃
      omega
    all_goals omega
  have hright : ∀ p ∈ P, p 0 ≤ X := fun p hp ↦ by
    rcases hp with (hp | hp) | ((⟨hp₁, hp₂, hp₃⟩ | ⟨hp₁, hp₂, hp₃⟩) | (⟨hp₁, -⟩ | ⟨hp₁, -⟩))
    · have := (hK p hp).2
      omega
    · have h₃ := abs_le.mp (mem_box.mp hp 0)
      simp only [Pi.zero_apply] at h₃
      omega
    all_goals omega
  have hbelow : ∀ w ∈ Q, -H - 1 < w 1 := fun w hw ↦ by
    rcases hw with hw | ⟨hw₁, -⟩
    · have := hY w hw
      omega
    · have := hY y hyY
      omega
  have habove : ∀ w ∈ Q, w 1 ≤ H := fun w hw ↦ by
    rcases hw with hw | ⟨hw₁, -⟩
    · exact (hY w hw).2.2
    · rw [hw₁]
      exact (hY y hyY).2.2
  obtain ⟨p, hp, w, hw, hpw⟩ := exists_near_of_cross hP hQ
    (.inr (.inr (.inl ⟨rfl, by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega⟩)))
    (.inl hxY) hleft hright hbelow habove
  have hpw₀ := abs_le.mp (hpw 0)
  have hpw₁ := abs_le.mp (hpw 1)
  have near {z w' : Pt} (hz : z ∈ K) (hw' : w' ∈ Y) (h₃ : -(8 * L : ℤ) ≤ z 0 - w' 0)
      (h₄ : z 0 - w' 0 ≤ 8 * L) (h₅ : -(8 * L : ℤ) ≤ z 1 - w' 1) (h₆ : z 1 - w' 1 ≤ 8 * L) :
      ∃ z ∈ K, ∃ w ∈ Y, ∀ i, |z i - w i| ≤ 8 * L :=
    ⟨z, hz, w', hw', Fin.forall_fin_two.mpr ⟨abs_le.mpr ⟨h₃, h₄⟩, abs_le.mpr ⟨h₅, h₆⟩⟩⟩
  have hyn := (hY y hyY).1
  have hx₁n := (hK _ hx₁K).2
  have hx₂n := (hK _ hx₂K).2
  rcases hw with hw | ⟨hw₁, hw₂, hw₃⟩
  · have hwn := (hY w hw).1
    rcases hp with (hp | hp) | ((⟨hp₁, hp₂, hp₃⟩ | ⟨hp₁, hp₂, hp₃⟩) | (⟨hp₁, -⟩ | ⟨hp₁, -⟩))
    · exact near hp hw (by omega) (by omega) (by omega) (by omega)
    · refine absurd ?_ (hYu w hw)
      have h₃ := abs_le.mp (mem_box.mp hp 0)
      have h₄ := abs_le.mp (mem_box.mp hp 1)
      simp only [Pi.zero_apply] at h₃ h₄
      rw [mem_box, Fin.forall_fin_two, abs_le, abs_le]
      simp only [Pi.zero_apply]
      push_cast
      omega
    · exact near hx₁K hw (by omega) (by omega) (by omega) (by omega)
    · exact near hx₂K hw (by omega) (by omega) (by omega) (by omega)
    · omega
    · omega
  · rcases hp with (hp | hp) | ((⟨hp₁, hp₂, hp₃⟩ | ⟨hp₁, hp₂, hp₃⟩) | (⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩))
    · exact near hp hyY (by omega) (by omega) (by omega) (by omega)
    · have h₃ := abs_le.mp (mem_box.mp hp 0)
      simp only [Pi.zero_apply] at h₃
      omega
    all_goals omega

/-- The reflection of the first coordinate for `σ = -1`, and the identity for `σ = 1`. -/
def turn (σ : ℤ) (x : Pt) : Pt := ![σ * x 0, x 1]

theorem turn_sub {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x y : Pt) (i : Fin 2) :
    |turn σ x i - turn σ y i| = |x i - y i| := by
  fin_cases i
  · change |σ * x 0 - σ * y 0| = |x 0 - y 0|
    rw [← mul_sub, abs_mul]
    rcases hσ with rfl | rfl <;> simp
  · rfl

theorem Steps.turn {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {S : Set Pt} {x y : Pt} (h : Steps L S x y) :
    Steps L (turn σ '' S) (turn σ x) (turn σ y) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    exact ih.tail ⟨⟨_, h.1, rfl⟩, ⟨_, h.2.1, rfl⟩, fun i ↦ (turn_sub hσ _ _ i).trans_le (h.2.2 i)⟩

theorem turn_mem_box {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x : Pt} : turn σ x ∈ box 0 u ↔ x ∈ box 0 u := by
  rw [mem_box, mem_box]
  refine forall_congr' fun i ↦ ?_
  have h := turn_sub hσ x 0 i
  have h₀ : FKDomain.turn σ 0 i = 0 := by
    fin_cases i
    · exact mul_zero σ
    · rfl
  rw [h₀] at h
  rw [Pi.zero_apply, h, Pi.zero_apply]

/-- **A path that ends between two others** comes close to one of them. The side is given by the
sign `σ`. -/
theorem cross_window {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hL : 1 ≤ L) (hn : u + 6 * L < n) {H s t : ℤ}
    (hK : ∀ w ∈ K, -n ≤ σ * w 0 ∧ σ * w 0 ≤ n) {a₁ x₁ a₂ x₂ : Pt} (h₁ : Steps L K a₁ x₁)
    (h₂ : Steps L K a₂ x₂) (ha₁ : a₁ ∈ box 0 u) (ha₂ : a₂ ∈ box 0 u) (hK₁ : a₁ ∈ K) (hK₂ : a₂ ∈ K)
    (hx₁ : n - L < σ * x₁ 0) (hx₂ : n - L < σ * x₂ 0) (hs : x₁ 1 ≤ s) (ht : t ≤ x₂ 1)
    (hs' : -H ≤ x₁ 1) (ht' : x₂ 1 ≤ H) (hY : ∀ w ∈ Y, σ * w 0 ≤ n ∧ -H ≤ w 1 ∧ w 1 ≤ H)
    (hYu : ∀ w ∈ Y, w ∉ box 0 (u + 8 * L)) {x y : Pt} (hxy : Steps L Y x y) (hxY : x ∈ Y)
    (hyY : y ∈ Y) (hx : σ * x 0 < -n) (hy : n - L < σ * y 0) (hys : s + 3 * L ≤ y 1)
    (hyt : y 1 + 3 * L ≤ t) : ∃ z ∈ K, ∃ w ∈ Y, ∀ i, |z i - w i| ≤ 8 * L := by
  obtain ⟨_, ⟨z, hz, rfl⟩, _, ⟨w, hw, rfl⟩, h⟩ := cross_window_right (K := turn σ '' K)
    (Y := turn σ '' Y) hL hn (by rintro _ ⟨w, hw, rfl⟩; exact hK w hw) (h₁.turn hσ) (h₂.turn hσ)
    ((turn_mem_box hσ).mpr ha₁) ((turn_mem_box hσ).mpr ha₂) ⟨_, hK₁, rfl⟩ ⟨_, hK₂, rfl⟩ hx₁ hx₂
    hs ht hs' ht' (by rintro _ ⟨w, hw, rfl⟩; exact hY w hw)
    (by rintro _ ⟨w, hw, rfl⟩ h; exact hYu w hw ((turn_mem_box hσ).mp h)) (hxy.turn hσ)
    ⟨_, hxY, rfl⟩ ⟨_, hyY, rfl⟩ hx hy hys hyt
  exact ⟨z, hz, w, hw, fun i ↦ (turn_sub hσ z w i).symm.trans_le (h i)⟩

end StatMech.FKDomain
