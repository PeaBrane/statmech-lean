module

public import StatMech.FK.Tiles.Winding
import Mathlib.Tactic.LinearCombination

/-!
# Strings in the plane

A string is an antisymmetric function of the sides, and its charges are its ends. The sum of the
strings which a strand crosses is the difference of a potential, up to the charges that the strand
goes around.

* `exists_potential`.
* `Loop.sum_string`: a simple closed strand around at most one charge.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tiles

theorem exists_antidiff (g : ℤ → ℝ) : ∃ G : ℤ → ℝ, ∀ x, G x = G (x - 1) + g x := by
  refine ⟨fun x ↦ ∑ i ∈ range x.toNat, g (i + 1) - ∑ i ∈ range (-x).toNat, g (-i), fun x ↦ ?_⟩
  rcases le_or_gt x 0 with h | h
  · have e₁ : (-(x - 1)).toNat = (-x).toNat + 1 := by omega
    have e₂ : x.toNat = 0 := by omega
    have e₃ : (x - 1).toNat = 0 := by omega
    have e₄ : -(((-x).toNat : ℕ) : ℤ) = x := by omega
    simp only [e₁, e₂, e₃, sum_range_succ, e₄]
    simp
  · have e₁ : x.toNat = (x - 1).toNat + 1 := by omega
    have e₂ : (-x).toNat = 0 := by omega
    have e₃ : (-(x - 1)).toNat = 0 := by omega
    have e₄ : (((x - 1).toNat : ℕ) : ℤ) + 1 = x := by omega
    simp only [e₁, e₂, e₃, sum_range_succ, e₄]
    simp

section Antidiff

variable {g G : ℤ → ℝ}

theorem antidiff_sub (h : ∀ x, G x = G (x - 1) + g x) {a x : ℤ} (hx : a ≤ x) :
    G x - G a = ∑ y ∈ Ioc a x, g y := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = a + m := ⟨(x - a).toNat, by omega⟩
  clear hx
  induction m with
  | zero => simp
  | succ m ih =>
    have : Ioc a (a + (m + 1 : ℕ)) = insert (a + (m + 1 : ℕ)) (Ioc a (a + m)) := by
      ext y; simp only [mem_Ioc, mem_insert]; push_cast; omega
    rw [this, sum_insert (by simp), ← ih, h (a + (m + 1 : ℕ)),
      show a + ((m + 1 : ℕ) : ℤ) - 1 = a + m by push_cast; ring]
    ring

theorem antidiff_const (h : ∀ x, G x = G (x - 1) + g x) {a c : ℤ}
    (hz : ∀ x, min a c < x → x ≤ max a c → g x = 0) : G a = G c := by
  rcases le_total a c with hx | hx
  · have := antidiff_sub h hx
    rw [sum_eq_zero fun y hy ↦ hz y (by rw [min_eq_left hx]; exact (mem_Ioc.1 hy).1)
      (by rw [max_eq_right hx]; exact (mem_Ioc.1 hy).2)] at this
    linarith
  · have := antidiff_sub h hx
    rw [sum_eq_zero fun y hy ↦ hz y (by rw [min_eq_right hx]; exact (mem_Ioc.1 hy).1)
      (by rw [max_eq_left hx]; exact (mem_Ioc.1 hy).2)] at this
    linarith

end Antidiff

/-- The total angle of the strings which start at the corner `w`. -/
def chargeAt (s : ℤ × ℤ → Fin 4 → ℝ) (w : ℤ × ℤ) : ℝ :=
  s (w.1, w.2 - 1) 1 + s w 2 + s (w.1 - 1, w.2) 3 + s (w.1 - 1, w.2 - 1) 0

variable {s : ℤ × ℤ → Fin 4 → ℝ}

/-- A potential of the strings, with a cut to the east of every charge, for charges to the east of
the column `a`. -/
theorem exists_potential (hs : ∀ t q, s (t + dir q) (q + 2) = -s t q) (a : ℤ) :
    ∃ (φ : ℤ × ℤ → ℝ) (K : ℤ → ℤ → ℝ), (∀ y x, K y x = K y (x - 1) + chargeAt s (x, y)) ∧
      (∀ x y, φ (x, y) = φ (x - 1, y) + s (x - 1, y) 0) ∧
      ∀ x y, s (x, y - 1) 1 = φ (x, y) - φ (x, y - 1) + (K y x - K y a) := by
  choose I hI using fun y : ℤ ↦ exists_antidiff fun x ↦ s (x - 1, y) 0
  choose K hK using fun y : ℤ ↦ exists_antidiff fun x ↦ chargeAt s (x, y)
  obtain ⟨V, hV⟩ := exists_antidiff fun y ↦ s (a, y - 1) 1
  refine ⟨fun t ↦ V t.2 + I t.2 t.1 - I t.2 a, K, hK, fun x y ↦ by simp only; rw [hI y x]; ring,
    fun x y ↦ ?_⟩
  have key := antidiff_const (g := fun _ ↦ 0) (a := x) (c := a) (G := fun x ↦ s (x, y - 1) 1 -
    (I y x - I (y - 1) x) - K y x) (fun x ↦ by
      have e₁ := hs (x - 1, y) 0
      have e₂ := hs (x - 1, y - 1) 1
      have e₃ : ((x - 1, y) : ℤ × ℤ) + dir 0 = (x, y) := Prod.ext (by simp [dir]) (by simp [dir])
      have e₄ : ((x - 1, y - 1) : ℤ × ℤ) + dir 1 = (x - 1, y) :=
        Prod.ext (by simp [dir]) (by simp [dir])
      rw [e₃, show (0 : Fin 4) + 2 = 2 from rfl] at e₁
      rw [e₄, show (1 : Fin 4) + 2 = 3 from rfl] at e₂
      rw [hI y x, hI (y - 1) x, hK y x, chargeAt]
      rw [e₁, e₂]
      ring) fun _ _ _ ↦ rfl
  simp only at key ⊢
  have := hV y
  linarith

variable {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool}

/-- A step of a strand in the potential: the strings on the side `j + 1`. -/
theorem Walk.string_step (h : Walk A d b) (hs : ∀ t q, s (t + dir q) (q + 2) = -s t q) {a : ℤ}
    {φ : ℤ × ℤ → ℝ} {K : ℤ → ℤ → ℝ} (h₁ : ∀ x y, φ (x, y) = φ (x - 1, y) + s (x - 1, y) 0)
    (h₂ : ∀ x y, s (x, y - 1) 1 = φ (x, y) - φ (x, y - 1) + (K y x - K y a)) (j : ℕ) :
    ((dir (d (j + 1))).2 = 0 ∧ s (A j) (ex (b j) (d j)) = φ (A (j + 1)) - φ (A j)) ∨
      ∃ x y, mid (A (j + 1)) (d (j + 1)) = (2 * x, 2 * y - 1) ∧ (A (j + 1)).1 = x ∧
        s (A j) (ex (b j) (d j)) = φ (A (j + 1)) - φ (A j) +
          (-(dir (d (j + 1))).2 : ℤ) * (K y x - K y a) := by
  have e : ex (b j) (d j) = d (j + 1) + 2 := by
    rw [(h j).2, add_assoc]
    simp
  rw [e, h.prev j]
  generalize A (j + 1) = t
  generalize d (j + 1) = q
  obtain ⟨x, y⟩ := t
  rw [hs]
  rcases dir_cases q with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
  · left
    have := h₁ (x + 1) y
    rw [add_sub_cancel_right] at this
    simp only [e, Prod.mk_add_mk, add_zero, true_and]
    linarith
  · right
    have := h₂ x (y + 1)
    rw [add_sub_cancel_right] at this
    refine ⟨x, y + 1, by rw [mid, e]; exact Prod.ext (by simp) (by simp only; ring), rfl, ?_⟩
    simp only [e, Prod.mk_add_mk, add_zero]
    push_cast
    linarith
  · left
    have h' := hs (x, y) 2
    have := h₁ x y
    rw [show (2 : Fin 4) + 2 = 0 from rfl, e] at h'
    simp only [Prod.mk_add_mk, add_zero, ← sub_eq_add_neg] at h'
    simp only [e, Prod.mk_add_mk, add_zero, true_and, ← sub_eq_add_neg]
    linarith
  · right
    have h' := hs (x, y) 3
    have := h₂ x y
    rw [show (3 : Fin 4) + 2 = 1 from rfl, e] at h'
    simp only [Prod.mk_add_mk, add_zero, ← sub_eq_add_neg] at h'
    refine ⟨x, y, by rw [mid, e]; exact Prod.ext (by simp) (by simp only; ring), rfl, ?_⟩
    simp only [e, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg]
    push_cast
    linarith

/-- The strings which an open strand crosses, if it goes around no charge. -/
theorem Walk.sum_string (h : Walk A d b) {a : ℤ} {φ : ℤ × ℤ → ℝ} {K : ℤ → ℤ → ℝ}
    (hs : ∀ t q, s (t + dir q) (q + 2) = -s t q)
    (h₀ : ∀ y x, K y x = K y (x - 1) + chargeAt s (x, y))
    (h₁ : ∀ x y, φ (x, y) = φ (x - 1, y) + s (x - 1, y) 0)
    (h₂ : ∀ x y, s (x, y - 1) 1 = φ (x, y) - φ (x, y - 1) + (K y x - K y a)) {n : ℕ}
    (hz : ∀ j < n, ∀ x y, mid (A (j + 1)) (d (j + 1)) = (2 * x, 2 * y - 1) →
      ∀ x', min x a < x' → x' ≤ max x a → chargeAt s (x', y) = 0) :
    ∑ j ∈ range n, s (A j) (ex (b j) (d j)) = φ (A n) - φ (A 0) := by
  rw [← sum_range_sub (fun j ↦ φ (A j))]
  refine sum_congr rfl fun j hj ↦ ?_
  rcases h.string_step hs h₁ h₂ j with ⟨-, e⟩ | ⟨x, y, e₁, -, e⟩
  · exact e
  · rw [e, antidiff_const (h₀ y) (hz j (mem_range.1 hj) x y e₁)]
    ring

private theorem exists_box (f : ℕ → ℤ) (n : ℕ) : ∃ a c, ∀ j < n, a < f j ∧ f j < c := by
  refine ⟨-∑ j ∈ range n, |f j| - 1, ∑ j ∈ range n, |f j| + 1, fun j hj ↦ ?_⟩
  have := single_le_sum (f := fun j ↦ |f j|) (fun j _ ↦ abs_nonneg _) (mem_range.2 hj)
  have h₁ := neg_abs_le (f j)
  have h₂ := le_abs_self (f j)
  constructor <;> linarith

/-- **The strings which a simple closed strand crosses**, if it goes around at most one charge. -/
theorem Loop.sum_string {n : ℕ} (h : Loop A d b n)
    (hs : ∀ t q, s (t + dir q) (q + 2) = -s t q) {v : ℤ × ℤ}
    (hv : ∀ w, wind A d (range n) (corner w) ≠ 0 → chargeAt s w ≠ 0 → w = v) :
    ∑ j ∈ range n, s (A j) (ex (b j) (d j)) =
      wind A d (range n) (corner v) * chargeAt s v := by
  obtain ⟨a, a', ha⟩ := exists_box (fun j ↦ (A j).1) n
  obtain ⟨c, c', hc⟩ := exists_box (fun j ↦ (A j).2) n
  obtain ⟨φ, K, h₀, h₁, h₂⟩ := exists_potential hs a
  set B : Finset (ℤ × ℤ) := Ioc a a' ×ˢ Ioc c c' with hB
  have hbox : ∀ j, a < (A j).1 ∧ (A j).1 < a' ∧ c < (A j).2 ∧ (A j).2 < c' := fun j ↦ by
    obtain ⟨i, hi, -, e⟩ := h.mid_mod j
    rw [e]
    exact ⟨(ha i hi).1, (ha i hi).2, (hc i hi).1, (hc i hi).2⟩
  have hstep : ∀ j, s (A j) (ex (b j) (d j)) = φ (A (j + 1)) - φ (A j) + ∑ w ∈ B,
      (if OnRay (corner w) (mid (A (j + 1)) (d (j + 1))) then -(dir (d (j + 1))).2 else 0 : ℤ) *
        chargeAt s w := by
    intro j
    rcases h.walk.string_step hs h₁ h₂ j with ⟨e₀, e⟩ | ⟨x, y, e₁, e₂, e⟩
    · rw [e, e₀]
      simp
    · obtain ⟨b₁, b₂, b₃, b₄⟩ := hbox (j + 1)
      have b₅ : c < y ∧ y ≤ c' := by
        obtain ⟨x', -, ⟨-, e'⟩ | ⟨-, e'⟩⟩ := mid_even (y := y) (congrArg Prod.snd e₁) <;>
          rw [e'] at b₃ b₄ <;> simp only at b₃ b₄ <;> omega
      rw [e, antidiff_sub (h₀ y) (by omega : a ≤ x)]
      congr 1
      rw [mul_sum]
      have hsub : (Ioc a x).image (fun x' ↦ (x', y)) ⊆ B := by
        intro w hw
        obtain ⟨x', hx', rfl⟩ := mem_image.1 hw
        rw [mem_Ioc] at hx'
        exact mem_product.2 ⟨mem_Ioc.2 ⟨hx'.1, by simp only; omega⟩, mem_Ioc.2 b₅⟩
      rw [← sum_subset hsub, sum_image fun _ _ _ _ e ↦ (Prod.ext_iff.1 e).1]
      · refine sum_congr rfl fun x' hx' ↦ ?_
        rw [mem_Ioc] at hx'
        rw [ite_eq_left]
        rw [e₁]
        exact ⟨rfl, by simp only [corner]; omega⟩
      · intro w hw hn
        rw [ite_eq_right, Int.cast_zero, zero_mul]
        intro o
        rw [e₁] at o
        have o₁ := o.1
        have o₂ := o.2
        simp only [corner] at o₁ o₂
        refine hn (mem_image.2 ⟨w.1, mem_Ioc.2 ⟨(mem_Ioc.1 (mem_product.1 hw).1).1, by omega⟩, ?_⟩)
        exact Prod.ext rfl (by simp only; omega)
  have hn : A n = A 0 := by simpa using (h.per 0).1
  rw [sum_congr rfl fun j _ ↦ hstep j, sum_add_distrib, sum_range_sub (fun j ↦ φ (A j)), hn,
    sub_self, zero_add, sum_comm]
  have hw : ∀ w, ∑ j ∈ range n, (((if OnRay (corner w) (mid (A (j + 1)) (d (j + 1))) then
      -(dir (d (j + 1))).2 else 0 : ℤ) : ℝ) * chargeAt s w) =
        wind A d (range n) (corner w) * chargeAt s w := fun w ↦ by
    rw [h.wind_eq, wind, sum_Ico_eq_sum_range, ← sum_mul, Int.cast_sum]
    congr 1
    refine sum_congr (by simp) fun j _ ↦ by rw [add_comm]
  rw [sum_congr rfl fun w _ ↦ hw w]
  refine sum_eq_single v (fun w _ hne ↦ ?_) fun hv' ↦ ?_
  · by_contra hc
    obtain ⟨c₁, c₂⟩ := mul_ne_zero_iff.1 hc
    exact hne (hv w (by exact_mod_cast c₁) c₂)
  · by_contra hc'
    have c₁ : wind A d (range n) (corner v) ≠ 0 := by
      exact_mod_cast (mul_ne_zero_iff.1 hc').1
    obtain ⟨⟨i₁, -, g₁⟩, ⟨i₂, -, g₂⟩, ⟨i₃, -, g₃⟩, ⟨i₄, -, g₄⟩⟩ := h.exists_of_wind_ne c₁
    have q₁ := hbox i₁
    have q₂ := hbox i₂
    have q₃ := hbox i₃
    have q₄ := hbox i₄
    exact hv' (mem_product.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, mem_Ioc.2 ⟨by omega, by omega⟩⟩)

end StatMech.Tiles
