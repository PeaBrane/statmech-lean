module

public import StatMech.Percolation.Excess.Clusters
public import StatMech.Percolation.Excess.Defs

/-!
# Chains of nested blocks

The block `seg o n` is `{o, …, o + n - 1}`, as a set of points of `{0, …, N - 1}`. A set `S` of
points divides a block, relative to the set `F` and its density `ϑ`, if `F ∩ S` and `F \ S` both
have at least `ϑ n / 25` points in the block. If the quarters of a block have the right number of
points of `F`, then a set that divides the block also divides its left half, its right half or the
half in the middle (`Divides.exists_half`). So it divides all the blocks of a chain (`exists_word`).

* `start`, `len`: the first point and the length of the blocks of a chain.
* `Regular`: the dyadic subintervals of a block have the right number of points of `F`.
* `exists_divides`: if no cluster has more than half of the points of `F` in both halves, then a
  union of clusters divides the block.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Excess
namespace Chain

variable {N : ℕ}

/-- The block `{o, …, o + n - 1}`. -/
def seg (N o n : ℕ) : Finset (Fin N) := {x | o ≤ (x : ℕ) ∧ (x : ℕ) < o + n}

/-- The number of points of `A` in a block. -/
def cnt (A : Finset (Fin N)) (o n : ℕ) : ℝ := #(A ∩ seg N o n)

theorem mem_seg {o n : ℕ} {x : Fin N} : x ∈ seg N o n ↔ o ≤ (x : ℕ) ∧ (x : ℕ) < o + n := by
  simp [seg]

theorem card_seg_le (o n : ℕ) : #(seg N o n) ≤ n := by
  calc #(seg N o n) = #((seg N o n).map Fin.valEmbedding) := (card_map _).symm
    _ ≤ #(Ico o (o + n)) := card_le_card fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
        exact mem_Ico.mpr (mem_seg.mp hx)
    _ = n := by simp

theorem cnt_nonneg (A : Finset (Fin N)) (o n : ℕ) : 0 ≤ cnt A o n := Nat.cast_nonneg _

theorem cnt_le (A : Finset (Fin N)) (o n : ℕ) : cnt A o n ≤ n :=
  Nat.cast_le.mpr ((card_le_card inter_subset_right).trans (card_seg_le o n))

theorem cnt_mono {A B : Finset (Fin N)} (h : A ⊆ B) (o n : ℕ) : cnt A o n ≤ cnt B o n :=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter_right h))

theorem seg_add (o n n' : ℕ) : seg N o (n + n') = seg N o n ∪ seg N (o + n) n' := by
  ext x
  simp only [mem_union, mem_seg]
  omega

theorem cnt_add (A : Finset (Fin N)) (o n n' : ℕ) :
    cnt A o (n + n') = cnt A o n + cnt A (o + n) n' := by
  rw [cnt, cnt, cnt, ← Nat.cast_add, seg_add, inter_union_distrib_left, card_union_of_disjoint]
  refine disjoint_left.mpr fun x hx hx' ↦ ?_
  have h₁ := mem_seg.mp (mem_inter.mp hx).2
  have h₂ := mem_seg.mp (mem_inter.mp hx').2
  omega

theorem cnt_inter_add_sdiff (F S : Finset (Fin N)) (o n : ℕ) :
    cnt (F ∩ S) o n + cnt (F \ S) o n = cnt F o n := by
  rw [cnt, cnt, cnt, ← Nat.cast_add, ← card_union_of_disjoint, ← union_inter_distrib_right,
    union_comm, sdiff_union_inter]
  exact (disjoint_sdiff_inter F S).symm.mono inter_subset_left inter_subset_left

variable {F S : Finset (Fin N)} {ϑ : ℝ}

/-- The set `S` divides the block. -/
def Divides (F S : Finset (Fin N)) (ϑ : ℝ) (o n : ℕ) : Prop :=
  ϑ / 25 * n ≤ cnt (F ∩ S) o n ∧ ϑ / 25 * n ≤ cnt (F \ S) o n

/-- A set that divides a block divides one of its three halves. -/
theorem Divides.exists_half {o h : ℕ} (hd : Divides F S ϑ o (4 * h))
    (hq : ∀ j < 4, 99 / 100 * (ϑ * h) ≤ cnt F (o + j * h) h) :
    ∃ j : Fin 3, Divides F S ϑ (o + j * h) (2 * h) := by
  have hsplit (A : Finset (Fin N)) (o : ℕ) : cnt A o (2 * h) = cnt A o h + cnt A (o + h) h := by
    rw [two_mul, cnt_add]
  have hfour (A : Finset (Fin N)) : cnt A o (4 * h) =
      cnt A (o + 0 * h) h + cnt A (o + 1 * h) h + (cnt A (o + 2 * h) h + cnt A (o + 3 * h) h) := by
    rw [show 4 * h = 2 * h + 2 * h by ring, cnt_add, hsplit, hsplit]
    ring_nf
  have hsum (j : ℕ) := cnt_inter_add_sdiff F S (o + j * h) h
  have h₀ := hq 0 (by norm_num)
  have h₁ := hq 1 (by norm_num)
  have h₂ := hq 2 (by norm_num)
  have h₃ := hq 3 (by norm_num)
  rw [← hsum] at h₀ h₁ h₂ h₃
  obtain ⟨d₁, d₂⟩ := hd
  rw [hfour] at d₁ d₂
  push_cast at d₁ d₂
  have hpos (A : Finset (Fin N)) (j : ℕ) := cnt_nonneg A (o + j * h) h
  have a₀ := hpos (F ∩ S) 0
  have a₁ := hpos (F ∩ S) 1
  have a₂ := hpos (F ∩ S) 2
  have a₃ := hpos (F ∩ S) 3
  have b₀ := hpos (F \ S) 0
  have b₁ := hpos (F \ S) 1
  have b₂ := hpos (F \ S) 2
  have b₃ := hpos (F \ S) 3
  have e₀ (A : Finset (Fin N)) : cnt A (o + 0 * h) (2 * h) =
      cnt A (o + 0 * h) h + cnt A (o + 1 * h) h := by
    rw [hsplit]
    ring_nf
  have e₁ (A : Finset (Fin N)) : cnt A (o + 1 * h) (2 * h) =
      cnt A (o + 1 * h) h + cnt A (o + 2 * h) h := by
    rw [hsplit]
    ring_nf
  have e₂ (A : Finset (Fin N)) : cnt A (o + 2 * h) (2 * h) =
      cnt A (o + 2 * h) h + cnt A (o + 3 * h) h := by
    rw [hsplit]
    ring_nf
  by_contra! hn
  have n₀ := hn 0
  have n₁ := hn 1
  have n₂ := hn 2
  simp only [Divides, not_and_or, not_le] at n₀ n₁ n₂
  change cnt _ (o + 0 * h) _ < _ ∨ cnt _ (o + 0 * h) _ < _ at n₀
  change cnt _ (o + 1 * h) _ < _ ∨ cnt _ (o + 1 * h) _ < _ at n₁
  change cnt _ (o + 2 * h) _ < _ ∨ cnt _ (o + 2 * h) _ < _ at n₂
  rw [e₀, e₀] at n₀
  rw [e₁, e₁] at n₁
  rw [e₂, e₂] at n₂
  push_cast at n₀ n₁ n₂
  rcases n₀ with n₀ | n₀ <;> rcases n₂ with n₂ | n₂ <;> rcases n₁ with n₁ | n₁ <;> linarith

/-! ### Chains -/

/-- The length of the blocks with index `b` in a chain. -/
def len (m Γ b : ℕ) : ℕ := m * 2 ^ (Γ + 1 - b)

/-- The first points of the blocks of a chain. The digit `w b` is `0` for the left half, `1` for
the half in the middle and `2` for the right half. -/
def start (m Γ c : ℕ) (w : ℕ → Fin 3) : ℕ → ℕ
  | 0 => c
  | b + 1 => start m Γ c w b + w b * (m * 2 ^ (Γ - 1 - b))

variable {m Γ c : ℕ} {w w' : ℕ → Fin 3}

theorem start_congr {b : ℕ} (h : ∀ i < b, w i = w' i) : start m Γ c w b = start m Γ c w' b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [start, start, ih fun i hi ↦ h i (hi.trans b.lt_succ_self), h b b.lt_succ_self]

theorem len_eq {b : ℕ} (hb : b < Γ) : len m Γ b = 4 * (m * 2 ^ (Γ - 1 - b)) := by
  rw [len, show Γ + 1 - b = Γ - 1 - b + 2 by omega, pow_add]
  ring

theorem len_eq_two {b : ℕ} (hb : b < Γ) : len m Γ b = m * 2 ^ (Γ - b) + m * 2 ^ (Γ - b) := by
  rw [len, show Γ + 1 - b = Γ - b + 1 by omega, pow_add]
  ring

theorem len_succ {b : ℕ} (hb : b < Γ) : len m Γ (b + 1) = 2 * (m * 2 ^ (Γ - 1 - b)) := by
  rw [len, show Γ + 1 - (b + 1) = Γ - 1 - b + 1 by omega, pow_add]
  ring

/-- The blocks of a chain are nested. -/
theorem start_succ {b : ℕ} (hb : b < Γ) : start m Γ c w b ≤ start m Γ c w (b + 1) ∧
    start m Γ c w (b + 1) + len m Γ (b + 1) ≤ start m Γ c w b + len m Γ b := by
  have h : (w b : ℕ) * (m * 2 ^ (Γ - 1 - b)) ≤ 2 * (m * 2 ^ (Γ - 1 - b)) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [start, len_eq hb, len_succ hb]
  constructor <;> omega

theorem start_bounds {b : ℕ} (hb : b ≤ Γ) : c ≤ start m Γ c w b ∧
    start m Γ c w b + len m Γ b ≤ c + len m Γ 0 := by
  induction b with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ b ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    obtain ⟨h₃, h₄⟩ := start_succ (m := m) (c := c) (w := w) (show b < Γ by omega)
    exact ⟨h₁.trans h₃, h₄.trans h₂⟩

/-- The first point of a block is a multiple of half its length. -/
theorem start_eq {b : ℕ} (hb : b ≤ Γ) : ∃ r, start m Γ c w b = c + r * (m * 2 ^ (Γ - b)) := by
  induction b with
  | zero => exact ⟨0, by simp [start]⟩
  | succ b ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    refine ⟨2 * r + w b, ?_⟩
    rw [start, hr, show Γ - (b + 1) = Γ - 1 - b by omega, show Γ - b = Γ - 1 - b + 1 by omega,
      pow_succ]
    ring

/-- The dyadic subintervals of the block, with lengths from `m` to half the length of the block,
have the right number of points of `F`, up to one percent. -/
def Regular (F : Finset (Fin N)) (ϑ : ℝ) (m Γ c : ℕ) : Prop :=
  ∀ j ≤ Γ, ∀ r < 2 ^ (Γ + 1 - j),
    |cnt F (c + r * (m * 2 ^ j)) (m * 2 ^ j) - ϑ * (m * 2 ^ j : ℕ)| ≤ ϑ * (m * 2 ^ j : ℕ) / 100

theorem Regular.bounds (h : Regular F ϑ m Γ c) (hm : 0 < m) {j r : ℕ} (hj : j ≤ Γ)
    (hr : r * (m * 2 ^ j) + m * 2 ^ j ≤ len m Γ 0) :
    99 / 100 * (ϑ * (m * 2 ^ j : ℕ)) ≤ cnt F (c + r * (m * 2 ^ j)) (m * 2 ^ j) ∧
      cnt F (c + r * (m * 2 ^ j)) (m * 2 ^ j) ≤ 101 / 100 * (ϑ * (m * 2 ^ j : ℕ)) := by
  have hr' : r < 2 ^ (Γ + 1 - j) := by
    have h₁ : len m Γ 0 = 2 ^ (Γ + 1 - j) * (m * 2 ^ j) := by
      rw [len, Nat.sub_zero, show Γ + 1 = Γ + 1 - j + j by omega, pow_add,
        show Γ + 1 - j + j - j = Γ + 1 - j by omega]
      ring
    have h₂ : (r + 1) * (m * 2 ^ j) ≤ 2 ^ (Γ + 1 - j) * (m * 2 ^ j) := by
      rw [← h₁]
      linarith
    exact Nat.le_of_mul_le_mul_right h₂ (by positivity)
  have := abs_le.mp (h j hj r hr')
  constructor <;> linarith [this.1, this.2]

/-- The halves of the blocks of a chain have the right number of points. -/
theorem Regular.half (h : Regular F ϑ m Γ c) (hm : 0 < m) {b : ℕ} (hb : b < Γ) {i : ℕ}
    (hi : i < 2) :
    99 / 100 * (ϑ * (m * 2 ^ (Γ - b) : ℕ)) ≤
        cnt F (start m Γ c w b + i * (m * 2 ^ (Γ - b))) (m * 2 ^ (Γ - b)) ∧
      cnt F (start m Γ c w b + i * (m * 2 ^ (Γ - b))) (m * 2 ^ (Γ - b)) ≤
        101 / 100 * (ϑ * (m * 2 ^ (Γ - b) : ℕ)) := by
  obtain ⟨r, hr⟩ := start_eq (m := m) (c := c) (w := w) hb.le
  have h₂ := (start_bounds (m := m) (c := c) (w := w) hb.le).2
  rw [len_eq_two hb] at h₂
  have h₃ : i * (m * 2 ^ (Γ - b)) ≤ m * 2 ^ (Γ - b) := by
    calc _ ≤ 1 * (m * 2 ^ (Γ - b)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := one_mul _
  rw [hr] at h₂ ⊢
  rw [add_assoc, ← add_mul]
  refine h.bounds hm (by omega) ?_
  rw [add_mul]
  omega

/-- If a set divides a block, then it divides all the blocks of a chain. -/
theorem exists_word (h : Regular F ϑ m Γ c) (hm : 0 < m) (hd : Divides F S ϑ c (len m Γ 0)) :
    ∃ w, ∀ b < Γ, Divides F S ϑ (start m Γ c w b) (len m Γ b) := by
  suffices ∀ k, ∃ w, ∀ b ≤ k, b < Γ → Divides F S ϑ (start m Γ c w b) (len m Γ b) by
    obtain ⟨w, hw⟩ := this Γ
    exact ⟨w, fun b hb ↦ hw b hb.le hb⟩
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 0, fun b hb _ ↦ ?_⟩
    obtain rfl := Nat.le_zero.mp hb
    exact hd
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases hk : k + 1 < Γ
    swap
    · exact ⟨w, fun b hb hb' ↦ hw b (by omega) hb'⟩
    have hk' : k < Γ := by omega
    have h₁ := hw k le_rfl hk'
    rw [len_eq hk'] at h₁
    obtain ⟨j, hj⟩ := h₁.exists_half fun j hj ↦ by
      obtain ⟨r, hr⟩ := start_eq (m := m) (c := c) (w := w) hk'.le
      have h₂ := (start_bounds (m := m) (c := c) (w := w) hk'.le).2
      rw [len_eq hk'] at h₂
      have e : r * (m * 2 ^ (Γ - k)) = 2 * r * (m * 2 ^ (Γ - 1 - k)) := by
        rw [show Γ - k = Γ - 1 - k + 1 by omega, pow_succ]
        ring
      have h₃ : j * (m * 2 ^ (Γ - 1 - k)) ≤ 3 * (m * 2 ^ (Γ - 1 - k)) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hr, e] at h₂ ⊢
      rw [add_assoc, ← add_mul]
      refine (h.bounds hm (by omega) ?_).1
      rw [add_mul]
      omega
    refine ⟨Function.update w k j, fun b hb hb' ↦ ?_⟩
    rcases Nat.lt_or_ge b (k + 1) with hbk | hbk
    · rw [start_congr fun i hi ↦ Function.update_of_ne (show i ≠ k by omega) j w]
      exact hw b (by omega) hb'
    · obtain rfl : b = k + 1 := by omega
      rw [start, start_congr fun i hi ↦ Function.update_of_ne (show i ≠ k by omega) j w,
        Function.update_self, len_succ hk']
      exact hj

/-- The words for the chains of length `a`. -/
def words (a : ℕ) : Finset (ℕ → Fin 3) :=
  univ.image fun (v : Fin (a - 1) → Fin 3) i ↦ if h : i < a - 1 then v ⟨i, h⟩ else 0

theorem card_words_le (a : ℕ) : #(words a) ≤ 3 ^ (a - 1) := by
  refine card_image_le.trans_eq ?_
  simp

/-- The first letters of a word. -/
def cut (a : ℕ) (w : ℕ → Fin 3) (i : ℕ) : Fin 3 := if i < a - 1 then w i else 0

theorem cut_mem (a : ℕ) (w : ℕ → Fin 3) : cut a w ∈ words a :=
  mem_image.mpr ⟨fun i ↦ w i, mem_univ _, by
    funext i
    by_cases h : i < a - 1 <;> simp [cut, h]⟩

theorem start_cut {a b : ℕ} (hb : b < a) : start m Γ c (cut a w) b = start m Γ c w b :=
  start_congr fun i hi ↦ ite_eq_left (by omega)

/-! ### The first division -/

/-- If no cluster has more than half of `F` in both halves of a block, then some union of clusters
divides the block. -/
theorem exists_divides {E : Type*} (G : Network (Fin N) E) (A : Finset E) {o h : ℕ} (hϑ : 0 < ϑ)
    (hh : 0 < h)
    (h₁ : 99 / 100 * (ϑ * h) ≤ cnt F o h ∧ cnt F o h ≤ 101 / 100 * (ϑ * h))
    (h₂ : 99 / 100 * (ϑ * h) ≤ cnt F (o + h) h ∧ cnt F (o + h) h ≤ 101 / 100 * (ϑ * h))
    (hU : ¬∃ x, cnt F o h / 2 < cnt (F ∩ ({y | G.Linked A x y} : Finset (Fin N))) o h ∧
      cnt F (o + h) h / 2 < cnt (F ∩ ({y | G.Linked A x y} : Finset (Fin N))) (o + h) h) :
    ∃ S : Finset (Fin N), (∀ x y, G.Linked A x y → (x ∈ S ↔ y ∈ S)) ∧
      Divides F S ϑ o (h + h) := by
  have hϑh : 0 < ϑ * h := mul_pos hϑ (Nat.cast_pos.mpr hh)
  have htot := cnt_add F o h h
  let Closed (S : Finset (Fin N)) : Prop := ∀ x y, G.Linked A x y → (x ∈ S ↔ y ∈ S)
  obtain ⟨S, hS, hmin⟩ := exists_min_image
    ({S | Closed S ∧ cnt F o (h + h) / 10 ≤ cnt (F ∩ S) o (h + h)} : Finset (Finset (Fin N)))
    (fun S ↦ cnt (F ∩ S) o (h + h)) ⟨univ, mem_filter.mpr ⟨mem_univ _, by simp [Closed], by
      rw [inter_univ]
      linarith⟩⟩
  obtain ⟨-, hcl, hbig⟩ := mem_filter.mp hS
  have hsum := cnt_inter_add_sdiff F S o (h + h)
  refine ⟨S, hcl, ?_, ?_⟩
  · push_cast
    linarith
  by_contra! hsmall
  push_cast at hsmall
  have hpos : 0 < cnt (F ∩ S) o (h + h) := by linarith
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨hx, hxs⟩ := mem_inter.mp hx
  obtain ⟨hxF, hxS⟩ := mem_inter.mp hx
  set C : Finset (Fin N) := {y | G.Linked A x y} with hC
  have hCS : C ⊆ S := fun y hy ↦ (hcl x y (mem_filter.mp hy).2).mp hxS
  have hxC : x ∈ C := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hdiff : cnt (F ∩ (S \ C)) o (h + h) + cnt (F ∩ C) o (h + h) = cnt (F ∩ S) o (h + h) := by
    have := cnt_inter_add_sdiff (F ∩ S) C o (h + h)
    rw [inter_assoc, inter_eq_right.mpr hCS, inter_sdiff_assoc] at this
    linarith
  have hxpos : 0 < cnt (F ∩ C) o (h + h) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_inter.mpr ⟨hxF, hxC⟩, hxs⟩⟩)
  have hrest : cnt (F ∩ (S \ C)) o (h + h) < cnt F o (h + h) / 10 := by
    by_contra! hge
    have := hmin (S \ C) (mem_filter.mpr ⟨mem_univ _, fun y z hyz ↦ ?_, hge⟩)
    · linarith
    · have h₃ : y ∈ C ↔ z ∈ C := by
        simp only [hC, mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.trans hyz, fun h ↦ h.trans hyz.symm⟩
      rw [mem_sdiff, mem_sdiff, hcl y z hyz, h₃]
  have hC₁ := cnt_add (F ∩ C) o h h
  have hC₂ := cnt_mono (inter_subset_left : F ∩ C ⊆ F) o h
  have hC₃ := cnt_mono (inter_subset_left : F ∩ C ⊆ F) (o + h) h
  exact hU ⟨x, by linarith, by linarith⟩

end Chain
end StatMech.Excess
