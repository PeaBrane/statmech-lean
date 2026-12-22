module

public import StatMech.Percolation.CriticalDensity.InterfaceClusters

/-!
# From a mesh to the cells of an interval

A mesh of length `L` with an offset cuts an interval into blocks. If all but a few blocks are filled
by a cluster that is also the cluster of the next block, then the same holds for the cells of any
partition of the interval into `m` parts much longer than `L`.
-/
@[expose] public section
noncomputable section
open Classical Finset
open Peapods.LongRange (Config)
namespace StatMech.Excess.Interface

variable {n : ℕ}

/-- The block `i` of the mesh of length `L` and offset `o` in `{0, …, n - 1}`. -/
def blk (n L o i : ℕ) : Finset (Fin n) := univ.filter fun x ↦ ((x : ℕ) + o) / L = i

theorem mem_blk {L o i : ℕ} {x : Fin n} : x ∈ blk n L o i ↔ ((x : ℕ) + o) / L = i := by
  simp [blk]

theorem card_blk_le {L : ℕ} (hL : 0 < L) (o i : ℕ) : (blk n L o i).card ≤ L := by
  refine le_of_le_of_eq (b := (range L).card) ?_ (card_range L)
  refine card_le_card_of_injOn (fun x : Fin n ↦ ((x : ℕ) + o) % L)
    (fun x _ ↦ mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ hL))) fun x hx y hy h ↦ ?_
  have h₁ := Nat.div_add_mod ((x : ℕ) + o) L
  have h₂ := Nat.div_add_mod ((y : ℕ) + o) L
  rw [mem_blk.mp hx] at h₁
  rw [mem_blk.mp hy] at h₂
  simp only at h
  exact Fin.ext (by omega)

theorem card_blk_eq {L o i : ℕ} (hL : 0 < L) (ho : o < L) (hi : 1 ≤ i) (hn : (i + 1) * L ≤ n + o) :
    (blk n L o i).card = L := by
  refine le_antisymm (card_blk_le hL o i) ?_
  have hiL : L ≤ i * L := Nat.le_mul_of_pos_left L hi
  have hn' : i * L + L ≤ n + o := by rwa [Nat.succ_mul] at hn
  let g : Fin L → Fin n := fun j ↦ ⟨i * L + j - o, by have := j.2; omega⟩
  have hg : g.Injective := fun j j' h ↦ by
    have := congrArg Fin.val h
    simp only [g] at this
    exact Fin.ext (by omega)
  have : (univ.image g).card = L := by
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  refine this.symm.trans_le (card_le_card fun x hx ↦ ?_)
  obtain ⟨j, -, rfl⟩ := mem_image.mp hx
  rw [mem_blk]
  have hj := j.2
  rw [show ((g j : Fin n) : ℕ) + o = (j : ℕ) + L * i by
    simp only [g]; rw [mul_comm L i]; omega, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hj,
    zero_add]

/-- The first point of the cell `i`. -/
def start (n m i : ℕ) : ℕ := (i * n + (m - 1)) / m

theorem start_le_iff {m : ℕ} (hm : 0 < m) (i x : ℕ) : start n m i ≤ x ↔ i * n ≤ m * x := by
  rw [start, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hm, Nat.succ_mul, mul_comm x m]
  omega

theorem mem_cell_iff {m : ℕ} (hm : 0 < m) {i : ℕ} {x : Fin n} :
    x ∈ cell n m i ↔ start n m i ≤ x ∧ (x : ℕ) < start n m (i + 1) := by
  rw [cell, mem_filter, start_le_iff hm, ← not_le (a := start n m (i + 1)), start_le_iff hm, not_le]
  simp

theorem start_mono {m : ℕ} (hm : 0 < m) : Monotone (start n m) := fun _ _ h ↦
  (start_le_iff hm _ _).mpr ((Nat.mul_le_mul_right n h).trans ((start_le_iff hm _ _).mp le_rfl))

theorem start_top {m : ℕ} (hm : 0 < m) : start n m m = n :=
  le_antisymm ((start_le_iff hm _ _).mpr le_rfl)
    (Nat.le_of_mul_le_mul_left ((start_le_iff hm _ _).mp le_rfl) hm)

theorem card_cell {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i < m) :
    (cell n m i).card = start n m (i + 1) - start n m i := by
  have hle : start n m (i + 1) ≤ n := (start_mono hm hi).trans_eq (start_top hm)
  rw [← Nat.card_Ico, ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_cell_iff hm, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, by omega⟩, hx, rfl⟩

/-- A cell has nearly `n / m` points. -/
theorem le_card_cell {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i < m) :
    (n : ℝ) - m ≤ m * (cell n m i).card := by
  have h₁ := (start_le_iff (n := n) hm (i + 1) _).mp le_rfl
  have h₂ : m * start n m i ≤ i * n + (m - 1) := Nat.mul_div_le _ _
  have h₃ := start_mono (n := n) hm (Nat.le_succ i)
  have h₄ : n ≤ m * (cell n m i).card + m := by
    rw [card_cell hm hi, Nat.mul_sub]
    rw [Nat.succ_mul] at h₁
    have := Nat.mul_le_mul_left m h₃
    simp only [Nat.succ_eq_add_one] at this
    omega
  have h₅ : (n : ℝ) ≤ m * (cell n m i).card + m := by exact_mod_cast h₄
  linarith

/-- Points counted by disjoint intervals of indices. -/
theorem card_le_of_disjoint_witness {m : ℕ} {p : ℕ → ℕ} (hp : Monotone p) {S E : Finset ℕ}
    (hE : ∀ i ∈ E, i < m ∧ ∃ q ∈ S, p i ≤ q ∧ q < p (i + 1)) : E.card ≤ S.card := by
  choose! q hq using fun i hi ↦ (hE i hi).2
  have hlt {i j : ℕ} (hi : i ∈ E) (hj : j ∈ E) (h : i < j) : q i < q j :=
    (hq i hi).2.2.trans_le ((hp h).trans (hq j hj).2.1)
  refine card_le_card_of_injOn q (fun i hi ↦ (hq i hi).1) fun i hi j hj h ↦ ?_
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h (hlt hi hj h').ne
  · exact h'
  · exact absurd h (hlt hj hi h').ne'

/-- From blocks to cells. Outside the set `S` of blocks, the cluster of `f p` fills the block `p` at
density `t₁` and contains `f (p + 1)`. Then the interval has at most `|S|` interfaces at any
coarser scale, at a density slightly below `t₁`. -/
theorem fewInterfaces_of_blocks {ω : Config 1} {L o m : ℕ} (hL : 0 < L) (hm : 0 < m)
    {f : ℕ → Fin n} {t t₁ e : ℝ} (ht₀ : 0 ≤ t₁) (ht₁ : t₁ ≤ 1) (he₀ : 0 ≤ e) (ht : t + e ≤ t₁)
    (hLm : 2 * L * m ≤ e * ((n : ℝ) - m)) {S : Finset ℕ}
    (hS : ∀ p < (n + o) / L, p ∉ S → t₁ * L ≤ (internalCluster n ω (f p) ∩ blk n L o p).card ∧
      f (p + 1) ∈ internalCluster n ω (f p)) :
    FewInterfaces n m S.card t ω := by
  set κ := (interval n).block (StatMech.Network.openBonds (see 0 n ω))
  let p : ℕ → ℕ := fun i ↦ (start n m i + o) / L
  have hp : Monotone p := fun i j h ↦
    Nat.div_le_div_right (Nat.add_le_add_right (start_mono hm h) o)
  have hpm : p m = (n + o) / L := by simp only [p, start_top hm]
  have chain {i : ℕ} (hi : i < m) (h : ¬∃ q ∈ S, p i ≤ q ∧ q < p (i + 1)) :
      ∀ j, p i + j ≤ p (i + 1) → κ (f (p i)) = κ (f (p i + j)) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ rfl
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans (mem_cls.mp (hS (p i + j) ?_ fun hq ↦ h ⟨_, hq, by omega⟩).2)
      have := hp (Nat.succ_le_of_lt hi)
      rw [hpm] at this
      simp only [Nat.succ_eq_add_one] at this
      omega
  refine ⟨fun i ↦ f (p i), card_le_of_disjoint_witness (m := m) hp fun i hi ↦ ?_,
    card_le_of_disjoint_witness (m := m) hp fun i hi ↦ ?_⟩
  · obtain ⟨hi, hfill⟩ := mem_filter.mp hi
    have hi := mem_range.mp hi
    refine ⟨hi, ?_⟩
    by_contra h
    refine hfill ?_
    -- The blocks strictly between the ends lie in the cell and are filled by one cluster.
    have hsub (q) (hq : q ∈ Ioo (p i) (p (i + 1))) : blk n L o q ⊆ cell n m i := fun x hx ↦ by
      obtain ⟨h₁, h₂⟩ := mem_Ioo.mp hq
      rw [← mem_blk.mp hx] at h₁ h₂
      have h₃ := Nat.lt_of_div_lt_div h₁
      have h₄ := Nat.lt_of_div_lt_div h₂
      exact (mem_cell_iff hm).mpr (by omega)
    have hsum : ∑ q ∈ Ioo (p i) (p (i + 1)), (internalCluster n ω (f (p i)) ∩ blk n L o q).card ≤
        (internalCluster n ω (f (p i)) ∩ cell n m i).card := by
      rw [← card_biUnion fun q _ q' _ hne ↦ disjoint_left.mpr fun x hx hx' ↦
        hne ((mem_blk.mp (mem_inter.mp hx).2).symm.trans (mem_blk.mp (mem_inter.mp hx').2))]
      exact card_le_card (biUnion_subset.mpr fun q hq ↦ inter_subset_inter_left (hsub q hq))
    have hfilled : ((p (i + 1) - p i - 1 : ℕ) : ℝ) * (t₁ * L) ≤
        (internalCluster n ω (f (p i)) ∩ cell n m i).card := by
      refine le_trans ?_ (Nat.cast_le.mpr hsum)
      rw [Nat.cast_sum, ← Nat.card_Ioo, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun q hq ↦ ?_
      obtain ⟨h₁, h₂⟩ := mem_Ioo.mp hq
      have h₃ := hp (Nat.succ_le_of_lt hi)
      rw [hpm] at h₃
      have h₄ := (hS q (h₂.trans_le h₃) fun hq' ↦ h ⟨q, hq', h₁.le, h₂⟩).1
      have h₅ := chain hi h (q - p i) (by omega)
      rw [Nat.add_sub_cancel' h₁.le] at h₅
      rw [internalCluster_eq_cls, cls_congr h₅]
      exact h₄
    have hcard : ((cell n m i).card : ℝ) - 2 * L ≤ (p (i + 1) - p i - 1 : ℕ) * (L : ℝ) := by
      have h₁ : start n m (i + 1) + o < (p (i + 1) + 1) * L := by
        rw [Nat.succ_mul]
        exact Nat.lt_div_mul_add hL
      have h₂ : p i * L ≤ start n m i + o := Nat.div_mul_le_self _ _
      have h₃ : (cell n m i).card ≤ (p (i + 1) - p i - 1) * L + 2 * L := by
        rw [card_cell hm hi, ← Nat.add_mul]
        have h₄ : p (i + 1) + 1 ≤ p (i + 1) - p i - 1 + 2 + p i := by omega
        have h₅ := Nat.mul_le_mul_right L h₄
        rw [Nat.add_mul _ (p i)] at h₅
        omega
      have h₄ : ((cell n m i).card : ℝ) ≤ (p (i + 1) - p i - 1 : ℕ) * (L : ℝ) + 2 * L := by
        exact_mod_cast h₃
      linarith
    have h₁ := mul_le_mul_of_nonneg_left hcard ht₀
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have he : 2 * L ≤ e * (cell n m i).card := by
      have h₂ := mul_le_mul_of_nonneg_left (le_card_cell (n := n) hm hi) he₀
      have h₃ : 2 * L * m ≤ e * (cell n m i).card * m := by linarith
      exact le_of_mul_le_mul_right h₃ hm'
    have h₂ : t₁ * (2 * L) ≤ 2 * L := mul_le_of_le_one_left (by positivity) ht₁
    have h₃ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (cell n m i).card)
    unfold Fills
    linarith
  · obtain ⟨hi, hne⟩ := mem_filter.mp hi
    have hi : i < m := by have := mem_range.mp hi; omega
    refine ⟨hi, ?_⟩
    by_contra h
    have h₁ := hp (Nat.le_succ i)
    have h₂ := chain hi h (p (i + 1) - p i) (by simp only [Nat.succ_eq_add_one] at h₁; omega)
    rw [Nat.add_sub_cancel' h₁] at h₂
    exact hne (mem_cls.mpr h₂)

end StatMech.Excess.Interface
