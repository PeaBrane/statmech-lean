module

public import StatMech.RandomCurrent.Box

/-! Segments in the cubic box for the bulk estimate in §7 of the Ising one-arm paper.
Starting in the left half of the box makes each step a genuine interior edge. An edge
and its position within the segment determine the starting point. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Box

abbrev Start (n : ℕ) := Fin (n / 2) × Fin n × Fin n

def starts (n : ℕ) : Finset (Start n) := univ

variable {n r : ℕ}

theorem starts_card_eq (n : ℕ) : (starts n).card = n / 2 * (n * n) := by
  simp [starts, Start]

theorem starts_card (hn : 2 ≤ n) : n ^ 3 ≤ 4 * (starts n).card := by
  rw [starts_card_eq, ← mul_assoc]
  have h : n ≤ 4 * (n / 2) := by omega
  rw [show n ^ 3 = n * (n * n) by ring]
  exact Nat.mul_le_mul_right _ h

theorem starts_nonempty (hn : 2 ≤ n) : (starts n).Nonempty := by
  have h : 0 < n ^ 3 := pow_pos (by omega) _
  have := starts_card hn
  rw [← card_pos]
  omega

def line (z : Start n) (k : ℕ) : Vertex n :=
  ![if h : z.1.val + k < n then ⟨z.1.val + k, h⟩ else z.2.1, z.2.1, z.2.2]

def walk (z : Start n) (k : ℕ) : Option (Vertex n) := some (line z k)

def window (r : ℕ) (z : Start n) : Finset (Edge n ⊕ Vertex n) :=
  (range r).image fun k ↦ Sum.inl (0, line z k)

theorem window_subset (r : ℕ) (z : Start n) : window r z ⊆ interior n := by
  intro e he
  obtain ⟨k, _, rfl⟩ := mem_image.mp he
  exact inl_mem_interior _

theorem line_zero (hn : 2 * r ≤ n) (z : Start n) {k : ℕ} (hk : k < r) :
    (line z k 0).val = z.1.val + k := by
  have h : z.1.val + k < n := by have := z.1.isLt; omega
  simp [line, h]

theorem line_dist (hn : 2 * r ≤ n) (z : Start n) {i j : ℕ} (hij : i < j) (hj : j < r) :
    (line z j 0).val - (line z i 0).val = j - i := by
  rw [line_zero hn z hj, line_zero hn z (hij.trans hj)]
  omega

theorem line_step (hn : 2 * r ≤ n) (z : Start n) (k : ℕ) (hk : k + 1 < r) :
    step 0 (line z k) = line z (k + 1) := by
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  refine ⟨Fin.ext ?_, ?_, ?_, fun i ↦ i.elim0⟩
  · have h : (line z k 0).val + 1 < n := by
      rw [line_zero hn z (show k < r by omega)]
      have := z.1.isLt
      omega
    rw [step_of_lt h, line_zero hn z hk, line_zero hn z (show k < r by omega), add_assoc]
  · rw [step_of_ne _ (by decide)]
    rfl
  · rw [step_of_ne _ (by decide)]
    rfl

theorem walk_step (hn : 2 * r ≤ n) (z : Start n) (k : ℕ) (hk : k + 1 < r) :
    ∃ e ∈ window r z,
      ((fullGraph n).src e = walk z k ∧ (fullGraph n).dst e = walk z (k + 1)) ∨
      ((fullGraph n).src e = walk z (k + 1) ∧ (fullGraph n).dst e = walk z k) := by
  refine ⟨Sum.inl (0, line z k), mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩, Or.inl
    ⟨rfl, ?_⟩⟩
  exact congrArg some (line_step hn z k hk)

theorem line_injective (hn : 2 * r ≤ n) {k : ℕ} (hk : k < r) :
    Function.Injective (fun z : Start n ↦ line z k) := by
  intro z w h
  refine Prod.ext (Fin.ext ?_) (Prod.ext (congrFun h 1) (congrFun h 2))
  have h₀ : (line z k 0).val = (line w k 0).val := congrArg Fin.val (congrFun h 0)
  rw [line_zero hn z hk, line_zero hn w hk] at h₀
  exact Nat.add_right_cancel h₀

theorem window_overlap (hn : 2 * r ≤ n) (e : Edge n ⊕ Vertex n) :
    ((starts n).filter fun z ↦ e ∈ window r z).card ≤ r := by
  let B (k : ℕ) := (starts n).filter fun z ↦ Sum.inl (0, line z k) = e
  have hh : ((starts n).filter fun z ↦ e ∈ window r z) ⊆ (range r).biUnion B := by
    intro z hz
    obtain ⟨hz', he⟩ := mem_filter.mp hz
    obtain ⟨k, hk, hke⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hz', hke⟩⟩
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _k ∈ range r, 1 := by
      refine sum_le_sum fun k hk ↦ card_le_one.mpr ?_
      intro z hz w hw
      have h := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
      exact line_injective hn (mem_range.mp hk) (congrArg Prod.snd (Sum.inl.inj h))
    _ = r := by simp

end StatMech.RandomCurrent.Box
