module

public import StatMech.Potts.Cubic.Walk.Kernel
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Tactic.FieldSimp

/-!
# The pairing bound for closed words

In a closed word the first step is undone by a later one. Deleting both leaves a closed word, so
the number of closed words of length `2 * l` is at most the number of pairings of its places
times the number of choices for the first step of each pair.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic
namespace Walk

variable {d : ℕ}

/-- The displacement of a site in the direction of a step. -/
private def along (s : Fin d × Bool) (x : Site d) : ℤ := if s.2 then x s.1 else -x s.1

private theorem along_add (s : Fin d × Bool) (x y : Site d) :
    along s (x + y) = along s x + along s y := by
  unfold along; split_ifs <;> simp [add_comm]

private theorem along_sum {j : ℕ} (s : Fin d × Bool) (f : Fin j → Site d) :
    along s (∑ i, f i) = ∑ i, along s (f i) := by
  unfold along; split_ifs <;> simp

private theorem along_self (s : Fin d × Bool) : along s (move s) = 1 := by
  obtain ⟨i, b⟩ := s
  cases b <;> simp [along, move, dir]

private theorem along_nonneg {s t : Fin d × Bool} (h : t ≠ back s) : 0 ≤ along s (move t) := by
  obtain ⟨i, b⟩ := s
  obtain ⟨k, c⟩ := t
  by_cases hk : i = k
  · subst hk
    cases b <;> cases c <;> simp_all [along, move, dir, back]
  · cases b <;> cases c <;> simp [along, move, dir, hk]

/-- The first step of a closed word is undone by a later step. -/
theorem exists_back {n : ℕ} (w : Fin (n + 1) → Fin d × Bool) (h : ∑ i, move (w i) = 0) :
    ∃ j : Fin n, w j.succ = back (w 0) := by
  by_contra! hc
  have h1 := congrArg (along (w 0)) h
  rw [Fin.sum_univ_succ, along_add, along_self, along_sum] at h1
  have h2 : 0 ≤ ∑ i : Fin n, along (w 0) (move (w i.succ)) :=
    sum_nonneg fun i _ ↦ along_nonneg (hc i)
  have h3 : along (w 0) (0 : Site d) = 0 := by simp [along]
  omega

theorem closedWords_add_two (d n : ℕ) :
    closedWords d (n + 2) ≤ (n + 1) * (2 * d) * closedWords d n := by
  let F : ((Fin d × Bool) × Fin (n + 1)) × {v : Fin n → Fin d × Bool // ∑ i, move (v i) = 0} →
      (Fin (n + 2) → Fin d × Bool) :=
    fun a ↦ Fin.cons a.1.1 (Fin.insertNth a.1.2 (back a.1.1) a.2.1)
  have hF : ({w : Fin (n + 2) → Fin d × Bool | ∑ i, move (w i) = 0} : Finset _) ⊆
      univ.image F := by
    intro w hw
    rw [mem_filter] at hw
    obtain ⟨j, hj⟩ := exists_back w hw.2
    have hv : ∑ i, move (w (j.succAbove i).succ) = 0 := by
      have h := hw.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove _ j, hj, move_back] at h
      simpa using h
    refine mem_image.mpr ⟨((w 0, j), ⟨fun i ↦ w (j.succAbove i).succ, hv⟩), mem_univ _, ?_⟩
    refine funext fun i ↦ Fin.cases (by simp [F]) (fun i ↦ ?_) i
    simp only [F, Fin.cons_succ]
    refine Fin.succAboveCases j ?_ (fun i ↦ ?_) i
    · simp [hj]
    · simp
  rw [closedWords, Fintype.card_subtype]
  refine (card_le_card hF).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, closedWords]
  simp only [Fintype.card_fin, Fintype.card_bool]
  ring

theorem closedWords_le (d l : ℕ) :
    closedWords d (2 * l) ≤ (2 * l - 1).doubleFactorial * (2 * d) ^ l := by
  induction l with
  | zero =>
    rw [closedWords]
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  | succ l ih =>
    have h : (2 * (l + 1) - 1).doubleFactorial = (2 * l + 1) * (2 * l - 1).doubleFactorial := by
      cases l with
      | zero => rfl
      | succ l => exact Nat.doubleFactorial_add_two (2 * l + 1)
    rw [h, pow_succ]
    refine (closedWords_add_two d (2 * l)).trans ?_
    refine (Nat.mul_le_mul_left _ ih).trans (le_of_eq (by ring))

end Walk

/-- The return probability is at most the number of pairings of the places times the
probability that a fixed pairing consists of opposite steps. -/
theorem ret_le_pairing (d l : ℕ) :
    ret d l ≤ (Nat.doubleFactorial (2 * l - 1) : ℝ) / (2 * d : ℝ) ^ l := by
  have h : (closedWords d (2 * l) : ℝ) ≤ (2 * l - 1).doubleFactorial * (2 * d : ℝ) ^ l := by
    exact_mod_cast Walk.closedWords_le d l
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simpa [ret] using h
    · simp [ret, hl.ne']
  have hM : (0 : ℝ) < 2 * d := by positivity
  rw [ret, div_le_div_iff₀ (by positivity) (by positivity), two_mul l, pow_add]
  rw [two_mul l] at h
  nlinarith [pow_pos hM l]

end StatMech.Cubic
