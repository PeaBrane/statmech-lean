module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Long runs without breaks

A row of `Q` cells has at most `s` breaks. Among sufficiently many decreasing lengths there are two
consecutive ones, `Γ` and `γ`, such that no run without breaks has length between them. Then all but
about `(s + 1) γ` cells lie in runs of length `Γ`. If two such runs carry different labels, then two
of them carry different labels and have distance at most about `(s + 1) γ`.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Excess.Runs

/-- The interval `{b, …, b + l - 1}` lies in the row of `Q` cells and has no break. -/
def Free (Q : ℕ) (S : Finset ℕ) (b l : ℕ) : Prop := b + l ≤ Q ∧ ∀ r, b ≤ r → r < b + l → r ∉ S

/-- The cell `p` lies in an interval of length `l` without breaks. -/
def Long (Q : ℕ) (S : Finset ℕ) (l p : ℕ) : Prop := ∃ u, u ≤ p ∧ p < u + l ∧ Free Q S u l

/-- The first cell and the cells after a break. -/
def starts (S : Finset ℕ) : Finset ℕ := insert 0 (S.image (· + 1))

variable {Q : ℕ} {S : Finset ℕ}

theorem Free.mono {b l l' : ℕ} (h : Free Q S b l) (hl : l' ≤ l) : Free Q S b l' :=
  ⟨by have := h.1; omega, fun r h₁ h₂ ↦ h.2 r h₁ (by omega)⟩

theorem card_starts_le (S : Finset ℕ) : (starts S).card ≤ S.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

/-- Two consecutive lengths such that every run is either shorter than both or at least as long as
both. -/
theorem exists_level (l : ℕ → ℕ) (hl : Antitone l) :
    ∃ i ≤ S.card + 1, ∀ b ∈ starts S, Free Q S b (l (i + 1)) → Free Q S b (l i) := by
  by_contra h
  push Not at h
  choose! b hb hb₁ hb₂ using h
  have hinj : Set.InjOn b (range (S.card + 2)) := by
    have key {i j : ℕ} (hi : i ≤ S.card + 1) (hj : j ≤ S.card + 1) (hij : i < j) : b i ≠ b j := by
      intro h
      exact hb₂ j hj (h ▸ (hb₁ i hi).mono (hl hij))
    intro i hi j hj h
    have hi := mem_range.mp (mem_coe.mp hi)
    have hj := mem_range.mp (mem_coe.mp hj)
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (key (by omega) (by omega) h' h).elim
    · exact h'
    · exact (key (by omega) (by omega) h' h.symm).elim
  have h₁ := card_le_card_of_injOn b (fun i hi ↦ hb i (by
    have := mem_range.mp (mem_coe.mp hi); omega)) hinj
  have h₂ := card_starts_le S
  rw [card_range] at h₁
  omega

open Classical in
/-- At such a level few cells lie outside the long runs. -/
theorem card_not_long_le {γ Γ : ℕ} (hΓ₀ : 0 < Γ) (h : ∀ b ∈ starts S, Free Q S b γ → Free Q S b Γ) :
    ((range Q).filter fun p ↦ ¬Long Q S Γ p).card ≤ S.card + (S.card + 1) * γ := by
  have hsub : ((range Q).filter fun p ↦ ¬Long Q S Γ p) ⊆
      S ∪ (starts S).biUnion fun b ↦ Ico b (b + γ) := by
    intro p hp
    obtain ⟨hpQ, hp⟩ := mem_filter.mp hp
    have hpQ := mem_range.mp hpQ
    by_cases hpS : p ∈ S
    · exact mem_union_left _ hpS
    refine mem_union_right _ (mem_biUnion.mpr ?_)
    obtain ⟨b, hb, hmax⟩ := exists_max_image ((starts S).filter (· ≤ p)) id
      ⟨0, mem_filter.mpr ⟨mem_insert_self _ _, Nat.zero_le _⟩⟩
    obtain ⟨hbS, hbp⟩ := mem_filter.mp hb
    refine ⟨b, hbS, mem_Ico.mpr ⟨hbp, ?_⟩⟩
    have free (r : ℕ) (h₁ : b ≤ r) (h₂ : r < p + 1) : r ∉ S := by
      intro hr
      have hne : r ≠ p := fun h ↦ hpS (h ▸ hr)
      have := hmax (r + 1) (mem_filter.mpr
        ⟨mem_insert_of_mem (mem_image_of_mem _ hr), by omega⟩)
      simp only [id] at this
      omega
    by_contra hγ
    have hΓ := h b hbS ⟨by omega, fun r h₁ h₂ ↦ free r h₁ (by omega)⟩
    by_cases hlt : p < b + Γ
    · exact hp ⟨b, hbp, hlt, hΓ⟩
    · exact hp ⟨p + 1 - Γ, by omega, by omega, by omega,
        fun r h₁ h₂ ↦ free r (by omega) (by omega)⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_biUnion_le_card_mul _ _ γ fun b _ ↦ by rw [Nat.card_Ico]; omega).trans ?_
  exact Nat.mul_le_mul_right _ (card_starts_le S)

open Classical in
/-- If long runs carry different labels, two of them do and are close to each other. -/
theorem exists_close_runs {α : Type*} {g : ℕ → α} {Γ w : ℕ}
    (hg : ∀ u p, Free Q S u Γ → u ≤ p → p < u + Γ → g p = g u)
    (hw : ((range Q).filter fun p ↦ ¬Long Q S Γ p).card ≤ w)
    (hne : ∃ u v, Free Q S u Γ ∧ Free Q S v Γ ∧ g u ≠ g v) :
    ∃ u v, Free Q S u Γ ∧ Free Q S v Γ ∧ g u ≠ g v ∧ u + Γ ≤ v ∧ v ≤ u + Γ + w := by
  have hex : ∃ d u, Free Q S u Γ ∧ Free Q S (u + d) Γ ∧ g u ≠ g (u + d) := by
    obtain ⟨u, v, hu, hv, h⟩ := hne
    rcases le_total u v with huv | huv
    · exact ⟨v - u, u, hu, by rwa [Nat.add_sub_cancel' huv], by rwa [Nat.add_sub_cancel' huv]⟩
    · exact ⟨u - v, v, hv, by rwa [Nat.add_sub_cancel' huv],
        by rw [Nat.add_sub_cancel' huv]; exact h.symm⟩
  obtain ⟨u, hu, hv, h⟩ := Nat.find_spec hex
  have hmin := fun d hd ↦ Nat.find_min hex (m := d) hd
  set d := Nat.find hex
  have hd : Γ ≤ d := by
    by_contra hlt
    exact h (hg u (u + d) hu (by omega) (by omega)).symm
  refine ⟨u, u + d, hu, hv, h, by omega, ?_⟩
  have hsub : Ico (u + Γ) (u + d) ⊆ (range Q).filter fun p ↦ ¬Long Q S Γ p := by
    intro p hp
    have hp := mem_Ico.mp hp
    refine mem_filter.mpr ⟨mem_range.mpr (by have := hv.1; omega), ?_⟩
    rintro ⟨x, hx₁, hx₂, hx⟩
    have h₁ : g u = g x := by
      by_contra h'
      refine hmin (x - u) (by omega) ⟨u, hu, ?_⟩
      rw [Nat.add_sub_cancel' (by omega : u ≤ x)]
      exact ⟨hx, h'⟩
    have h₂ : g x = g (u + d) := by
      by_contra h'
      refine hmin (u + d - x) (by omega) ⟨x, hx, ?_⟩
      rw [Nat.add_sub_cancel' (by omega : x ≤ u + d)]
      exact ⟨hv, h'⟩
    exact h (h₁.trans h₂)
  have := (card_le_card hsub).trans hw
  rw [Nat.card_Ico] at this
  omega

end StatMech.Excess.Runs
