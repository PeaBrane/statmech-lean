module

public import StatMech.FK.Tiles.TermPool
import Mathlib.Data.Int.Interval

/-!
# Simultaneous seam choices at fixed mesh

Index the signed coordinates of all axis and band cuts by a single finite type.
At fixed mesh the rounding windows contain only finitely many integer vectors.
One common subsequence of volumes therefore fixes every coordinate, even when
the choices at different nodes depend on one another.
-/

@[expose] public section
noncomputable section
open Filter
namespace StatMech.Tiles.PlaneTrace

variable {ι : Type*} {n : ℕ} {ε : ℝ} {coord : ℕ → ι → ℤ}

private theorem interval_card (a b : ℝ) :
    (Finset.Icc ⌈a⌉ ⌊b⌋).card ≤ ⌊b - a⌋₊ + 1 := by
  have h : ⌊b⌋ - ⌈a⌉ ≤ ⌊b - a⌋ := by
    rw [Int.le_floor, Int.cast_sub]
    exact sub_le_sub (Int.floor_le b) (Int.le_ceil a)
  rw [Int.card_Icc, ← Int.floor_toNat]
  omega

/-- All admissible vectors, with a bound independent of the nominal positions. -/
theorem seam_patterns [Finite ι] (hn : 0 < n) (x : ι → ℝ) (ε : ℝ) :
    ∃ s : Finset (ι → ℤ), s.card ≤ (⌊2 * ε * n⌋₊ + 1) ^ Nat.card ι ∧
      ∀ c, c ∈ s ↔ ∀ i, |(c i : ℝ) / n - x i| ≤ ε := by
  classical
  let _ := Fintype.ofFinite ι
  let window (i : ι) := Finset.Icc ⌈(x i - ε) * n⌉ ⌊(x i + ε) * n⌋
  refine ⟨Fintype.piFinset window, ?_, ?_⟩
  · rw [Fintype.card_piFinset, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    have h := interval_card ((x i - ε) * n) ((x i + ε) * n)
    rwa [show (x i + ε) * n - (x i - ε) * n = 2 * ε * n by ring] at h
  intro c
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i ↦ ?_
  dsimp only [window]
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, ← le_div_iff₀ hpos,
    ← div_le_iff₀ hpos, abs_le]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

/-- A common subsequence fixes all requested seams. It suffices for the rounding
bound to hold simultaneously on a cofinal set of volumes. -/
theorem exists_fixed_seams [Finite ι] (hn : 0 < n) (x : ι → ℝ)
    (h : ∃ᶠ j in atTop, ∀ i, |(coord j i : ℝ) / n - x i| ≤ ε) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ c : ι → ℤ, (∀ j i, coord (f j) i = c i) ∧
      ∀ i, |(c i : ℝ) / n - x i| ≤ ε := by
  obtain ⟨s, _, hs⟩ := seam_patterns hn x ε
  have cover : ∃ᶠ j in atTop, ∃ c ∈ s, coord j = c :=
    h.mono fun j hj ↦ ⟨coord j, (hs _).mpr hj, rfl⟩
  obtain ⟨c, mem, hc⟩ := s.frequently_exists.mp cover
  obtain ⟨f, hf, he⟩ := extraction_of_frequently_atTop hc
  exact ⟨f, hf, c, (fun j i ↦ congrFun (he j) i), (hs c).mp mem⟩

/-- The nominal positions can also vary with the volume inside a common interval. -/
theorem exists_fixed_seams_of_bounded [Finite ι] (hn : 0 < n) {a b : ℝ} (x : ℕ → ι → ℝ)
    (h : ∃ᶠ j in atTop, ∀ i, x j i ∈ Set.Icc a b ∧ |(coord j i : ℝ) / n - x j i| ≤ ε) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ c : ι → ℤ, ∀ j i, coord (f j) i = c i := by
  suffices close : ∃ᶠ j in atTop, ∀ i, |(coord j i : ℝ) / n - (a + b) / 2| ≤ ε + (b - a) / 2 by
    obtain ⟨f, hf, c, same, _⟩ := exists_fixed_seams hn (fun _ ↦ (a + b) / 2) close
    exact ⟨f, hf, c, same⟩
  refine h.mono fun j hj i ↦ ?_
  obtain ⟨⟨hl, hu⟩, he⟩ := hj i
  rw [abs_le] at he ⊢
  constructor <;> linarith

/-- Selecting a further subsequence of the volumes keeps the same signed seams. -/
theorem fixed_seams_comp {f g : ℕ → ℕ} {c : ι → ℤ} (hf : StrictMono f)
    (hc : ∀ j i, coord (f j) i = c i) (hg : StrictMono g) :
    StrictMono (f ∘ g) ∧ ∀ j i, coord ((f ∘ g) j) i = c i :=
  ⟨hf.comp hg, fun j ↦ hc (g j)⟩

end StatMech.Tiles.PlaneTrace
