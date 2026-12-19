module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! For a finite set of lattice sites, pack disjoint translates on a coarse grid.
Only a one-site shell can meet the outer boundary of its containing cube. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace StatMech.CMR.BK.Packing

variable {d : ℕ}

def grid (d n : ℕ) : Finset (Fin d → ℤ) :=
  Icc (fun _ ↦ 0) (fun _ ↦ n)

def spacing (r : ℕ) := 2 * r + 1

def shift (r : ℕ) (a : Fin d → ℤ) : Fin d → ℤ := fun i ↦ spacing r * a i

def translate (B : Finset (Fin d → ℤ)) (t : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  B.image (fun b ↦ b + t)

def cube (d r n : ℕ) : Finset (Fin d → ℤ) :=
  Icc (fun _ ↦ -(r : ℤ)) (fun _ ↦ ((spacing r * n : ℕ) : ℤ) + r)

def padded (d r n : ℕ) : Finset (Fin d → ℤ) :=
  Icc (fun _ ↦ -(r : ℤ) - 1) (fun _ ↦ ((spacing r * n : ℕ) : ℤ) + r + 1)

def shell (d r n : ℕ) := padded d r n \ cube d r n

theorem card_grid (d n : ℕ) : (grid d n).card = (n + 1) ^ d := by
  simp [grid, Pi.card_Icc, Int.card_Icc]

theorem card_cube (d r n : ℕ) : (cube d r n).card = (spacing r * (n + 1)) ^ d := by
  have h : (Icc (-(r : ℤ)) (((spacing r * n : ℕ) : ℤ) + r)).card =
      spacing r * (n + 1) := by
    rw [Int.card_Icc, Nat.mul_add, Nat.mul_one]
    unfold spacing
    omega
  simp only [cube, Pi.card_Icc, h, prod_const, card_univ, Fintype.card_fin]

theorem card_padded (d r n : ℕ) :
    (padded d r n).card = (spacing r * (n + 1) + 2) ^ d := by
  have h : (Icc (-(r : ℤ) - 1) (((spacing r * n : ℕ) : ℤ) + r + 1)).card =
      spacing r * (n + 1) + 2 := by
    rw [Int.card_Icc, Nat.mul_add, Nat.mul_one]
    unfold spacing
    omega
  simp only [padded, Pi.card_Icc, h, prod_const, card_univ, Fintype.card_fin]

theorem cube_subset_padded (d r n : ℕ) : cube d r n ⊆ padded d r n := by
  intro x hx
  obtain ⟨hl, hu⟩ := mem_Icc.mp hx
  exact mem_Icc.mpr ⟨fun i ↦ (sub_le_self _ zero_le_one).trans (hl i),
    fun i ↦ (hu i).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem mem_shell {r n : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ cube d r n) (hy : y ∉ cube d r n) (hxy : ∀ i, |x i - y i| ≤ 1) :
    y ∈ shell d r n := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hx
  refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hy⟩
  · intro i
    have h : -(r : ℤ) ≤ x i := hl i
    have := abs_le.mp (hxy i)
    change -(r : ℤ) - 1 ≤ y i
    omega
  · intro i
    have h : x i ≤ ((spacing r * n : ℕ) : ℤ) + r := hu i
    have := abs_le.mp (hxy i)
    change y i ≤ ((spacing r * n : ℕ) : ℤ) + r + 1
    omega

theorem bounded (B : Finset (Fin d → ℤ)) :
    ∃ r : ℕ, ∀ b ∈ B, ∀ i, |b i| ≤ r := by
  refine ⟨B.sup (fun b ↦ univ.sup (fun i ↦ (b i).natAbs)), ?_⟩
  intro b hb i
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (le_trans (le_sup (f := fun j ↦ (b j).natAbs) (mem_univ i))
    (le_sup (f := fun y : Fin d → ℤ ↦ univ.sup (fun j ↦ (y j).natAbs)) hb))

variable {r n : ℕ} {B : Finset (Fin d → ℤ)}

theorem translate_subset (hr : ∀ b ∈ B, ∀ i, |b i| ≤ (r : ℤ)) {a : Fin d → ℤ}
    (ha : a ∈ grid d n) : translate B (shift r a) ⊆ cube d r n := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  obtain ⟨hl, hu⟩ := mem_Icc.mp ha
  refine mem_Icc.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · exact ((abs_le.mp (hr b hb i)).1).trans
      (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) (hl i)))
  · change b i + spacing r * a i ≤ ((spacing r * n : ℕ) : ℤ) + r
    rw [Int.natCast_mul, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu i) (Int.natCast_nonneg _))
      (abs_le.mp (hr b hb i)).2

theorem translate_disjoint (hr : ∀ b ∈ B, ∀ i, |b i| ≤ (r : ℤ)) {a a' : Fin d → ℤ}
    (ha : a ≠ a') : Disjoint (translate B (shift r a)) (translate B (shift r a')) := by
  refine disjoint_left.mpr ?_
  intro x hx hx'
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  obtain ⟨b', hb', he⟩ := mem_image.mp hx'
  apply ha
  funext i
  have h := congrFun he i
  simp only [Pi.add_apply, shift, spacing, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at h
  have h₁ := abs_le.mp (hr b hb i)
  have h₂ := abs_le.mp (hr b' hb' i)
  rcases lt_trichotomy (a i) (a' i) with hl | heq | hg
  · have : a i + 1 ≤ a' i := hl
    nlinarith
  · exact heq
  · have : a' i + 1 ≤ a i := hg
    nlinarith

theorem shell_ratio (d r : ℕ) :
    Tendsto (fun n ↦ ((shell d r n).card : ℝ) / (grid d n).card) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hc := (((tendsto_const_nhds (x := (spacing r : ℝ))).add h).pow d).sub
    (tendsto_const_nhds (x := (spacing r : ℝ) ^ d))
  simp only [add_zero, sub_self, Function.comp_def] at hc
  apply hc.congr'
  refine Eventually.of_forall fun n ↦ ?_
  dsimp only
  rw [shell, card_sdiff_of_subset (cube_subset_padded d r n),
    Nat.cast_sub (card_le_card (cube_subset_padded d r n)),
    card_padded, card_cube, card_grid, sub_div]
  push_cast
  rw [← div_pow, ← div_pow, add_div]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ _ hn]

end StatMech.CMR.BK.Packing
