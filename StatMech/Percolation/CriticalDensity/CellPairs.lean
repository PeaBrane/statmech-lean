module

public import StatMech.Percolation.CriticalDensity.ScaleChoice

/-!
# A kernel made of pairs of mesh blocks

The mesh of length `L` and offset `a` has the blocks `{x | (x + a) / L = i}`. Two points at distance
`d` lie two or three blocks apart for `tent L d` of the `L` offsets, whatever their position. A sum
of such tents over separated lengths gives a kernel below `b / d²`. Its sum against a function of
pairs is exactly a sum over meshes and pairs of blocks.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
namespace StatMech.Excess.CellPairs

/-- In the mesh of length `L` and offset `a`, the point `w` lies two or three blocks to the right of
`u`. -/
def Apart (L a u w : ℕ) : Prop :=
  (w + a) / L = (u + a) / L + 2 ∨ (w + a) / L = (u + a) / L + 3

/-- The number of offsets for which two points at distance `d` lie two or three blocks apart. -/
def tent (L d : ℕ) : ℕ := ((range L).filter fun a ↦ Apart L a 0 d).card

theorem card_offsets (L u d : ℕ) :
    ((range L).filter fun a ↦ Apart L a u (u + d)).card = tent L d := by
  rcases L.eq_zero_or_pos with rfl | hL
  · simp [tent]
  let p : ℕ → Prop := fun x ↦ (x % L + d) / L = 2 ∨ (x % L + d) / L = 3
  have hp : Function.Periodic p L := fun x ↦ by simp only [p, Nat.add_mod_right]
  have h (u a : ℕ) : Apart L a u (u + d) ↔ p (u + a) := by
    have h₁ : (u + d + a) / L = (u + a) / L + ((u + a) % L + d) / L := by
      conv_lhs => rw [show u + d + a = (u + a) % L + d + L * ((u + a) / L) by
        have := Nat.mod_add_div (u + a) L
        omega]
      rw [Nat.add_mul_div_left _ _ hL, add_comm]
    unfold Apart
    rw [h₁]
    simp only [p]
    omega
  have hcount (u : ℕ) : ((range L).filter fun a ↦ Apart L a u (u + d)).card = L.count p := by
    rw [← Nat.filter_Ico_card_eq_of_periodic u L p hp]
    refine card_bij (fun a _ ↦ u + a) (fun a ha ↦ ?_) (fun a _ b _ hab ↦ by omega) fun x hx ↦ ?_
    · obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
      have := mem_range.mp h₁
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), (h u a).mp h₂⟩
    · obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
      have := mem_Ico.mp h₁
      refine ⟨x - u, mem_filter.mpr ⟨mem_range.mpr (by omega), (h u _).mpr ?_⟩, by omega⟩
      rwa [show u + (x - u) = x by omega]
  have h₀ := hcount 0
  rw [zero_add] at h₀
  rw [hcount, ← h₀]
  rfl

theorem tent_le (L d : ℕ) : tent L d ≤ L :=
  (card_filter_le _ _).trans_eq (card_range L)

/-- Points two or three blocks apart have distance between `L` and `4 L`. -/
theorem of_tent_ne_zero {L d : ℕ} (h : tent L d ≠ 0) : L < d ∧ d < 4 * L := by
  obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
  have ha := mem_range.mp h₁
  have hL : 0 < L := by omega
  unfold Apart at h₂
  rw [zero_add, Nat.div_eq_of_lt ha] at h₂
  have h₃ : 2 ≤ (d + a) / L := by omega
  have h₄ : (d + a) / L < 4 := by omega
  rw [Nat.le_div_iff_mul_le hL] at h₃
  rw [Nat.div_lt_iff_lt_mul hL] at h₄
  omega

variable {S : Finset ℕ} {L : ℕ → ℕ} {b : ℝ≥0}

/-- The sum of the tents of the lengths `L r`, `r ∈ S`, normalized to lie below `b / d²`. -/
def tents (S : Finset ℕ) (L : ℕ → ℕ) (b : ℝ≥0) (d : ℕ) : ℝ≥0 :=
  ∑ r ∈ S, b / 16 / (L r : ℝ≥0) ^ 3 * tent (L r) d

theorem tents_le (hL : ∀ r ∈ S, ∀ r' ∈ S, r < r' → 4 * L r' ≤ L r) (d : ℕ) :
    tents S L b d ≤ b / (d : ℝ≥0) ^ 2 := by
  unfold tents
  by_cases h : ∃ r ∈ S, tent (L r) d ≠ 0
  · obtain ⟨r, hr, h⟩ := h
    obtain ⟨h₁, h₂⟩ := of_tent_ne_zero h
    rw [sum_eq_single_of_mem r hr fun r' hr' hne ↦ ?_]
    · have hLr : (0 : ℝ≥0) < L r := Nat.cast_pos.mpr (by omega)
      have hd : (0 : ℝ≥0) < d := Nat.cast_pos.mpr (by omega)
      have h₃ : (tent (L r) d : ℝ≥0) ≤ L r := Nat.cast_le.mpr (tent_le _ _)
      have h₄ : (d : ℝ≥0) ≤ 4 * L r := by exact_mod_cast h₂.le
      calc b / 16 / (L r : ℝ≥0) ^ 3 * tent (L r) d ≤ b / 16 / (L r : ℝ≥0) ^ 3 * L r := by gcongr
        _ = b / (4 * (L r : ℝ≥0)) ^ 2 := by field_simp; norm_num
        _ ≤ b / (d : ℝ≥0) ^ 2 := by gcongr
    · have : tent (L r') d = 0 := by
        by_contra h'
        obtain ⟨h₃, h₄⟩ := of_tent_ne_zero h'
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hL r' hr' r hr hlt
          omega
        · have := hL r hr r' hr' hlt
          omega
      rw [this, Nat.cast_zero, mul_zero]
  · push Not at h
    rw [sum_eq_zero fun r hr ↦ by rw [h r hr, Nat.cast_zero, mul_zero]]
    exact zero_le

theorem tents_eq_zero {m d : ℕ} (hm : ∀ r ∈ S, m ≤ L r) (hd : d ≤ m) : tents S L b d = 0 := by
  refine sum_eq_zero fun r hr ↦ ?_
  have : tent (L r) d = 0 := by
    by_contra h
    have := (of_tent_ne_zero h).1
    have := hm r hr
    omega
  rw [this, Nat.cast_zero, mul_zero]

/-- The sum of the tents against a function of pairs is a sum over meshes and pairs of blocks. -/
theorem sum_tents (S : Finset ℕ) (L : ℕ → ℕ) (b : ℝ≥0) (n : ℕ) (g : IntervalEdge n → ℝ) :
    ∑ e, (tents S L b (separation e) : ℝ) * g e = ∑ r ∈ S, (b : ℝ) / 16 / (L r : ℝ) ^ 3 *
      ∑ a ∈ range (L r), ∑ e, if Apart (L r) a e.1.1 e.1.2 then g e else 0 := by
  have h (r : ℕ) (e : IntervalEdge n) : (tent (L r) (separation e) : ℝ) * g e =
      ∑ a ∈ range (L r), if Apart (L r) a e.1.1 e.1.2 then g e else 0 := by
    have he : (e.1.2 : ℕ) = e.1.1 + separation e := by
      have : (e.1.1 : ℕ) < e.1.2 := e.2
      unfold separation
      omega
    rw [← sum_filter, sum_const, nsmul_eq_mul, he, card_offsets]
  simp only [tents, NNReal.coe_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [← h]
  push_cast
  ring

end StatMech.Excess.CellPairs
