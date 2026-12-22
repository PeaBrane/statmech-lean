module

public import StatMech.Percolation.CriticalDensity.InterfaceCells
public import StatMech.Percolation.CriticalDensity.CellPairs

/-!
# The defect of a mesh block

The defect of a block compares the number of connected pairs, formed with the blocks two and three
places further, with the fraction `θ²` of all pairs. If large clusters have density at most
`θ + ζ` in every block, then defects are nearly nonnegative. A small defect of two neighboring
blocks puts one dense cluster in both.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Excess.Interface
open CellPairs (Apart)

variable {n : ℕ} {γ : Type*} (κ : Fin n → γ) (θ : ℝ)

/-- The sum over `I × I'` of `θ²` minus the indicator of connected pairs. -/
def pairDefect (I I' : Finset (Fin n)) : ℝ :=
  ∑ u ∈ I, ∑ w ∈ I', (θ ^ 2 - if κ u = κ w then 1 else 0)

/-- The defect of the block `i`, formed with the blocks `i + 2` and `i + 3`. -/
def blockDefect (L o i : ℕ) : ℝ :=
  pairDefect κ θ (blk n L o i) (blk n L o (i + 2)) +
    pairDefect κ θ (blk n L o i) (blk n L o (i + 3))

variable {κ θ}

theorem pairDefect_eq (I I' : Finset (Fin n)) : pairDefect κ θ I I' =
    θ ^ 2 * I.card * I'.card - ∑ u ∈ I, ((cls κ u ∩ I').card : ℝ) := by
  have h (u : Fin n) : ∑ w ∈ I', (θ ^ 2 - if κ u = κ w then (1 : ℝ) else 0) =
      θ ^ 2 * I'.card - (cls κ u ∩ I').card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm, sum_boole]
    congr 3
    ext w
    simp only [mem_filter, mem_inter, mem_cls]
    exact and_comm
  unfold pairDefect
  rw [sum_congr rfl fun u _ ↦ h u, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem neg_le_pairDefect {I I' : Finset (Fin n)} {L : ℝ} (hI : I.card ≤ L) (hI' : I'.card ≤ L) :
    -L ^ 2 ≤ pairDefect κ θ I I' := by
  have h₁ : ∑ _u ∈ I, ∑ _w ∈ I', (-1 : ℝ) ≤ pairDefect κ θ I I' :=
    sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ by
      have := sq_nonneg θ
      split_ifs <;> linarith
  refine le_trans ?_ h₁
  simp only [sum_const, nsmul_eq_mul]
  have := mul_le_mul hI hI' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hI)
  nlinarith

/-- Under the ceiling the defect of a pair of sets is nearly nonnegative. -/
theorem pairDefect_ge {A : ℕ} {I I' : Finset (Fin n)} {L ζ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1)
    (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1) (hI : I.card ≤ L) (hI' : I'.card ≤ L) (hA : A ≤ ζ * L)
    (hb : (big κ A I).card ≤ θ * I.card + ζ * L) (hb' : (big κ A I').card ≤ θ * I'.card + ζ * L) :
    -(4 * ζ * L ^ 2) ≤ pairDefect κ θ I I' := by
  have hL : 0 ≤ L := (Nat.cast_nonneg _).trans hI
  have h : ∑ u ∈ I, ((cls κ u ∩ I').card : ℝ) ≤
      A * I.card + (big κ A I).card * (big κ A I').card := by
    exact_mod_cast sum_card_inter_le A I I'
  rw [pairDefect_eq]
  have hi : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have hi' : (0 : ℝ) ≤ I'.card := Nat.cast_nonneg _
  have h₁ : (A : ℝ) * I.card ≤ ζ * L * L := mul_le_mul hA hI hi (by positivity)
  have h₂ := mul_le_mul hb hb' (Nat.cast_nonneg _) (by positivity)
  have h₃ : θ * I.card ≤ L := (mul_le_of_le_one_left hi hθ).trans hI
  have h₄ : θ * I'.card ≤ L := (mul_le_of_le_one_left hi' hθ).trans hI'
  have h₅ : θ * I.card * (ζ * L) ≤ L * (ζ * L) := mul_le_mul_of_nonneg_right h₃ (by positivity)
  have h₆ : ζ * L * (θ * I'.card) ≤ ζ * L * L := mul_le_mul_of_nonneg_left h₄ (by positivity)
  have h₇ : ζ * L * (ζ * L) ≤ ζ * L * L :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hL hζ) (by positivity)
  nlinarith

/-- The defects of all blocks add up to a sum over the pairs that lie two or three blocks apart. -/
theorem sum_blockDefect {L o B : ℕ} (hB : (n + o) / L < B) :
    ∑ i ∈ range B, blockDefect κ θ L o i = ∑ e : IntervalEdge n,
      if Apart L o e.1.1 e.1.2 then θ ^ 2 - (if κ e.1.1 = κ e.1.2 then 1 else 0) else 0 := by
  let F : Fin n → Fin n → ℝ := fun u w ↦ θ ^ 2 - if κ u = κ w then 1 else 0
  have h₁ (i : ℕ) : blockDefect κ θ L o i =
      ∑ u ∈ univ.filter (fun u : Fin n ↦ ((u : ℕ) + o) / L = i),
        ∑ w : Fin n, if Apart L o u w then F u w else 0 := by
    unfold blockDefect pairDefect
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u hu ↦ ?_
    have hu := mem_blk.mp hu
    rw [blk, blk, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun w _ ↦ ?_
    unfold Apart
    rw [hu]
    by_cases h₂ : ((w : ℕ) + o) / L = i + 2
    · have h₃ : ¬((w : ℕ) + o) / L = i + 3 := by omega
      rw [ite_eq_left h₂, ite_eq_right h₃, ite_eq_left (Or.inl h₂), add_zero]
    · by_cases h₃ : ((w : ℕ) + o) / L = i + 3
      · rw [ite_eq_right h₂, ite_eq_left h₃, ite_eq_left (Or.inr h₃), zero_add]
      · rw [ite_eq_right h₂, ite_eq_right h₃, ite_eq_right (not_or.mpr ⟨h₂, h₃⟩), zero_add]
  simp only [h₁]
  rw [sum_fiberwise_of_maps_to fun (u : Fin n) _ ↦ mem_range.mpr ((Nat.div_le_div_right
    (Nat.add_le_add_right u.2.le o)).trans_lt hB)]
  have h₂ (p : Fin n × Fin n) : (if Apart L o p.1 p.2 then F p.1 p.2 else 0) =
      if p.1 < p.2 then (if Apart L o p.1 p.2 then F p.1 p.2 else 0) else 0 := by
    split_ifs with h h' h' <;> try rfl
    exfalso
    have : ((p.2 : ℕ) + o) / L ≤ ((p.1 : ℕ) + o) / L :=
      Nat.div_le_div_right (Nat.add_le_add_right (not_lt.mp h') o)
    unfold Apart at h
    omega
  rw [← Fintype.sum_prod_type' (f := fun u w : Fin n ↦ if Apart L o u w then F u w else 0),
    sum_congr rfl fun p _ ↦ h₂ p, ← sum_filter]
  exact (sum_subtype _ (fun p ↦ by simp) _)

/-- Under the ceiling, a small defect of a block puts a dense cluster in it and in the blocks two
and three places further. -/
theorem exists_dense_of_defect {A L o i : ℕ} {η : ℝ} (hθ : θ ≤ 1) (hη : 0 < η) (hηθ : 8 * η ≤ θ)
    (hL : 0 < L) (ho : o < L) (hA : A ≤ θ * η / 24 * L)
    (hb : ∀ j, ((big κ A (blk n L o j)).card : ℝ) ≤ θ * (blk n L o j).card + θ * η / 24 * L)
    (hi : 1 ≤ i) (hn : (i + 4) * L ≤ n + o)
    (hG : blockDefect κ θ L o i ≤ θ * η / 6 * (L : ℝ) ^ 2) {q : ℕ} (hq : q = 2 ∨ q = 3) :
    ∃ x, (θ - 3 * η) * L ≤ (cls κ x ∩ blk n L o i).card ∧
      (θ - 3 * η) * L ≤ (cls κ x ∩ blk n L o (i + q)).card := by
  have hθ₀ : 0 < θ := by linarith
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hζ : 0 < θ * η / 24 := by positivity
  have hζ₁ : θ * η / 24 ≤ 1 := by nlinarith
  have hle (j : ℕ) : ((blk n L o j).card : ℝ) ≤ L := Nat.cast_le.mpr (card_blk_le hL o j)
  have hcard {j : ℕ} (hj : i ≤ j) (hj' : j ≤ i + 3) : (blk n L o j).card = L :=
    card_blk_eq hL ho (hi.trans hj) ((Nat.mul_le_mul_right L (by omega)).trans hn)
  have hge (j : ℕ) := pairDefect_ge (κ := κ) hθ₀.le hθ hζ.le hζ₁ (hle i) (hle j) hA (hb i) (hb j)
  have hpair : pairDefect κ θ (blk n L o i) (blk n L o (i + q)) ≤
      (θ * η / 6 + 4 * (θ * η / 24)) * (L : ℝ) ^ 2 := by
    unfold blockDefect at hG
    have h₂ := hge (i + 2)
    have h₃ := hge (i + 3)
    rcases hq with rfl | rfl <;> linarith
  have hbig {j : ℕ} (hj : i ≤ j) (hj' : j ≤ i + 3) :
      ((big κ A (blk n L o j)).card : ℝ) ≤ (θ + θ * η / 3) * L := by
    refine (hb j).trans ?_
    rw [hcard hj hj']
    nlinarith [mul_pos hζ hL']
  refine exists_common (A := A) hθ hη (by linarith) hL' (hle i) (hA.trans ?_)
    (hbig le_rfl (by omega)) (hbig (by omega) (by omega)) ?_
  · exact mul_le_mul_of_nonneg_right (by linarith) hL'.le
  · rw [pairDefect_eq, hcard le_rfl (by omega), hcard (by omega) (by omega)] at hpair
    nlinarith

end StatMech.Excess.Interface
