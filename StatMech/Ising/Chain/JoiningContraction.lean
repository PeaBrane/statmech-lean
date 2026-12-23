module

public import StatMech.Ising.Chain.JoiningDomination
public import StatMech.RandomCurrent.Monotonicity

/-!
# Leaving a window in the free random-cluster measure

In the free random-cluster measure of a long interval the probability that a point of a shorter
interval is joined to the outside of it is at most the mean of its spin in the shorter interval with
plus spins outside. The points outside are identified, which increases the measure. The pairs from a
point to the outside then have at most the total coupling of the field of the plus spins.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.RandomCurrent
open StatMech.RandomCurrent.Mixing (isingFK event activity activity_nonneg fk_linked)
open StatMech.Excess
namespace StatMech.IsingChain

variable {K : ℕ → ℝ≥0}

/-- The mean of one spin in fields is a correlation with one extra site. -/
theorem mean_eq_corr (K : ℕ → ℝ≥0) (n : ℕ) (g : Fin n → ℝ) (i : Fin n) :
    mean K n g (fun σ ↦ spin (σ i)) =
      corr (ghostNetwork (line n)) (ghostCoupling (coupling K n) g) (pair (some i) none) := by
  have h (σ : Fin n → Bit) : fieldWeight (line n) (coupling K n) g σ = weight K n g σ := by
    rw [fieldWeight, spinWeight, weight, ← Real.exp_add, Fintype.sum_prod_type]
    congr 2
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_subset (subset_univ (Ioi x)) fun y _ hy ↦ by
      simp [coupling, show ¬ x < y by simpa using hy]]
    refine sum_congr rfl fun y hy ↦ ?_
    simp [coupling, line, mem_Ioi.mp hy]
  rw [corr_ghost_eq_magnetization, mean, partition]
  simp only [h, mul_comm]

namespace JoiningContraction

/-! ### Identifying sites -/

section Identify
variable {V V' E : Type*} [Fintype V] [Fintype V'] [Fintype E] {G : Network V E}
  {G' : Network V' E} {φ : V → V'} {J : E → ℝ}

/-- Identifying sites increases the random-cluster measure. -/
theorem event_le_of_map (hJ : ∀ e, 0 ≤ J e) (hs : ∀ e, G'.src e = φ (G.src e))
    (hd : ∀ e, G'.dst e = φ (G.dst e)) {P : Finset E → Prop} (hP : Monotone P) :
    event (isingFK G J hJ) P ≤ event (isingFK G' J hJ) P := by
  refine Weight.expect_holley _ _ (fun A B ↦ ?_) (monotone_event hP)
  change Network.bondMass _ A * 2 ^ G.count A * (Network.bondMass _ B * 2 ^ G'.count B) ≤
    Network.bondMass _ (A ∩ B) * 2 ^ G.count (A ∩ B) *
      (Network.bondMass _ (A ∪ B) * 2 ^ G'.count (A ∪ B))
  have h := JoiningDomination.count_map_le G G' φ id hs hd A B
  have h1 : A.filter (fun e ↦ id e ∈ B) = A ∩ B := filter_mem_eq_inter
  rw [h1, image_id, union_comm] at h
  have h2 : Network.bondMass (activity J) A * Network.bondMass (activity J) B =
      Network.bondMass (activity J) (A ∩ B) * Network.bondMass (activity J) (A ∪ B) := by
    unfold Network.bondMass
    rw [mul_comm (∏ e ∈ A ∩ B, _), prod_union_inter]
  have h3 : 0 ≤ Network.bondMass (activity J) (A ∩ B) * Network.bondMass (activity J) (A ∪ B) :=
    mul_nonneg (prod_nonneg fun e _ ↦ activity_nonneg hJ e)
      (prod_nonneg fun e _ ↦ activity_nonneg hJ e)
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Network.bondMass _ (A ∩ B)), h2, ← pow_add, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h) h3

end Identify

/-! ### The outside of a window as one site -/

variable {s n W : ℕ}

/-- The points outside the window `{s, …, s + n - 1}` are sent to one extra site. -/
def toWindow (s n : ℕ) {W : ℕ} (y : Fin W) : Option (Fin n) :=
  if h : s ≤ y ∧ (y : ℕ) < s + n then some ⟨y - s, by omega⟩ else none

theorem toWindow_shift (hW : s + n ≤ W) (i : Fin n) : toWindow s n (shift s hW i) = some i := by
  have := i.isLt
  rw [toWindow, dite_eq_left (by simp only [shift]; omega)]
  exact congrArg some (Fin.ext (by simp only [shift]; omega))

theorem toWindow_of_out {y : Fin W} (hy : (y : ℕ) < s ∨ s + n ≤ y) :
    toWindow s n y = none := by
  rw [toWindow, dite_eq_right (by omega)]

/-- The points outside the window. -/
def out (s n W : ℕ) : Finset (Fin W) := univ.filter fun y ↦ (y : ℕ) < s ∨ s + n ≤ y

theorem sum_window (hW : s + n ≤ W) (F : Fin W → ℝ) :
    ∑ y, F y = ∑ i : Fin n, F (shift s hW i) + ∑ y ∈ out s n W, F y := by
  rw [← sum_compl_add_sum (out s n W), ← sum_image fun _ _ _ _ h ↦ shift_injective s hW h]
  congr 1
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext y
  simp only [out, mem_compl, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    exact ⟨⟨y - s, by omega⟩, Fin.ext (by simp only [shift]; omega)⟩
  · rintro ⟨i, rfl⟩
    have := i.isLt
    simp only [shift]
    omega

/-- The interval with the points outside the window identified. -/
def wired (s n W : ℕ) : Network (Option (Fin n)) (IntervalEdge W) :=
  ⟨fun e ↦ toWindow s n e.1.1, fun e ↦ toWindow s n e.1.2⟩

/-- The total coupling of a point of the window to the points outside. -/
def outField (K : ℕ → ℝ≥0) (s n W : ℕ) (i : Fin n) : ℝ :=
  ∑ y ∈ out s n W, if s + (i : ℕ) < y then (K (y - (s + i)) : ℝ) else K (s + i - y)

theorem outField_le (hK : Summable K) (i : Fin n) :
    outField K s n W i ≤ plusField K n 0 i := by
  have hK' : Summable fun d ↦ (K d : ℝ) := NNReal.summable_coe.mpr hK
  have hi := i.isLt
  have hsplit : outField K s n W i = ∑ y ∈ univ.filter (fun y : Fin W ↦ (y : ℕ) < s),
        (K (s + i - y) : ℝ) +
      ∑ y ∈ univ.filter (fun y : Fin W ↦ s + n ≤ (y : ℕ)), (K (y - (s + i)) : ℝ) := by
    have h : out s n W = (univ.filter fun y : Fin W ↦ (y : ℕ) < s) ∪
        univ.filter fun y : Fin W ↦ s + n ≤ (y : ℕ) := by
      ext y
      simp [out]
    rw [outField, h, sum_union (disjoint_left.mpr fun y h1 h2 ↦ by
      have h1 := (mem_filter.mp h1).2
      have h2 := (mem_filter.mp h2).2
      omega)]
    congr 1
    · refine sum_congr rfl fun y hy ↦ ite_eq_right ?_
      have := (mem_filter.mp hy).2
      omega
    · refine sum_congr rfl fun y hy ↦ ite_eq_left ?_
      have := (mem_filter.mp hy).2
      omega
  rw [hsplit, plusField, zero_add]
  refine add_le_add ?_ ?_
  · have hs : Summable fun k : ℕ ↦ (K (i + 1 + k) : ℝ) :=
      hK'.comp_injective fun a b h ↦ by simpa using h
    refine le_trans (le_of_eq ?_) (hs.sum_le_tsum
      ((univ.filter fun y : Fin W ↦ (y : ℕ) < s).image fun y : Fin W ↦
        s - 1 - (y : ℕ))
      fun _ _ ↦ NNReal.coe_nonneg _)
    rw [sum_image fun x hx y hy hxy ↦ by
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      exact Fin.ext (by omega)]
    refine sum_congr rfl fun y hy ↦ ?_
    have := (mem_filter.mp hy).2
    congr 2
    omega
  · have hs : Summable fun k : ℕ ↦ (K (n - i + k) : ℝ) :=
      hK'.comp_injective fun a b h ↦ by simpa using h
    refine le_trans (le_of_eq ?_) (hs.sum_le_tsum
      ((univ.filter fun y : Fin W ↦ s + n ≤ (y : ℕ)).image fun y : Fin W ↦
        (y : ℕ) - (s + n))
      fun _ _ ↦ NNReal.coe_nonneg _)
    rw [sum_image fun x hx y hy hxy ↦ by
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      exact Fin.ext (by omega)]
    refine sum_congr rfl fun y hy ↦ ?_
    have := (mem_filter.mp hy).2
    congr 2
    omega

/-- A sum over the pairs of an interval as a double sum over its points. -/
theorem sum_intervalEdge (F : Fin W → Fin W → ℝ) :
    ∑ e : IntervalEdge W, F e.1.1 e.1.2 = ∑ x, ∑ y, if x < y then F x y else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun x y ↦ if x < y then F x y else 0), ← sum_filter]
  exact (sum_subtype _ (fun p ↦ by simp) fun p : Fin W × Fin W ↦ F p.1 p.2).symm

/-- The energy with the outside identified is that of the window in the field `outField`, up to a
constant. -/
theorem spinWeight_wired (hW : s + n ≤ W) : ∃ c : ℝ, 0 < c ∧ ∀ σ : Option (Fin n) → Bit,
    spinWeight (wired s n W) (fun e ↦ (rate K W e : ℝ)) σ =
      c * spinWeight (ghostNetwork (line n))
        (ghostCoupling (coupling K n) (outField K s n W)) σ := by
  refine ⟨Real.exp (∑ x ∈ out s n W, ∑ y ∈ out s n W, if x < y then (K (y - x) : ℝ) else 0),
    Real.exp_pos _, fun σ ↦ ?_⟩
  set τ : Fin W → ℝ := fun y ↦ spin (σ (toWindow s n y)) with hτ
  have hin (i : Fin n) : τ (shift s hW i) = spin (σ (some i)) := by
    simp only [hτ, toWindow_shift]
  have hout {y : Fin W} (hy : y ∈ out s n W) : τ y = spin (σ none) := by
    simp only [hτ, toWindow_of_out (mem_filter.mp hy).2]
  set G : Fin W → Fin W → ℝ := fun x y ↦ if x < y then K (y - x) * (τ x * τ y) else 0 with hG
  have h1 : ∑ e : IntervalEdge W, (rate K W e : ℝ) *
      (spin (σ ((wired s n W).src e)) * spin (σ ((wired s n W).dst e))) = ∑ x, ∑ y, G x y :=
    sum_intervalEdge fun x y ↦ K (y - x) * (τ x * τ y)
  have h2 : ∑ i : Fin n, ∑ l : Fin n, G (shift s hW i) (shift s hW l) =
      ∑ e : Fin n × Fin n, coupling K n e * (spin (σ (some e.1)) * spin (σ (some e.2))) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [hG, hin, coupling]
    by_cases h : i < l
    · have h' : shift s hW i < shift s hW l := Nat.add_lt_add_right h s
      have h'' : ((shift s hW l : Fin W) : ℕ) - (shift s hW i : Fin W) = l - i := by
        simp only [shift]
        omega
      rw [ite_eq_left h, ite_eq_left h', h'']
    · have h' : ¬ shift s hW i < shift s hW l := fun h' ↦ h (Nat.lt_of_add_lt_add_right h')
      rw [ite_eq_right h, ite_eq_right h', zero_mul]
  have h3 : ∑ i : Fin n, ∑ y ∈ out s n W, G (shift s hW i) y +
      ∑ x ∈ out s n W, ∑ i : Fin n, G x (shift s hW i) =
        ∑ i : Fin n, outField K s n W i * (spin (σ (some i)) * spin (σ none)) := by
    rw [sum_comm (s := out s n W), ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [outField, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun y hy ↦ ?_
    have hy' := (mem_filter.mp hy).2
    have hi := i.isLt
    have hv : ((shift s hW i : Fin W) : ℕ) = s + i := by simp only [shift]; omega
    simp only [hG, hin, hout hy, Fin.lt_def, hv]
    by_cases h : s + (i : ℕ) < y
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega), zero_add,
        mul_comm (spin (σ none))]
  have h4 : ∑ x ∈ out s n W, ∑ y ∈ out s n W, G x y =
      ∑ x ∈ out s n W, ∑ y ∈ out s n W, if x < y then (K (y - x) : ℝ) else 0 := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    simp only [hG, hout hx, hout hy, spin_mul_self, mul_one]
  have h5 : ∑ x, ∑ y, G x y = ∑ x ∈ out s n W, ∑ y ∈ out s n W, G x y +
      (∑ i : Fin n, ∑ l : Fin n, G (shift s hW i) (shift s hW l) +
        (∑ i : Fin n, ∑ y ∈ out s n W, G (shift s hW i) y +
          ∑ x ∈ out s n W, ∑ i : Fin n, G x (shift s hW i))) := by
    simp only [sum_window hW, sum_add_distrib]
    ring
  rw [spinWeight, spinWeight, ← Real.exp_add, h1, h5, h2, h3, h4, Fintype.sum_sum_type]
  rfl

theorem corr_wired (hW : s + n ≤ W) (i : Fin n) :
    corr (wired s n W) (fun e ↦ (rate K W e : ℝ)) (pair (some i) none) =
      mean K n (outField K s n W) fun σ ↦ spin (σ i) := by
  obtain ⟨c, hc, h⟩ := spinWeight_wired (K := K) hW
  rw [mean_eq_corr, corr_pair_eq_spin, corr_pair_eq_spin]
  simp only [h, mul_left_comm _ c, ← mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

theorem mean_mono_field {n : ℕ} {g g' : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i) (h : g ≤ g') (i : Fin n) :
    mean K n g (fun σ ↦ spin (σ i)) ≤ mean K n g' fun σ ↦ spin (σ i) := by
  rw [mean_eq_corr, mean_eq_corr]
  refine corr_mono_coupling _ (fun e ↦ ?_) (fun e ↦ ?_) _
  · cases e with
    | inl e => exact coupling_nonneg K n e
    | inr x => exact hg x
  · cases e with
    | inl e => exact le_rfl
    | inr x => exact h x

end JoiningContraction

open JoiningContraction

/-- **Leaving a window.** In the free random-cluster measure on `W` points, the probability that the
point `i` of the window `{s, …, s + n - 1}` is joined to a point outside the window is at most the
mean of the spin at `i` in the window with all spins outside equal to `+1`. -/
theorem event_exit_le (hK : Summable K) {s n W : ℕ} (hW : s + n ≤ W) (i : Fin n) :
    event (chainFK K W) (fun A ↦ ∃ y : Fin W, ((y : ℕ) < s ∨ s + n ≤ y) ∧
      (interval W).Linked A (shift s hW i) y) ≤
        mean K n (plusField K n 0) fun σ ↦ spin (σ i) := by
  have hJ (e : IntervalEdge W) : 0 ≤ (rate K W e : ℝ) := NNReal.coe_nonneg _
  have hmono : Monotone fun A ↦ (wired s n W).Linked A (some i) none :=
    fun _ _ h h' ↦ (wired s n W).linked_mono _ h h'
  calc _ ≤ event (chainFK K W) fun A ↦ (wired s n W).Linked A (some i) none := by
        refine Weight.expect_mono _ fun A ↦ ?_
        by_cases h : ∃ y : Fin W, ((y : ℕ) < s ∨ s + n ≤ y) ∧
          (interval W).Linked A (shift s hW i) y
        · obtain ⟨y, hy, hl⟩ := h
          have hl' := linked_map (G := wired s n W) (G' := interval W) (f := toWindow s n)
            (ι := id) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ he ↦ he) hl
          rw [toWindow_shift, toWindow_of_out hy] at hl'
          rw [ite_eq_left ⟨y, hy, hl⟩, ite_eq_left hl']
        · rw [ite_eq_right h]
          split_ifs <;> norm_num
    _ ≤ event (isingFK (wired s n W) (fun e ↦ (rate K W e : ℝ)) hJ)
          fun A ↦ (wired s n W).Linked A (some i) none :=
        event_le_of_map (φ := toWindow s n) hJ (fun _ ↦ rfl) (fun _ ↦ rfl) hmono
    _ = mean K n (outField K s n W) fun σ ↦ spin (σ i) := by
        rw [fk_linked, corr_wired hW]
    _ ≤ _ := mean_mono_field (fun i ↦ sum_nonneg fun y _ ↦ by
        split_ifs <;> exact NNReal.coe_nonneg _) (outField_le hK) i

end StatMech.IsingChain
