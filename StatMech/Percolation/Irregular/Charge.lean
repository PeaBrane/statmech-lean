module

public import StatMech.Percolation.Irregular.Level

/-!
# From one level to the next

Let `P` be a block of length `len m Γ 0` with halves `B` and `B'`, and let `F` be a random set of
points that depends on edges shorter than `L` only.

* `prob_not_joint_le`: the probability that no cluster has more than half of `F` in both halves,
  although a bad half is not revealed at length one, is a sum over the chains.
* `mean_loss_le`: the mean loss of `P` is at most the mean of the losses of `B` and `B'`, plus a
  small multiple of the largest probability of a bad block, plus small terms.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Chain
open Hidden (prob splice prob_mono prob_nonneg rates_nonneg)

variable {N Γ m c L : ℕ} {Fs : (IntervalEdge N → Bool) → Finset (Fin N)} {w : ℕ → Fin 3}
  {K : ℕ → ℝ≥0} {β : ℝ≥0} {τ t ϑ B : ℝ} {ω : Option (Fin Γ) × IntervalEdge N → Bool}

variable (m c Fs w ϑ) in
/-- A union of clusters divides the blocks of the chain of length `a`. -/
def Divided (a : ℕ) (ω : Option (Fin Γ) × IntervalEdge N → Bool) : Prop :=
  ∃ S : Finset (Fin N), (∀ x y, (layered N Γ).Linked (openBonds ω) x y → (x ∈ S ↔ y ∈ S)) ∧
    ∀ b ∈ upto Γ a, Divides (Fs (merge ω)) S ϑ (start m Γ c w b) (hlen m Γ b + hlen m Γ b)

theorem divided_congr {a : ℕ} {w' : ℕ → Fin 3} (h : ∀ i, i + 1 < a → w i = w' i) :
    Divided m c Fs w ϑ a ω ↔ Divided m c Fs w' ϑ a ω := by
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ forall_congr' fun b ↦
    forall_congr' fun hb ↦ ?_
  have hb := (mem_filter.mp hb).2
  rw [start_congr fun i hi ↦ h i (by omega)]

theorem sum_geometric_le {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ range n, ((j : ℝ) + 2) * ρ ^ (j + 1) ≤ 6 * ρ := by
  suffices ∑ j ∈ range n, ((j : ℝ) + 2) * ρ ^ (j + 1) + ρ * ((2 * n + 6) * (1 / 2) ^ n) ≤ 6 * ρ by
    have : 0 ≤ ρ * ((2 * n + 6) * (1 / 2) ^ n) := by positivity
    linarith
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    rw [sum_range_succ]
    have h₂ : ρ ^ (n + 1) ≤ ρ * (1 / 2) ^ n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ n) h₀
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ n + 2)
    have h₄ : ρ * ((2 * ((n + 1 : ℕ) : ℝ) + 6) * (1 / 2) ^ (n + 1)) =
        (n + 4) * (ρ * (1 / 2) ^ n) := by
      push_cast
      ring
    have h₅ : ρ * ((2 * (n : ℝ) + 6) * (1 / 2) ^ n) = (2 * n + 6) * (ρ * (1 / 2) ^ n) := by ring
    rw [h₄]
    rw [h₅] at ih
    linarith

/-- The assumptions on the parameters. The set `F` depends on short edges only, `β` is large, and
the blocks are much longer than `L`. -/
structure Setting (N Γ m L : ℕ) (Fs : (IntervalEdge N → Bool) → Finset (Fin N)) (β : ℝ≥0)
    (τ ϑ : ℝ) : Prop where
  local_ : ∀ ω ω' : IntervalEdge N → Bool, (∀ e, separation e < L → ω e = ω' e) → Fs ω = Fs ω'
  pos : 0 < m
  τ_pos : 0 < τ
  τ_le : 25 * τ ≤ ϑ
  short : 2 * L ≤ τ ^ 2 / 8 * m
  large : 64 * Joining.cutoff τ ^ 2 ≤ β
  large' : 128 * Joining.cutoff τ * Real.exp (Joining.cutoff τ) ≤ β * τ
  decay : 3 * Real.exp (-(τ ^ 2 / 16 * β)) ≤ 1 / 2

theorem le_two_hlen (m : ℕ) (b : Fin Γ) : m ≤ hlen m Γ b + hlen m Γ b := by
  have : m * 1 ≤ m * 2 ^ (Γ - b) := Nat.mul_le_mul_left m Nat.one_le_two_pow
  unfold hlen
  omega

variable (H : Setting N Γ m L Fs β τ ϑ)
include H

/-- The estimate for one chain, given the edges that are not hidden. -/
theorem given_divided_le {a : ℕ} (ha : a ≤ Γ) (hreg : Regular (Fs (merge ω)) ϑ m Γ c)
    (hrev : ¬Revealed m c L Fs w K β τ a ω) :
    given (chainRate K β L m Γ) (veil m c L Fs w a ω) (Divided m c Fs w ϑ a) ω ≤
      Real.exp (-(τ ^ 2 / 16 * β)) ^ a := by
  have key := given_divides_le (K := K) (β := β) (L := L) (F := Fs (merge ω))
    (h := hlen m Γ) (o := fun b ↦ start m Γ c w b) (s := upto Γ a) ω (hlen_pos H.pos) H.τ_pos rfl
    H.τ_le (fun b _ i ↦ ?_) (fun b _ ↦ H.short.trans ?_) H.large H.large' fun b hb i ↦ ?_
  · rw [card_upto ha] at key
    rw [← Real.exp_nat_mul]
    refine le_trans (le_of_eq (given_congr fun ω' ↦ ?_)) (key.trans_eq (by ring_nf))
    unfold Divided
    rw [set_splice H.local_]
  · have h (i : ℕ) (hi : i < 2) := hreg.half (w := w) H.pos b.2 hi
    cases i
    · simpa [hlen] using h 0 (by norm_num)
    · simpa [hlen] using h 1 (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_two_hlen m b)) (by positivity)
  · refine not_le.mp fun hle ↦ hrev ⟨b, hb, i, hle.trans_eq
      (given_congr (T := veil m c L Fs w a ω) fun ω' ↦ ?_)⟩
    rw [set_splice H.local_]
    rfl

variable (hB : ∀ w, ∀ b : Fin Γ, ∀ i, prob (chainRate K β L m Γ)
    (fun ω ↦ Regular (Fs (merge ω)) ϑ m Γ c ∧ Bad τ (layered N Γ) (openBonds ω) (Fs (merge ω))
      (side (start m Γ c w b) (hlen m Γ b) i) (hlen m Γ b)) ≤ B)
include hB

/-- The chains that end at length `j + 2`. -/
theorem prob_stop_le (w : ℕ → Fin 3) {j : ℕ} (hj : j + 2 ≤ Γ) :
    prob (chainRate K β L m Γ) (fun ω ↦ (Regular (Fs (merge ω)) ϑ m Γ c ∧
      ¬Revealed m c L Fs w K β τ (j + 1) ω ∧ Revealed m c L Fs w K β τ (j + 2) ω) ∧
        Divided m c Fs w ϑ (j + 1) ω) ≤
      Real.exp (-(τ ^ 2 / 16 * β)) ^ (j + 1) * (4 * (j + 2 : ℕ) * B) := by
  refine (prob_and_le (T := veil m c L Fs w (j + 1)) (fun ω ω' ↦ veil_splice H.local_ _ _)
    (fun ω ω' ↦ ?_) fun ω hω ↦ given_divided_le H (by omega) hω.1 hω.2.1).trans ?_
  · rw [set_splice H.local_, revealed_splice H.local_ le_rfl,
      revealed_splice H.local_ (by omega)]
  · refine mul_le_mul_of_nonneg_left (le_trans (prob_mono fun ω hω ↦ ?_)
      (prob_revealed_le H.local_ hj fun b _ i ↦ hB w b i)) (by positivity)
    exact ⟨hω.1, hω.2.2⟩

omit hB in
/-- The chains that do not end. -/
theorem prob_full_le (w : ℕ → Fin 3) :
    prob (chainRate K β L m Γ) (fun ω ↦ (Regular (Fs (merge ω)) ϑ m Γ c ∧
      ¬Revealed m c L Fs w K β τ Γ ω) ∧ Divided m c Fs w ϑ Γ ω) ≤
      Real.exp (-(τ ^ 2 / 16 * β)) ^ Γ := by
  refine (prob_and_le (T := veil m c L Fs w Γ) (fun ω ω' ↦ veil_splice H.local_ _ _)
    (fun ω ω' ↦ ?_) fun ω hω ↦ given_divided_le H le_rfl hω.1 hω.2).trans ?_
  · rw [set_splice H.local_, revealed_splice H.local_ le_rfl]
  · exact mul_le_of_le_one_right (by positivity) (Hidden.prob_le_one _ _)

/-- **Charging a failure to a chain.** -/
theorem prob_not_joint_le (hΓ : 0 < Γ) (hB₀ : 0 ≤ B) :
    prob (chainRate K β L m Γ) (fun ω ↦ Regular (Fs (merge ω)) ϑ m Γ c ∧
      ¬Revealed m c L Fs (fun _ ↦ 0) K β τ 1 ω ∧
        ¬Joint (layered N Γ) (openBonds ω) (Fs (merge ω)) c (m * 2 ^ Γ)) ≤
      72 * Real.exp (-(τ ^ 2 / 16 * β)) * B + (3 * Real.exp (-(τ ^ 2 / 16 * β))) ^ Γ := by
  set δ := Real.exp (-(τ ^ 2 / 16 * β)) with hδ
  have hδ₀ : 0 < δ := Real.exp_pos _
  let P₁ (j : ℕ) (w : ℕ → Fin 3) (ω : Option (Fin Γ) × IntervalEdge N → Bool) : Prop :=
    (Regular (Fs (merge ω)) ϑ m Γ c ∧ ¬Revealed m c L Fs w K β τ (j + 1) ω ∧
      Revealed m c L Fs w K β τ (j + 2) ω) ∧ Divided m c Fs w ϑ (j + 1) ω
  let P₂ (w : ℕ → Fin 3) (ω : Option (Fin Γ) × IntervalEdge N → Bool) : Prop :=
    (Regular (Fs (merge ω)) ϑ m Γ c ∧ ¬Revealed m c L Fs w K β τ Γ ω) ∧ Divided m c Fs w ϑ Γ ω
  have hϑ : 0 < ϑ := by linarith [H.τ_pos, H.τ_le]
  have hcover (ω : Option (Fin Γ) × IntervalEdge N → Bool)
      (hω : Regular (Fs (merge ω)) ϑ m Γ c ∧ ¬Revealed m c L Fs (fun _ ↦ 0) K β τ 1 ω ∧
        ¬Joint (layered N Γ) (openBonds ω) (Fs (merge ω)) c (m * 2 ^ Γ)) :
      (∃ j ∈ range (Γ - 1), ∃ w ∈ words (j + 2), P₁ j w ω) ∨ ∃ w ∈ words Γ, P₂ w ω := by
    obtain ⟨hreg, h₁, hJ⟩ := hω
    have hhalf (i : ℕ) (hi : i < 2) := hreg.half (w := fun _ ↦ 0) H.pos hΓ hi
    simp only [Nat.sub_zero, start] at hhalf
    obtain ⟨S, hS, hdiv⟩ := exists_divides (layered N Γ) (openBonds ω) (F := Fs (merge ω)) hϑ
      (Nat.mul_pos H.pos (by positivity)) (by simpa using hhalf 0 (by norm_num))
      (by simpa using hhalf 1 (by norm_num)) hJ
    obtain ⟨w, hw⟩ := exists_word hreg H.pos (S := S) (by
      rw [len_eq_two hΓ, Nat.sub_zero]
      exact hdiv)
    have hall (a : ℕ) : Divided m c Fs w ϑ a ω :=
      ⟨S, hS, fun b _ ↦ by rw [hlen_add]; exact hw b b.2⟩
    have hcut {a a' : ℕ} (ha : a ≤ a') (i : ℕ) (hi : i + 1 < a) : cut a' w i = w i :=
      ite_eq_left (by omega)
    have hw₁ : ¬Revealed m c L Fs w K β τ 1 ω := by
      rwa [← revealed_congr (w := fun _ ↦ 0) (w' := w) fun i hi ↦ absurd hi (by omega)]
    by_cases hlast : Revealed m c L Fs w K β τ Γ ω
    · left
      have hex : ∃ a, Revealed m c L Fs w K β τ a ω := ⟨Γ, hlast⟩
      have hfind := Nat.find_spec hex
      have hle : Nat.find hex ≤ Γ := Nat.find_min' hex hlast
      have hge : 2 ≤ Nat.find hex := by
        by_contra! hlt
        rcases (by omega : Nat.find hex = 0 ∨ Nat.find hex = 1) with h | h
        · rw [h] at hfind
          obtain ⟨b, hb, -⟩ := hfind
          exact absurd (mem_filter.mp hb).2 (Nat.not_lt_zero _)
        · rw [h] at hfind
          exact hw₁ hfind
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hge
      have hmin : ¬Revealed m c L Fs w K β τ (j + 1) ω := Nat.find_min hex (by omega)
      rw [hj] at hfind
      refine ⟨j, mem_range.mpr (by omega), cut (j + 2) w, cut_mem _ _, ⟨hreg, ?_, ?_⟩, ?_⟩
      · rwa [revealed_congr (hcut (by omega))]
      · rwa [revealed_congr (hcut le_rfl)]
      · rw [divided_congr (hcut (by omega))]
        exact hall _
    · right
      refine ⟨cut Γ w, cut_mem _ _, ⟨hreg, ?_⟩, ?_⟩
      · rwa [revealed_congr (hcut le_rfl)]
      · rw [divided_congr (hcut le_rfl)]
        exact hall _
  have hcard (a : ℕ) : (#(words (a + 1)) : ℝ) ≤ 3 ^ a := by
    exact_mod_cast card_words_le (a + 1)
  calc _ ≤ prob (chainRate K β L m Γ) (fun ω ↦ ∃ j ∈ range (Γ - 1), ∃ w ∈ words (j + 2), P₁ j w ω) +
        prob (chainRate K β L m Γ) (fun ω ↦ ∃ w ∈ words Γ, P₂ w ω) :=
        (prob_mono hcover).trans (Hidden.prob_or_le _ _ _)
    _ ≤ ∑ j ∈ range (Γ - 1), ∑ w ∈ words (j + 2), prob (chainRate K β L m Γ) (P₁ j w) +
        ∑ w ∈ words Γ, prob (chainRate K β L m Γ) (P₂ w) :=
        add_le_add ((Hidden.prob_exists_le _ _ _).trans
          (sum_le_sum fun j _ ↦ Hidden.prob_exists_le _ _ _)) (Hidden.prob_exists_le _ _ _)
    _ ≤ ∑ j ∈ range (Γ - 1), 4 * B * (((j : ℝ) + 2) * (3 * δ) ^ (j + 1)) + (3 * δ) ^ Γ := by
        refine add_le_add (sum_le_sum fun j hj ↦ ?_) ?_
        · have hj : j + 2 ≤ Γ := by
            have := mem_range.mp hj
            omega
          refine (sum_le_sum fun w _ ↦ prob_stop_le H hB w hj).trans ?_
          rw [sum_const, nsmul_eq_mul]
          refine (mul_le_mul_of_nonneg_right (hcard (j + 1)) (by positivity)).trans_eq ?_
          rw [mul_pow]
          push_cast
          ring
        · refine (sum_le_sum fun w _ ↦ prob_full_le H w).trans ?_
          rw [sum_const, nsmul_eq_mul, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine le_trans (Nat.cast_le.mpr (card_words_le Γ)) ?_
          push_cast
          exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    _ ≤ _ := by
        rw [← mul_sum]
        have := mul_le_mul_of_nonneg_left
          (sum_geometric_le (by positivity) H.decay (Γ - 1)) (by positivity : 0 ≤ 4 * B)
        linarith

omit H hB in
theorem chainRate_eq : (chainRate K β L m Γ : Option (Fin Γ) × IntervalEdge N → ℝ≥0) =
    layerRate K β L fun b : Fin Γ ↦ len m Γ b := by
  simp only [chainRate, hlen_add]

omit H hB in
/-- The layers do not change the law of the edges. -/
theorem bitMean_chainRate (hL : 0 < L) (hm : 0 < m)
    (hK : ∀ d, L ≤ d → 4 / 3 * β / (d : ℝ) ^ 2 ≤ K d) (f : (IntervalEdge N → Bool) → ℝ) :
    bitMean (fun p : Option (Fin Γ) × IntervalEdge N ↦ (chainRate K β L m Γ p : ℝ))
      (fun ω ↦ f (merge ω)) = bitMean (fun e ↦ (rate K N e : ℝ)) f := by
  rw [chainRate_eq]
  refine bitMean_merge (fun d ↦ ?_) f
  by_cases hd : L ≤ d
  · exact NNReal.coe_le_coe.mp ((sum_part_le hL hm hd).trans (hK d hd))
  · simp [part, hd]

/-- A bad half of the block itself is rarely revealed. -/
theorem prob_revealed_one_le (hΓ : 0 < Γ) : prob (chainRate K β L m Γ)
    (fun ω ↦ Regular (Fs (merge ω)) ϑ m Γ c ∧ Revealed m c L Fs (fun _ ↦ 0) K β τ 1 ω) ≤
      4 * B := by
  have := prob_revealed_le (w := fun _ ↦ 0) (K := K) (β := β) (τ := τ) (ϑ := ϑ) (c := c) H.local_
    hΓ fun b _ i ↦ hB (fun _ ↦ 0) b i
  simpa using this

/-- Two large clusters are unlikely on this event. -/
theorem prob_revealed_two_le (hΓ : 0 < Γ) {μ : ℝ} (hμ : 0 < μ) (hLμ : 2 * L ≤ μ ^ 2 / 2 * m)
    (hβμ : 1 ≤ β * μ) (hβm : (β : ℝ) ≤ m) : prob (chainRate K β L m Γ)
    (fun ω ↦ (Regular (Fs (merge ω)) ϑ m Γ c ∧ Revealed m c L Fs (fun _ ↦ 0) K β τ 1 ω) ∧
      Twofold (layered N Γ) (openBonds ω) (Fs (merge ω)) μ c (m * 2 ^ Γ + m * 2 ^ Γ)) ≤
      36 / (√(β * μ) * μ ^ 2) * (4 * B) := by
  refine (prob_and_le (T := veil m c L Fs (fun _ ↦ 0) 1) (fun ω ω' ↦ veil_splice H.local_ _ _)
    (fun ω ω' ↦ ?_) fun ω _ ↦ ?_).trans
      (mul_le_mul_of_nonneg_left (prob_revealed_one_le H hB hΓ) (by positivity))
  · rw [set_splice H.local_, revealed_splice H.local_ le_rfl]
  have hs : upto Γ 1 = {(⟨0, hΓ⟩ : Fin Γ)} := by
    ext b
    simp only [upto, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
    omega
  have hn : (m : ℝ) ≤ (hlen m Γ ⟨0, hΓ⟩ + hlen m Γ ⟨0, hΓ⟩ : ℕ) :=
    Nat.cast_le.mpr (le_two_hlen m _)
  have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr H.pos
  have key := given_two_le (K := K) (β := β) (L := L) (F := Fs (merge ω)) (h := hlen m Γ)
    (o := fun b ↦ start m Γ c (fun _ ↦ 0) b) ω (b := ⟨0, hΓ⟩) (hlen_pos H.pos) hμ
    (hLμ.trans (mul_le_mul_of_nonneg_left hn (by positivity))) hβμ (by nlinarith)
  rw [← hs] at key
  refine le_trans (le_of_eq (given_congr (T := veil m c L Fs (fun _ ↦ 0) 1 ω) fun ω' ↦ ?_)) key
  rw [set_splice H.local_]
  rfl

/-- The step for the network with layers. -/
theorem mean_loss_layered_le (hΓ : 0 < Γ) {μ : ℝ} (hμ : 0 < μ) (hLμ : 2 * L ≤ μ ^ 2 / 2 * m)
    (hβμ : 1 ≤ β * μ) (hβm : (β : ℝ) ≤ m) (hB₀ : 0 ≤ B) :
    bitMean (fun p : Option (Fin Γ) × IntervalEdge N ↦ (chainRate K β L m Γ p : ℝ))
        (fun ω ↦ loss (layered N Γ) (openBonds ω) (Fs (merge ω)) c (m * 2 ^ Γ + m * 2 ^ Γ)) ≤
      1 / 2 * (bitMean (fun p : Option (Fin Γ) × IntervalEdge N ↦ (chainRate K β L m Γ p : ℝ))
          (fun ω ↦ loss (layered N Γ) (openBonds ω) (Fs (merge ω)) c (m * 2 ^ Γ)) +
        bitMean (fun p : Option (Fin Γ) × IntervalEdge N ↦ (chainRate K β L m Γ p : ℝ))
          (fun ω ↦ loss (layered N Γ) (openBonds ω) (Fs (merge ω)) (c + m * 2 ^ Γ) (m * 2 ^ Γ))) +
      prob (chainRate K β L m Γ) (fun ω ↦ ¬Regular (Fs (merge ω)) ϑ m Γ c) +
      (4 * μ + 144 / (√(β * μ) * μ ^ 2) + 72 * Real.exp (-(τ ^ 2 / 16 * β))) * B +
      (3 * Real.exp (-(τ ^ 2 / 16 * β))) ^ Γ := by
  have h₁ := prob_revealed_one_le H hB hΓ
  have h₂ := prob_revealed_two_le H hB hΓ hμ hLμ hβμ hβm
  have h₃ := prob_not_joint_le H hB hΓ hB₀
  refine (bitMean_le (rates_nonneg _) fun ω ↦ loss_le_cases (Nat.mul_pos H.pos (by positivity))
    hμ.le (Regular (Fs (merge ω)) ϑ m Γ c)
      (Revealed m c L Fs (fun _ ↦ 0) K β τ 1 ω)).trans ?_
  rw [bitMean_add, bitMean_const_mul, bitMean_add, bitMean_add, bitMean_add, bitMean_const_mul,
    bitMean_add, Hidden.bitMean_ite, Hidden.bitMean_ite, Hidden.bitMean_ite, Hidden.bitMean_ite]
  have h₄ := mul_le_mul_of_nonneg_left h₁ hμ.le
  have h₅ : 36 / (√(β * μ) * μ ^ 2) * (4 * B) = 144 / (√(β * μ) * μ ^ 2) * B := by ring
  rw [h₅] at h₂
  linarith

omit hB in
/-- **From one level to the next.** The mean loss of a block is at most the mean of the losses of
its halves, the probability that `F` is not regular, a small multiple of the largest probability `B`
of a bad block, and the probability that a set divides all blocks of a chain of length `Γ`. -/
theorem mean_loss_le (hΓ : 0 < Γ) (hL : 0 < L) (hK : ∀ d, L ≤ d → 4 / 3 * β / (d : ℝ) ^ 2 ≤ K d)
    {μ : ℝ} (hμ : 0 < μ) (hLμ : 2 * L ≤ μ ^ 2 / 2 * m) (hβμ : 1 ≤ β * μ) (hβm : (β : ℝ) ≤ m)
    (hB₀ : 0 ≤ B) (hB : ∀ w, ∀ b < Γ, ∀ i, prob (rate K N)
      (fun ω ↦ Regular (Fs ω) ϑ m Γ c ∧ Bad τ (interval N) (openBonds ω) (Fs ω)
        (side (start m Γ c w b) (m * 2 ^ (Γ - b)) i) (m * 2 ^ (Γ - b))) ≤ B) :
    bitMean (fun e ↦ (rate K N e : ℝ))
        (fun ω ↦ loss (interval N) (openBonds ω) (Fs ω) c (m * 2 ^ Γ + m * 2 ^ Γ)) ≤
      1 / 2 * (bitMean (fun e ↦ (rate K N e : ℝ))
          (fun ω ↦ loss (interval N) (openBonds ω) (Fs ω) c (m * 2 ^ Γ)) +
        bitMean (fun e ↦ (rate K N e : ℝ))
          (fun ω ↦ loss (interval N) (openBonds ω) (Fs ω) (c + m * 2 ^ Γ) (m * 2 ^ Γ))) +
      prob (rate K N) (fun ω ↦ ¬Regular (Fs ω) ϑ m Γ c) +
      (4 * μ + 144 / (√(β * μ) * μ ^ 2) + 72 * Real.exp (-(τ ^ 2 / 16 * β))) * B +
      (3 * Real.exp (-(τ ^ 2 / 16 * β))) ^ Γ := by
  have htrans (f : (IntervalEdge N → Bool) → ℝ) :=
    bitMean_chainRate (N := N) (Γ := Γ) hL H.pos hK f
  have hloss (ω : Option (Fin Γ) × IntervalEdge N → Bool) (o n : ℕ) :
      loss (interval N) (openBonds (merge ω)) (Fs (merge ω)) o n =
        loss (layered N Γ) (openBonds ω) (Fs (merge ω)) o n := by
    simp only [loss, held_merge]
  have hprob (P : (IntervalEdge N → Bool) → Prop) :
      prob (chainRate K β L m Γ) (fun ω ↦ P (merge ω)) = prob (rate K N) P :=
    htrans fun ω ↦ if P ω then 1 else 0
  have key := mean_loss_layered_le (c := c) H (K := K) (B := B) (fun w b i ↦ by
    refine le_trans (le_of_eq ?_) (hB w b b.2 i)
    refine Eq.trans ?_ (hprob _)
    simp only [Bad, held_merge, hlen]) hΓ hμ hLμ hβμ hβm hB₀
  rw [← htrans, ← htrans, ← htrans, ← hprob]
  simp only [hloss]
  exact key

end Chain
end StatMech.Excess
