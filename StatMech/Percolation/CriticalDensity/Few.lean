module

public import StatMech.Percolation.CriticalDensity.InterfaceCount
public import StatMech.Percolation.CriticalDensity.OneScale

/-!
# Few interfaces

Along scales with running minima of the deficit, a long interval is filled by few clusters: for
every `ε > 0` there is `M` such that at every resolution all but `M` cells are filled at density
`θ_K - ε` by one internal cluster, which changes at most `M` times from cell to cell.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Config)
namespace StatMech.Excess

variable {K : ℕ → ℝ≥0}

namespace Interface

theorem FewInterfaces.mono {n m M M' : ℕ} {t : ℝ} {ω : Config 1} (h : FewInterfaces n m M t ω)
    (hM : M ≤ M') : FewInterfaces n m M' t ω := by
  obtain ⟨f, h₁, h₂⟩ := h
  exact ⟨f, h₁.trans hM, h₂.trans hM⟩

/-- Under the ceiling, few blocks with a large defect leave few interfaces. -/
theorem fewInterfaces_of_few_defects {n A L o m B M : ℕ} {ω : Config 1} {θ η t e : ℝ}
    (hθ : θ ≤ 1) (hη : 0 < η) (hηθ : 8 * η ≤ θ) (hn : 0 < n) (hL : 0 < L) (hm : 0 < m) (ho : o < L)
    (hA : A ≤ θ * η / 24 * L) (hB : (n + o) / L < B) (he : 0 ≤ e) (ht : t + e ≤ θ - 3 * η)
    (hLm : 2 * L * m ≤ e * ((n : ℝ) - m)) (hc : Ceil n A L o θ (θ * η / 24) (label n (see 0 n ω)))
    (hM : ((range B).filter fun i ↦ θ * η / 6 * (L : ℝ) ^ 2 <
      blockDefect (label n (see 0 n ω)) θ L o i).card < M) :
    FewInterfaces n m (2 * M + 6) t ω := by
  have hθ₀ : 0 < θ := by linarith
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set κ := label n (see 0 n ω) with hκ
  set E := (range B).filter fun i ↦ θ * η / 6 * (L : ℝ) ^ 2 < blockDefect κ θ L o i with hE
  -- In every block choose the cluster with the most points.
  choose f hf using fun p : ℕ ↦ Finite.exists_max fun x ↦ (cls κ x ∩ blk n L o p).card
  set q := (n + o) / L with hq
  let S := (((E ∪ E.image (· - 1)) ∪ {0}) ∪ Ico (q - 4) q)
  have hS : S.card ≤ 2 * M + 6 := by
    refine (card_union_le _ _).trans ?_
    have h₁ := card_union_le (E ∪ E.image (· - 1)) {0}
    have h₂ := card_union_le E (E.image (· - 1))
    have h₃ := card_image_le (s := E) (f := (· - 1))
    rw [card_singleton] at h₁
    rw [Nat.card_Ico]
    omega
  refine FewInterfaces.mono (fewInterfaces_of_blocks (f := f) (o := o) (S := S) hL hm
    (t₁ := θ - 3 * η) (by linarith) (by linarith) he ht hLm fun p hp hpS ↦ ?_) hS
  simp only [S, mem_union, not_or, mem_singleton, mem_Ico, mem_image, not_exists, not_and] at hpS
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hpS
  have hpq : (p + 5) * L ≤ n + o :=
    (Nat.mul_le_mul_right L (by omega : p + 5 ≤ q)).trans (Nat.div_mul_le_self _ _)
  have small {i : ℕ} (hi : i < B) (h : i ∉ E) :
      blockDefect κ θ L o i ≤ θ * η / 6 * (L : ℝ) ^ 2 := by
    by_contra h'
    exact h (mem_filter.mpr ⟨mem_range.mpr hi, not_le.mp h'⟩)
  have g₁ := small (i := p) (by omega) h₁
  have g₂ := small (i := p + 1) (by omega) fun h ↦ h₂ _ h (by omega)
  have dense {i r : ℕ} (hi : 1 ≤ i) (hin : (i + 4) * L ≤ n + o)
      (hG : blockDefect κ θ L o i ≤ θ * η / 6 * (L : ℝ) ^ 2) (hr : r = 2 ∨ r = 3) :=
    exists_dense_of_defect (κ := κ) hθ hη hηθ hL ho hA hc hi hin hG hr
  have hfd {i : ℕ} {x : Fin n} (h : (θ - 3 * η) * L ≤ (cls κ x ∩ blk n L o i).card) :
      (θ - 3 * η) * L ≤ (cls κ (f i) ∩ blk n L o i).card := h.trans (Nat.cast_le.mpr (hf i x))
  have uniq {i : ℕ} {x y : Fin n} (hx : (θ - 3 * η) * L ≤ (cls κ x ∩ blk n L o i).card)
      (hy : (θ - 3 * η) * L ≤ (cls κ y ∩ blk n L o i).card) : κ x = κ y := by
    have hηη : θ * η ≤ η := mul_le_of_le_one_left hη.le hθ
    refine eq_of_dense (A := A) (hA.trans ?_) hx hy ((hc i).trans_lt ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) hL'.le
    · have h₅ : θ * (blk n L o i).card ≤ θ * L :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_blk_le hL o i)) hθ₀.le
      have h₆ : (θ + θ * η / 24) * L < 2 * (θ - 3 * η) * L :=
        mul_lt_mul_of_pos_right (by linarith) hL'
      linarith
  have hin : (p + 4) * L ≤ n + o := (Nat.mul_le_mul_right L (by omega)).trans hpq
  obtain ⟨x, hx₁, hx₂⟩ := dense (by omega) hin g₁ (Or.inr rfl)
  obtain ⟨y, hy₁, hy₂⟩ := dense (i := p + 1) (by omega) hpq g₂ (Or.inl rfl)
  refine ⟨hfd hx₁, mem_cls.mpr ?_⟩
  exact ((uniq (hfd hx₁) hx₁).trans (uniq hx₂ hy₂)).trans (uniq hy₁ (hfd hy₁))

end Interface

open Interface

/-- **Few interfaces**, uniformly in the length of the interval, along any scales with running
minima of the deficit. For every `a > 0` and `ε > 0` there is `M` such that for every number `m` of
cells, for all large `s` and all `n` between `a 2 ^ k s` and `2 ^ k s`, an interval with `n` points
has at most `M` interfaces at resolution `m` and density `θ_K - ε`, with probability at least
`1 - ε`. -/
theorem lineLaw_fewInterfaces (hK : Summable K) {β : ℝ} (hβ : 0 < β)
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop (𝓝 β)) {c : ℝ} (hc : 0 < c) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hmin : RunningMinima K c k) {a : ℝ} (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) : ∃ M : ℕ, ∀ m, 1 ≤ m → ∀ᶠ s in atTop, ∀ n : ℕ, a * 2 ^ k s ≤ n → n ≤ 2 ^ k s →
      1 - ε ≤ (lineLaw K).real {ω | FewInterfaces n m M (theta K - ε) ω} := by
  set θ := theta K with hθd
  have hθ : θ ≤ 1 := theta_le_one K
  rcases le_or_gt θ ε with hθε | hθε
  · -- The required density is not positive.
    refine ⟨0, fun m _ ↦ .of_forall fun s n hn _ ↦ ?_⟩
    have hn₀ : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn)
    have : {ω | FewInterfaces n m 0 (θ - ε) ω} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ ⟨fun _ ↦ ⟨0, hn₀⟩, ?_, ?_⟩
      · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ ↦ not_not.mpr ?_)).le
        exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
          (Nat.cast_nonneg _)
      · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ ↦ not_not.mpr ?_)).le
        exact mem_cls.mpr rfl
    rw [this, probReal_univ]
    linarith
  have hθ₀ : 0 < θ := hε.trans hθε
  obtain ⟨C, hC₀, hC⟩ := exists_good_mesh hK hβ hlim hc hk hmin
  set η := min (θ / 8) (ε / 12)
  have hη : 0 < η := by positivity
  have hηθ : 8 * η ≤ θ := by have := min_le_left (θ / 8) (ε / 12); linarith
  have hηε : 12 * η ≤ ε := by have := min_le_right (θ / 8) (ε / 12); linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((C + 2) / (θ * η / 6 * (ε / 2)))
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  refine ⟨2 * M + 6, fun m hm ↦ ?_⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨r₀, hr₀⟩ := pow_unbounded_of_one_lt (max (1 / a) (8 * m / (ε * a))) one_lt_two
  have hr₁ : 1 ≤ a * 2 ^ r₀ := by
    have := (le_max_left _ _).trans hr₀.le
    rwa [div_le_iff₀' ha] at this
  have hr₂ : 8 * m ≤ ε * a * 2 ^ r₀ := by
    have := (le_max_right _ _).trans hr₀.le
    rwa [div_le_iff₀' (by positivity)] at this
  set B := 2 ^ (4 * r₀) + 1 with hBd
  have hBpos : (0 : ℝ) < B := by positivity
  set ζ := min (θ * η / 24) (1 / (8 * B))
  have hζ₀ : 0 < ζ := by positivity
  have hζ₁ : ζ ≤ θ * η / 24 := min_le_left _ _
  have hζ₂ : 8 * ζ * B ≤ 1 := by
    have := min_le_right (θ * η / 24) (1 / (8 * (B : ℝ)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨A, hA⟩ := lineLaw_ceiling K hζ₀
  set δ := min (ε / 2) (1 / (2 * B)) / B
  have hδ : 0 < δ := by positivity
  obtain ⟨L₀, hL₀⟩ := hA δ hδ
  have hBδ : B * δ = min (ε / 2) (1 / (2 * B)) := mul_div_cancel₀ _ hBpos.ne'
  have hlarge : ∀ᶠ s in atTop, max L₀ ⌈A / ζ⌉₊ ≤ 2 ^ (k s - 4 * r₀) ∧
      ⌈2 * m / a⌉₊ ≤ 2 ^ k s := by
    have h₁ : Tendsto (fun s ↦ k s - 4 * r₀) atTop atTop := (tendsto_sub_atTop_nat _).comp hk
    have h₂ := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))
    exact ((h₂.comp h₁).eventually_ge_atTop _).and ((h₂.comp hk).eventually_ge_atTop _)
  filter_upwards [hC a r₀ hr₁, hlarge] with s hs ⟨hs₁, hs₂⟩ n hn₁ hn₂
  obtain ⟨r, hr₃, hr₄, hr₅, o, ho, hsum⟩ := hs n hn₁ hn₂
  set L := 2 ^ (k s - 2 * r) with hLd
  have hL : 0 < L := by positivity
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hLL : max L₀ ⌈A / ζ⌉₊ ≤ L := hs₁.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hAL : A ≤ ζ * L := by
    rw [← div_le_iff₀' hζ₀]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hLL))
  have hNL : 2 ^ k s = 2 ^ (2 * r) * L := by
    rw [hLd, ← pow_add, Nat.add_sub_cancel' hr₅]
  have hB : (n + o) / L < B := by
    have h₁ : 2 ^ (2 * r) ≤ 2 ^ (4 * r₀) := Nat.pow_le_pow_right two_pos (by omega)
    refine Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp ?_) h₁)
    rw [Nat.div_lt_iff_lt_mul hL, Nat.succ_mul, ← hNL]
    omega
  have hn₀ : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn₁)
  have hcell : 2 * L * m ≤ 1 / 2 * ε * ((n : ℝ) - m) := by
    have h₁ : (m : ℝ) ≤ n / 2 := by
      have h₂ := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr hs₂)
      rw [div_le_iff₀' ha] at h₂
      push_cast at h₂
      linarith
    have h₂ : (2 : ℝ) ^ r₀ * L ≤ 2 ^ k s := by
      have h₃ : 2 ^ r₀ * L ≤ 2 ^ k s := by
        rw [hNL]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))
      exact_mod_cast h₃
    have h₃ := mul_le_mul_of_nonneg_right hr₂ hL'.le
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ε * a)
    have h₅ := mul_le_mul_of_nonneg_left hn₁ hε.le
    have h₆ := mul_le_mul_of_nonneg_left h₁ hε.le
    linarith
  have hceil := lineLaw_not_ceil_le (K := K) (A := A) hL hB hζ₀.le
    (hL₀ L ((le_max_left _ _).trans hLL) n)
  rw [hBδ] at hceil
  have hcount := lineLaw_many_defects_le (M := M) hL hB hζ₀.le hζ₂ hAL
    (by positivity : 0 ≤ θ * η / 6) hsum (by
      have := hceil.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith)
  set few := {ω | FewInterfaces n m (2 * M + 6) (θ - ε) ω}
  set bad := {ω | ¬Ceil n A L o θ ζ (label n (see 0 n ω))}
  set many := {ω | Ceil n A L o θ ζ (label n (see 0 n ω)) ∧ M ≤ ((range B).filter fun i ↦
    θ * η / 6 * (L : ℝ) ^ 2 < blockDefect (label n (see 0 n ω)) θ L o i).card}
  have hcover : (Set.univ : Set (Config 1)) ⊆ few ∪ (bad ∪ many) := by
    intro ω _
    by_cases h₁ : Ceil n A L o θ ζ (label n (see 0 n ω))
    · by_cases h₂ : M ≤ ((range B).filter fun i ↦
        θ * η / 6 * (L : ℝ) ^ 2 < blockDefect (label n (see 0 n ω)) θ L o i).card
      · exact Or.inr (Or.inr ⟨h₁, h₂⟩)
      · refine Or.inl (fewInterfaces_of_few_defects hθ hη hηθ hn₀ hL hm ho (hAL.trans
          (mul_le_mul_of_nonneg_right hζ₁ hL'.le)) hB (by positivity) (by linarith) hcell
          (fun j ↦ (h₁ j).trans (add_le_add_right
            (mul_le_mul_of_nonneg_right hζ₁ hL'.le) _)) (not_le.mp h₂))
    · exact Or.inr (Or.inl h₁)
  have hmany : (lineLaw K).real many ≤ ε / 2 := by
    have h₁ : C + 2 < M * (θ * η / 6 * (ε / 2)) := (div_lt_iff₀ (by positivity)).mp hM
    have h₂ : 0 < θ * η / 6 * M := by positivity
    refine le_of_mul_le_mul_left (hcount.trans ?_) h₂
    linarith
  have h₁ := measureReal_mono (μ := lineLaw K) hcover
  rw [probReal_univ] at h₁
  have h₂ := measureReal_union_le (μ := lineLaw K) few (bad ∪ many)
  have h₃ := measureReal_union_le (μ := lineLaw K) bad many
  have h₄ := hceil.trans (min_le_left _ _)
  linarith

/-- **Few interfaces.** Let `K` be summable with `d² K d → β > 0`. There are scales
`N_s = 2 ^ k s → ∞` such that intervals of length `n s ≤ N_s` comparable to `N_s` have few
interfaces: for every `ε > 0` there is `M` such that for every number `m` of cells, for all large
`s` and with probability at least `1 - ε`, all but `M` cells are filled at density `θ_K - ε` by one
internal cluster, which changes at most `M` times from cell to cell. The bound `M` does not depend
on `m`. -/
theorem exists_few_interfaces (hK : Summable K) {β : ℝ} (hβ : 0 < β)
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop (𝓝 β)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ (n : ℕ → ℕ) (a : ℝ), 0 < a →
      (∀ s, a * 2 ^ k s ≤ n s ∧ n s ≤ 2 ^ k s) → ∀ ε > 0, ∃ M : ℕ, ∀ m, 1 ≤ m →
        ∀ᶠ s in atTop, 1 - ε ≤ (lineLaw K).real {ω | FewInterfaces (n s) m M (theta K - ε) ω} := by
  obtain ⟨c, k, hc, hk, hmin⟩ := exists_runningMinima hK hlim
  refine ⟨k, hk, fun n a ha hn ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := lineLaw_fewInterfaces hK hβ hlim hc hk.tendsto_atTop hmin ha hε
  refine ⟨M, fun m hm ↦ ?_⟩
  filter_upwards [hM m hm] with s hs
  exact hs (n s) (hn s).1 (by exact_mod_cast (hn s).2)

end StatMech.Excess
