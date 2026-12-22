module

public import StatMech.Percolation.CriticalDensity.Few
public import StatMech.Percolation.CriticalDensity.InterfaceRuns
public import StatMech.Percolation.CriticalDensity.InterfaceScales

/-!
# One dense cluster when `β θ² > 1`

If `d² K d → β` and `β θ_K² > 1`, then along scales with running minima of the deficit one internal
cluster of a long interval has density nearly `θ_K` in every cell of any fixed partition, with
probability tending to `1`.

By `lineLaw_fewInterfaces` the interval is cut into few runs of blocks, each filled by one cluster.
At a suitable level two long runs of different clusters would face each other across a gap much
shorter than the runs. The two sides of a cut in the gap are independent, and the probability that
no open pair joins them is a power larger than one of the ratio of the two lengths. This beats the
number of positions of the cut.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Config)
namespace StatMech.Excess

variable {K : ℕ → ℝ≥0}

namespace Interface

theorem FewInterfaces.anti {n m M : ℕ} {t t' : ℝ} {ω : Config 1} (h : FewInterfaces n m M t' ω)
    (ht : t ≤ t') : FewInterfaces n m M t ω := by
  obtain ⟨f, h₁, h₂⟩ := h
  refine ⟨f, (card_le_card fun i hi ↦ ?_).trans h₁, h₂⟩
  obtain ⟨hi, hne⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, fun h ↦ hne
    ((mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans h)⟩

/-- The probability of a crossing at some multiple of `γ`, with runs of length `Γ = 2 ^ d γ`. -/
theorem lineLaw_level_le {N L Q Y γ Γ g M' A₀ R₀ : ℕ} {b t δ E : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hKb : ∀ d : ℕ, R₀ ≤ d → b ≤ (d : ℝ) ^ 2 * K d) (hL : 0 < L) (hR₀ : R₀ ≤ L) (hN : N = Q * L)
    (hQ : Q = Y * γ) (hg : 1 ≤ g) (hgΓ : g ≤ Γ - γ) (hγΓ : 2 * γ ≤ Γ)
    (hA : A₀ ≤ t * L) (hδ : 0 ≤ δ)
    (hside : ∀ x, γ ≤ x → x ≤ Q → (lineLaw K).real
      {ω | ¬unfilled (x * L) L (t * L) x (see 0 (x * L) ω) ≤ M'} ≤ δ)
    (hE : Real.exp (-(b * t ^ 2 * (Real.log (((Γ - γ : ℕ) : ℝ) / (2 * ((g : ℝ) + 1))) - 1 -
      2 * M' / (g : ℝ)))) ≤ E) :
    (lineLaw K).real {ω | (∀ j, ((big (label N (see 0 N ω)) A₀ (blk N L 0 j)).card : ℝ) <
      2 * (t * L)) ∧ ∃ y, Γ - γ ≤ y * γ ∧ y * γ + (Γ - γ) ≤ Q ∧
        Crossing N L (y * γ) g (Γ - γ) (t * L) (label N (see 0 N ω))} ≤ Y * (2 * δ + E) := by
  let T : ℕ → Set (Config 1) := fun y ↦ {ω | (Γ - γ ≤ y * γ ∧ y * γ + (Γ - γ) ≤ Q) ∧
    (∀ j, ((big (label N (see 0 N ω)) A₀ (blk N L 0 j)).card : ℝ) < 2 * (t * L)) ∧
      Crossing N L (y * γ) g (Γ - γ) (t * L) (label N (see 0 N ω))}
  have hsub : {ω | (∀ j, ((big (label N (see 0 N ω)) A₀ (blk N L 0 j)).card : ℝ) <
      2 * (t * L)) ∧ ∃ y, Γ - γ ≤ y * γ ∧ y * γ + (Γ - γ) ≤ Q ∧
        Crossing N L (y * γ) g (Γ - γ) (t * L) (label N (see 0 N ω))} ⊆ ⋃ y ∈ range Y, T y := by
    rintro ω ⟨h₁, y, h₂, h₃, h₄⟩
    refine Set.mem_biUnion (x := y) (mem_coe.mpr (mem_range.mpr ?_)) ⟨⟨h₂, h₃⟩, h₁, h₄⟩
    have : y * γ < Y * γ := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hT (y : ℕ) : (lineLaw K).real (T y) ≤ 2 * δ + E := by
    by_cases hy : Γ - γ ≤ y * γ ∧ y * γ + (Γ - γ) ≤ Q
    · have h₁ := lineLaw_crossing_le (K := K) (N := N) (x := y * γ) (y := Q - y * γ) (A := Γ - γ)
        (g := g) (M := M') (A₀ := A₀) hb ht hKb hL hR₀
        (by rw [Nat.add_sub_cancel' (by omega), hN]) hg hgΓ hy.1 (by omega) hA
        (hside _ (by omega) (by omega)) (hside _ (by omega) (by omega))
      exact (measureReal_mono (fun ω (hω : ω ∈ T y) ↦ hω.2) (measure_ne_top _ _)).trans
        (h₁.trans (add_le_add_right hE _))
    · have : T y = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hy hω.1
      rw [this, measureReal_empty]
      have := (Real.exp_pos _).le.trans hE
      positivity
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      ((sum_le_card_nsmul _ _ _ fun y _ ↦ hT y).trans_eq ?_))
  rw [card_range, nsmul_eq_mul]

/-- Room for a smaller tail constant and a smaller density. -/
theorem exists_margin {β θ t : ℝ} (hθ : 0 < θ) (h : 1 < β * θ ^ 2) (ht : t < θ) :
    ∃ s : ℝ, 0 < s ∧ 4 * s < θ ∧ 2 * s < θ - t ∧ s < β ∧ 1 < (β - s) * (θ - s) ^ 2 := by
  have hβ : 0 < β := by
    by_contra hβ
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hβ) (sq_nonneg θ)
    linarith
  have hc : Tendsto (fun s : ℝ ↦ (β - s) * (θ - s) ^ 2) (𝓝[>] 0) (𝓝 ((β - 0) * (θ - 0) ^ 2)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ (β - s) * (θ - s) ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [sub_zero, sub_zero] at hc
  have hlt {r : ℝ} (hr : 0 < r) : ∀ᶠ s : ℝ in 𝓝[>] 0, s < r :=
    nhdsWithin_le_nhds (Iio_mem_nhds hr)
  obtain ⟨s, h₁, h₂, h₃, h₄, h₅⟩ := ((hc.eventually_const_lt h).and
    ((hlt (by positivity : 0 < θ / 4)).and ((hlt (by linarith : 0 < (θ - t) / 2)).and
      ((hlt hβ).and self_mem_nhdsWithin)))).exists
  exact ⟨s, h₅, by linarith, by linarith, h₄, h₁⟩

end Interface

open Interface InterfaceScales

/-- **One dense cluster** along any scales with running minima of the deficit. If `d² K d → β` and
`β θ_K² > 1`, then for every number `m` of cells, every `t < θ_K` and every `ε > 0`, for all large
`s` one internal cluster of `{0, …, 2 ^ k s - 1}` has density at least `t` in all `m` cells, with
probability at least `1 - ε`. -/
theorem eventually_dense_cluster (hK : Summable K) {β : ℝ}
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop (𝓝 β)) (h : 1 < β * theta K ^ 2)
    {c : ℝ} (hc : 0 < c) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hmin : RunningMinima K c k)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < theta K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, 1 - ε ≤ (lineLaw K).real
      {ω | ∃ x : Fin (2 ^ k s), ∀ i < m, Fills (2 ^ k s) m t ω x i} := by
  set θ := theta K
  have hθ₁ : θ ≤ 1 := theta_le_one K
  have hθ : 0 < θ := by
    refine (theta_nonneg K).lt_of_ne fun h₀ ↦ ?_
    rw [show θ = 0 from h₀.symm] at h
    norm_num at h
  obtain ⟨r, hr, hrθ, hrt, hrβ, hκ⟩ := exists_margin hθ h ht
  have hβ : 0 < β := hr.trans hrβ
  set b := β - r
  set t₁ := θ - r
  have hb : 0 ≤ b := by linarith
  have ht₁ : 0 < t₁ := by linarith
  have ht₁' : t₁ ≤ 1 := by linarith
  set κ := b * t₁ ^ 2
  set e := (θ - t) / 2
  have he : 0 < e := half_pos (sub_pos.mpr ht)
  have hte : t + e ≤ t₁ := by simp only [e, t₁]; linarith
  -- The number of interfaces of the interval.
  obtain ⟨M, hM⟩ := lineLaw_fewInterfaces hK hβ hlim hc hk hmin one_pos
    (lt_min hr (by positivity : 0 < ε / 8))
  -- The levels.
  set V : ℝ := 2 * M + 2
  have hV : 0 < V := by positivity
  obtain ⟨H₀, hH₀⟩ := pow_unbounded_of_one_lt (2 * (4 * M + 3) * m / e) one_lt_two
  obtain ⟨h, hh₀, hh⟩ := exists_scales hκ (Real.log (4 * (4 * M + 3)) + 2)
    (by positivity : 0 < ε / (8 * V)) (4 * M + 3) H₀
  have hmono : StrictMono h := strictMono_nat_of_lt_succ fun i ↦ by
    obtain ⟨d, h₁, h₂, -⟩ := hh i
    omega
  set H := h (2 * M + 2)
  -- The number of unfilled blocks of the two sides.
  set δ := ε / (16 * V * 2 ^ H)
  have hδ : 0 < δ := by positivity
  obtain ⟨M', hM'⟩ := lineLaw_fewInterfaces hK hβ hlim hc hk hmin
    (by positivity : 0 < ((2 : ℝ) ^ H)⁻¹) (lt_min hr hδ)
  -- The mesh.
  set q := H + 2 * M'
  set Q := 2 ^ q
  have hQ : 0 < Q := by positivity
  -- The ceiling.
  set ζ := (θ - 2 * r) / 4
  have hζ : 0 < ζ := by simp only [ζ]; linarith
  obtain ⟨A₀, hA₀⟩ := lineLaw_ceiling K hζ
  obtain ⟨L₀, hL₀⟩ := hA₀ (ε / (8 * (Q + 1))) (by positivity)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually_const_lt (sub_lt_self β hr))
  have hlarge : ∀ᶠ s in atTop, max (max L₀ R₀) ⌈A₀ / ζ⌉₊ ≤ 2 ^ (k s - q) ∧
      2 * m ≤ 2 ^ k s ∧ q ≤ k s := by
    have h₁ : Tendsto (fun s ↦ k s - q) atTop atTop := (tendsto_sub_atTop_nat _).comp hk
    have h₂ := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))
    exact ((h₂.comp h₁).eventually_ge_atTop _).and
      (((h₂.comp hk).eventually_ge_atTop _).and (hk.eventually_ge_atTop _))
  have hsides := (eventually_all_finset (Icc 1 Q)).mpr fun x hx ↦ hM' x (mem_Icc.mp hx).1
  filter_upwards [hM Q hQ, hsides, hlarge] with s hs₁ hs₂ ⟨hs₃, hs₄, hs₅⟩
  set N := 2 ^ k s
  set L := 2 ^ (k s - q)
  have hL : 0 < L := by positivity
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hN : N = Q * L := by simp only [N, Q, L]; rw [← pow_add, Nat.add_sub_cancel' hs₅]
  have hNr : (2 : ℝ) ^ k s = N := by simp only [N]; push_cast; rfl
  have hR₀L : R₀ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hs₃
  have hA₀L : A₀ ≤ ζ * L := by
    rw [← div_le_iff₀' hζ]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hs₃))
  have hA₀L' : A₀ ≤ t₁ * L :=
    hA₀L.trans (mul_le_mul_of_nonneg_right (by simp only [ζ, t₁]; linarith) hL'.le)
  have hKb (d : ℕ) (hd : R₀ ≤ d) : b ≤ (d : ℝ) ^ 2 * K d := (hR₀ d hd).le
  let l : ℕ → ℕ := fun i ↦ 2 ^ (q - h i)
  have hl : Antitone l := fun i j hij ↦
    Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_left (hmono.monotone hij) q)
  have hl₀ (i : ℕ) : 0 < l i := by positivity
  let ceil : Config 1 → Prop := fun ω ↦
    ∀ j, ((big (label N (see 0 N ω)) A₀ (blk N L 0 j)).card : ℝ) < 2 * (t₁ * L)
  let T : ℕ → Set (Config 1) := fun i ↦ {ω | ceil ω ∧ ∃ y, l i - l (i + 1) ≤ y * l (i + 1) ∧
    y * l (i + 1) + (l i - l (i + 1)) ≤ Q ∧ Crossing N L (y * l (i + 1))
      (2 * M + (2 * M + 1) * l (i + 1) + l (i + 1)) (l i - l (i + 1)) (t₁ * L)
        (label N (see 0 N ω))}
  -- Each level contributes little.
  have hside (x : ℕ) (hx₀ : 2 ^ (q - H) ≤ x) (hx : x ≤ Q) : (lineLaw K).real
      {ω | ¬unfilled (x * L) L (t₁ * L) x (see 0 (x * L) ω) ≤ M'} ≤ δ := by
    have hx₁ : 0 < x := lt_of_lt_of_le (by positivity) hx₀
    have h₁ : N = 2 ^ H * (2 ^ (q - H) * L) := by
      rw [hN, ← mul_assoc, ← pow_add 2 H (q - H),
        Nat.add_sub_cancel' (show H ≤ q from Nat.le_add_right _ _)]
    have h₂ : N ≤ 2 ^ H * (x * L) := by
      rw [h₁]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx₀)
    have h₃ := hs₂ x (mem_Icc.mpr ⟨hx₁, hx⟩) (x * L) (by
      rw [hNr, inv_mul_le_iff₀ (by positivity)]
      exact_mod_cast h₂) (by
      rw [hN]
      exact Nat.mul_le_mul_right _ hx)
    refine lineLaw_unfilled_le hL hx₁ (t' := θ - min r δ) ?_ (le_trans ?_ h₃)
    · simp only [t₁]
      linarith [min_le_left r δ]
    · linarith [min_le_right r δ]
  have hT (i : ℕ) (hi : i ∈ range (2 * M + 2)) : (lineLaw K).real (T i) ≤ ε / (4 * V) := by
    have hi := mem_range.mp hi
    obtain ⟨d, hd₁, hd₂, hd₃, hd₄⟩ := hh i
    have hiH : h (i + 1) ≤ H := hmono.monotone (by omega)
    have hHq : H ≤ q := Nat.le_add_right _ _
    set γ := l (i + 1)
    have hγ : 0 < γ := hl₀ _
    have hΓ : l i = 2 ^ d * γ := by
      simp only [γ, l]
      rw [← pow_add]
      congr 1
      omega
    have hM'γ : 2 * M' ≤ γ := by
      refine Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos ?_)
      omega
    have h₁ : (4 * M + 3) * γ ≤ l i := by
      rw [hΓ]
      exact Nat.mul_le_mul_right _ hd₃
    have h₂ : 2 * γ ≤ l i := le_trans (Nat.mul_le_mul_right _ (by omega)) h₁
    have h₃ : 2 * M ≤ 2 * M * γ := Nat.le_mul_of_pos_right _ hγ
    have hlev := lineLaw_level_le (K := K) (N := N) (L := L) (Q := Q) (Y := 2 ^ h (i + 1))
      (γ := γ) (Γ := l i) (g := 2 * M + (2 * M + 1) * γ + γ) (M' := M') (A₀ := A₀) (R₀ := R₀)
      (b := b) (t := t₁) (δ := δ) hb ht₁.le hKb hL hR₀L hN (by
        simp only [Q, γ, l]
        rw [← pow_add, Nat.add_sub_cancel' (hiH.trans hHq)]) (by omega) (by
        have h₄ : (4 * M + 3) * γ = 2 * M * γ + (2 * M + 1) * γ + γ + γ := by ring
        omega) h₂ hA₀L' hδ.le
      (fun x hx ↦ hside x ((Nat.pow_le_pow_right two_pos (by omega)).trans hx))
      (E := Real.exp (-(κ * (d * Real.log 2 - (Real.log (4 * (4 * M + 3)) + 2))))) (by
        rw [hΓ]
        exact exponent_le (by linarith) hγ hd₂ hM'γ)
    refine hlev.trans ?_
    have h₄ : (2 : ℝ) ^ h (i + 1) * (2 * δ) ≤ ε / (8 * V) := by
      have h₅ : (2 : ℝ) ^ h (i + 1) ≤ 2 ^ H := pow_le_pow_right₀ one_le_two hiH
      refine (mul_le_mul_of_nonneg_right h₅ (by positivity)).trans (le_of_eq ?_)
      simp only [δ]
      field_simp
      norm_num
    push_cast
    rw [mul_add]
    refine (add_le_add h₄ hd₄).trans (le_of_eq ?_)
    field_simp
    norm_num
  -- Without exceptional events one cluster is dense.
  have hcover : {ω | FewInterfaces N Q M (θ - min r (ε / 8)) ω} ⊆
      {ω | ∃ x : Fin N, ∀ i < m, Fills N m t ω x i} ∪
        ({ω | ¬Ceil N A₀ L 0 θ ζ (label N (see 0 N ω))} ∪ ⋃ i ∈ range (2 * M + 2), T i) := by
    intro ω hω
    by_cases hceil : Ceil N A₀ L 0 θ ζ (label N (see 0 N ω))
    swap
    · exact Or.inr (Or.inl hceil)
    have hc' : ceil ω := fun j ↦ by
      refine (hceil j).trans_lt ?_
      have h₁ : θ * (blk N L 0 j).card ≤ θ * L :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_blk_le hL 0 j)) hθ.le
      have h₂ : (θ + ζ) * L < 2 * t₁ * L :=
        mul_lt_mul_of_pos_right (by simp only [ζ, t₁]; linarith) hL'
      linarith
    have hfew : FewInterfaces N Q M t₁ ω := FewInterfaces.anti hω (by
      simp only [t₁]
      linarith [min_le_left r (ε / 8)])
    obtain ⟨i, hi, hcase⟩ := dense_or_crossing hL hQ hN hfew hl hl₀
    rcases hcase with ⟨x, hx⟩ | ⟨y, hy⟩
    · refine Or.inl ⟨x, fills_of_few_unfilled hL hm hN ht₁.le ht₁' he.le hte ?_ hx⟩
      -- The blocks left out are a small part of every cell.
      have hγ : 1 ≤ l (i + 1) := hl₀ _
      have hiH : h (i + 1) ≤ q := (hmono.monotone (by omega : i + 1 ≤ 2 * M + 2)).trans
        (Nat.le_add_right _ _)
      have h₁ : 2 ^ H₀ * (l (i + 1) * L) ≤ N := by
        have h₂ : 2 ^ h (i + 1) * (l (i + 1) * L) = N := by
          simp only [l]
          rw [hN, ← mul_assoc, ← pow_add 2 (h (i + 1)) (q - h (i + 1)), Nat.add_sub_cancel' hiH]
        rw [← h₂]
        refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_)
        rw [← hh₀]
        exact hmono.monotone (Nat.zero_le _)
      have h₂ : (2 : ℝ) ^ H₀ * (l (i + 1) * L) ≤ N := by exact_mod_cast h₁
      have h₃ : 2 * (4 * M + 3) * m ≤ e * (2 : ℝ) ^ H₀ := by
        have := hH₀.le
        rwa [div_le_iff₀' he] at this
      have h₄ : (2 + ((2 * M + (2 * M + 1) * l (i + 1) : ℕ) : ℝ)) ≤ (4 * M + 3) * l (i + 1) := by
        have h₅ : 2 + (2 * M + (2 * M + 1) * l (i + 1)) ≤ (4 * M + 3) * l (i + 1) := by nlinarith
        exact_mod_cast h₅
      have h₅ : (m : ℝ) ≤ N / 2 := by
        have : 2 * (m : ℝ) ≤ N := by exact_mod_cast hs₄
        linarith
      have h₆ := mul_le_mul_of_nonneg_right h₄ (by positivity : (0 : ℝ) ≤ L * m)
      have h₇ := mul_le_mul_of_nonneg_right h₃ (by positivity : (0 : ℝ) ≤ l (i + 1) * L)
      have h₈ := mul_le_mul_of_nonneg_left h₂ he.le
      have h₉ := mul_le_mul_of_nonneg_left h₅ he.le
      linarith
    · refine Or.inr (Or.inr (Set.mem_biUnion (x := i)
        (mem_coe.mpr (mem_range.mpr (by omega))) ⟨hc', y, ?_⟩))
      exact hy _ (Nat.sub_add_cancel (hl (Nat.le_succ i))).le
  have hfew := hs₁ N (by rw [hNr, one_mul]) le_rfl
  have hceil := lineLaw_not_ceil_le (K := K) (A := A₀) (o := 0) (B := Q + 1) hL (by
    rw [add_zero, hN, Nat.mul_div_cancel _ hL]
    exact Nat.lt_succ_self _) hζ.le
    (hL₀ L (((le_max_left _ _).trans (le_max_left _ _)).trans hs₃) N)
  have h₁ : ((Q + 1 : ℕ) : ℝ) * (ε / (8 * (Q + 1))) = ε / 8 := by
    push_cast
    field_simp
  rw [h₁] at hceil
  have hU : (lineLaw K).real (⋃ i ∈ range (2 * M + 2), T i) ≤ ε / 4 := by
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ _ hT).trans_eq ?_)
    rw [card_range, nsmul_eq_mul]
    have : ((2 * M + 2 : ℕ) : ℝ) = V := by simp only [V]; push_cast; ring
    rw [this]
    field_simp
  have h₂ := hfew.trans ((measureReal_mono hcover (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)))
  have h₃ := min_le_right r (ε / 8)
  linarith

/-- **One dense cluster.** Let `K` be summable with `d² K d → β` and `β θ_K² > 1`. There are scales
`N_s = 2 ^ k s → ∞` along which one internal cluster of `{0, …, N_s - 1}` has density at least `t`
in all `m` cells, with probability tending to `1`, for every `m` and every `t < θ_K`. -/
theorem exists_dense_cluster (hK : Summable K) {β : ℝ}
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop (𝓝 β)) (h : 1 < β * theta K ^ 2) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ m, 1 ≤ m → ∀ t < theta K,
      Tendsto (fun s ↦ (lineLaw K).real
        {ω | ∃ x : Fin (2 ^ k s), ∀ i < m, Fills (2 ^ k s) m t ω x i}) atTop (𝓝 1) := by
  obtain ⟨c, k, hc, hk, hmin⟩ := exists_runningMinima hK hlim
  refine ⟨k, hk, fun m hm t ht ↦ tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  · filter_upwards [eventually_dense_cluster hK hlim h hc hk.tendsto_atTop hmin hm ht
      (by linarith : 0 < (1 - a) / 2)] with s hs
    linarith
  · exact .of_forall fun s ↦ measureReal_le_one.trans_lt ha

end StatMech.Excess
