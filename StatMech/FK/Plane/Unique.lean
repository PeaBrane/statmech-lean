module

public import StatMech.FK.Plane.Tiles

/-!
# Local uniqueness

For every `u` and every `δ > 0` there is a radius `M` such that, in every finite set that contains
the box of radius `M` around `z`, all clusters of this box that meet the box of radius `u` and come
close to the boundary are equal with probability at least `1 - δ` (`exists_uniq`).

The proof uses only finite volumes. Two different clusters with many points meet a small box with
small probability on average over the box. The probabilities of increasing events converge as the
volume grows, so they hardly depend on the position of the box or on the volume.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
open StatMech.Network
namespace StatMech.FKDomain

variable {J : Sym2 Pt → ℝ≥0} {F D : Finset Pt} {q : ℝ} {hq : 1 ≤ q} {L m n : ℕ}
  {ω : Finset (Sym2 Pt)} {𝓔 𝓕 : Finset (Sym2 Pt) → Prop}

theorem pr_and_not_add : pr J hq D (fun ω ↦ 𝓔 ω ∧ ¬ 𝓕 ω) + pr J hq D (fun ω ↦ 𝓔 ω ∧ 𝓕 ω) =
    pr J hq D 𝓔 := by
  rw [pr, pr, pr, chance_eq, chance_eq, chance_eq, ← add_div, ← sum_add_distrib]
  refine congrArg (· / _) (sum_congr rfl fun A _ ↦ ?_)
  by_cases h₁ : 𝓔 (toPairs A) <;> by_cases h₂ : 𝓕 (toPairs A) <;> simp [h₁, h₂]

theorem exists_near_sup {f : Finset Pt → ℝ} (hf : ∀ D, f D ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D₀, ∀ D, f D ≤ f D₀ + δ := by
  have hb : BddAbove (Set.range f) := ⟨1, Set.forall_mem_range.mpr hf⟩
  obtain ⟨D₀, h⟩ := exists_lt_of_lt_ciSup (show (⨆ D, f D) - δ < ⨆ D, f D by linarith)
  exact ⟨D₀, fun D ↦ by linarith [le_ciSup hb D]⟩

/-- A long connection has many points. -/
theorem wide_of_conn (hω : Short L ω) (hL : 1 ≤ L) {x x' : Pt} (h : Conn D ω x x') (hx : x ∈ D)
    {i : Fin 2} (hi : (n * L : ℤ) ≤ |x' i - x i|) : Wide n D x ω := by
  obtain ⟨σ, hσ, hi⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (n * L : ℤ) ≤ σ * (x' i - x i) := by
    rcases abs_cases (x' i - x i) with h₁ | h₁
    · exact ⟨1, .inl rfl, by omega⟩
    · exact ⟨-1, .inr rfl, by omega⟩
  let T : Finset Pt := {y ∈ D | Conn D ω x y}
  have hL₀ : (0 : ℤ) < L := by exact_mod_cast hL
  have key : range n ⊆ T.image fun y ↦ (σ * (y i - x i) / L).toNat := by
    intro j hj
    have hj : (j : ℤ) + 1 ≤ n := by exact_mod_cast mem_range.mp hj
    obtain ⟨y, hy, h₁, h₂⟩ : ∃ y, Conn D ω x y ∧ (j * L : ℤ) ≤ σ * (y i - x i) ∧
        σ * (y i - x i) < j * L + L := by
      rcases Nat.eq_zero_or_pos j with rfl | hj₀
      · refine ⟨x, .refl, ?_, ?_⟩ <;> rw [sub_self, mul_zero] <;> push_cast <;> omega
      · have hj₁ : (0 : ℤ) < j * L := by positivity
        have h₃ : (j * L : ℤ) + L ≤ n * L := by nlinarith
        rcases h.exists_exit (S' := {y | σ * (y i - x i) < j * L})
          (by change σ * (x i - x i) < j * L; rw [sub_self, mul_zero]; exact hj₁) with
          h₄ | ⟨a, b, h₄, ha, hb, hb', hab⟩
        · have h₅ : σ * (x' i - x i) < j * L := (h₄.mem ⟨hx, by
            change σ * (x i - x i) < j * L
            rw [sub_self, mul_zero]
            exact hj₁⟩).2
          omega
        · have h₈ := h₄.mem ⟨hx, by
            change σ * (x i - x i) < j * L
            rw [sub_self, mul_zero]
            exact hj₁⟩
          have h₅ : σ * (a i - x i) < j * L := h₈.2
          have h₆ : (j * L : ℤ) ≤ σ * (b i - x i) := not_lt.mp hb'
          have h₇ := abs_le.mp (hω a b hab i)
          refine ⟨b, (h₄.mono Set.inter_subset_left subset_rfl).tail ⟨h₈.1, hb, hab⟩, h₆, ?_⟩
          rcases hσ with rfl | rfl <;> omega
    refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy.mem hx, hy⟩, ?_⟩
    have h₃ : σ * (y i - x i) / L = j := by
      rw [Int.ediv_eq_iff_of_pos hL₀]
      constructor <;> linarith
    rw [h₃, Int.toNat_natCast]
  exact (card_range n).symm.trans_le ((card_le_card key).trans card_image_le)

/-- The cluster of `x` in the box of radius `m` around `z` comes close to the boundary. -/
def Reach (L : ℕ) (z : Pt) (m : ℕ) (x : Pt) (ω : Finset (Sym2 Pt)) : Prop :=
  ∃ x', (∃ i, m < |x' i - z i| + L) ∧ Conn (box z m) ω x x'

theorem monotone_reach {z x : Pt} : Monotone (Reach L z m x) := fun _ _ hω ⟨x', h₁, h₂⟩ ↦
  ⟨x', h₁, h₂.mono subset_rfl hω⟩

theorem Reach.shift {z x : Pt} (h : Reach L z m x ω) (w : Pt) :
    Reach L (z + w) m (x + w) (ω.map (shift w).sym2Map) := by
  obtain ⟨x', ⟨i, hi⟩, h⟩ := h
  refine ⟨x' + w, ⟨i, ?_⟩, Conn.shift h fun y hy ↦ add_mem_box hy⟩
  rwa [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]

theorem Reach.anti {z x : Pt} {M : ℕ} (hω : Short L ω) (hm : m ≤ M) (hx : x ∈ box z m)
    (h : Reach L z M x ω) : Reach L z m x ω := by
  obtain ⟨x', ⟨i, hi⟩, h⟩ := h
  rcases h.exists_exit (S' := box z m) hx with h₁ | ⟨a, b, h₁, ha, hb, hb', hab⟩
  · exact ⟨x', ⟨i, by omega⟩, h₁.mono Set.inter_subset_right subset_rfl⟩
  · obtain ⟨j, hj⟩ : ∃ j, (m : ℤ) < |b j - z j| := by
      by_contra! h₂
      exact hb' (mem_coe.mpr (mem_box.mpr h₂))
    have h₂ := hω a b hab j
    refine ⟨a, ⟨j, ?_⟩, h₁.mono Set.inter_subset_right subset_rfl⟩
    have h₃ := abs_sub_le (b j) (a j) (z j)
    rw [abs_sub_comm (b j) (a j)] at h₃
    omega

theorem conn_shift_iff {S : Finset Pt} {x y : Pt} (w : Pt) :
    Conn (S.map (shift w)) (ω.map (shift w).sym2Map) (x + w) (y + w) ↔ Conn S ω x y := by
  have hS {a : Pt} (ha : a ∈ S) : a + w ∈ S.map (shift w) := mem_map_of_mem (shift w) ha
  refine ⟨fun h ↦ ?_, fun h ↦ Conn.shift h fun a ha ↦ hS ha⟩
  have h₁ := h.shift (z := -w) (S' := S) fun a ha ↦ by
    obtain ⟨b, hb, rfl⟩ := mem_map.mp (mem_coe.mp ha)
    rw [shift_apply, add_neg_cancel_right]
    exact hb
  rw [add_neg_cancel_right, add_neg_cancel_right] at h₁
  refine h₁.mono subset_rfl fun e he ↦ ?_
  obtain ⟨e', he', rfl⟩ := mem_map.mp he
  obtain ⟨e, he, rfl⟩ := mem_map.mp he'
  induction e with
  | _ a b =>
    change s(a + w + -w, b + w + -w) ∈ ω
    rwa [add_neg_cancel_right, add_neg_cancel_right]

/-- **Two points with long arms are joined in a larger box.** -/
theorem exists_reach_le (hF : FiniteRange J F) (hL : ∀ x y, J s(x, y) ≠ 0 → ∀ i, |x i - y i| ≤ L)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hL₁ : 1 ≤ L) (u : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ m, u ≤ m ∧ ∀ x ∈ box 0 u, ∀ y ∈ box 0 u,
      ∃ M, m ≤ M ∧ ∀ D, box 0 M ⊆ D → pr J hq D (fun ω ↦ (Reach L 0 m x ω ∧ Reach L 0 m y ω) ∧
        ¬ Conn (box 0 M) ω x y) ≤ δ := by
  obtain ⟨C, hC⟩ := exists_sum_split_le hF hconn hq u
  obtain ⟨n, hn, hn₁⟩ : ∃ n : ℕ, 0 < n ∧ 4 * (C : ℝ) / √n ≤ δ / 3 := by
    obtain ⟨n, hn⟩ := exists_nat_ge ((12 * C / δ) ^ 2)
    refine ⟨n + 1, by omega, ?_⟩
    have h₁ : 12 * C / δ ≤ √(n + 1 : ℕ) := Real.le_sqrt_of_sq_le (hn.trans (by simp))
    have h₂ : (0 : ℝ) < √(n + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hδ] at h₁
    rw [div_le_iff₀ h₂]
    linarith
  set m : ℕ := u + L + n * L with hm
  refine ⟨m, by omega, fun x hx y hy ↦ ?_⟩
  let E (z : Pt) (ω : Finset (Sym2 Pt)) : Prop := Reach L z m (x + z) ω ∧ Reach L z m (y + z) ω
  have hE (z : Pt) : Monotone (E z) := fun _ _ hω h ↦
    ⟨monotone_reach hω h.1, monotone_reach hω h.2⟩
  have hG (z : Pt) (S : Set Pt) : Monotone fun ω ↦ E z ω ∧ Conn S ω (x + z) (y + z) :=
    fun _ _ hω h ↦ ⟨hE z hω h.1, h.2.mono subset_rfl hω⟩
  obtain ⟨D₀, hD₀⟩ := exists_near_sup (f := fun D ↦ pr J hq D (E 0)) (fun _ ↦ pr_le_one)
    (show 0 < δ / 3 by positivity)
  obtain ⟨D₁, hD₁⟩ := exists_near_sup (f := fun D ↦ pr J hq D fun ω ↦
    E 0 ω ∧ Conn D ω (x + 0) (y + 0)) (fun _ ↦ pr_le_one) (show 0 < δ / 3 by positivity)
  obtain ⟨K, hK⟩ := exists_subset_box D₀
  obtain ⟨K₁, hK₁⟩ := exists_subset_box D₁
  refine ⟨m + K₁, by omega, fun D hD ↦ ?_⟩
  set N := C + K + m
  -- The two clusters are different with small probability for some translate.
  obtain ⟨z, hz, hsplit⟩ : ∃ z ∈ box 0 N, pr J hq (box 0 (2 * N))
      (Split n (box 0 (2 * N)) (box z u) (box z u)) ≤ δ / 3 := by
    refine exists_le_of_sum_le ⟨0, mem_box.mpr fun i ↦ by simp⟩ ?_
    refine (hC (box 0 (2 * N)) (box 0 N) (fun z hz a ha ↦ mem_box.mpr fun i ↦ ?_) n hn).trans ?_
    · have h₁ := abs_le.mp (mem_box.mp hz i)
      have h₂ := abs_le.mp (mem_box.mp ha i)
      rw [Pi.zero_apply] at h₁ ⊢
      rw [abs_le]
      push_cast
      omega
    · rw [sum_const, nsmul_eq_mul, card_box, card_box]
      have h₁ : ((2 * (2 * N) + 1) ^ 2 : ℝ) ≤ 4 * (2 * N + 1) ^ 2 := by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      push_cast
      calc (C : ℝ) * (2 * (2 * N) + 1) ^ 2 / √n ≤ C * (4 * (2 * N + 1) ^ 2) / √n := by gcongr
        _ = (2 * N + 1) ^ 2 * (4 * C / √n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hn₁ (by positivity)
  set Λ := box 0 (2 * N)
  have h₁ : pr J hq Λ (fun ω ↦ E z ω ∧ ¬ Conn Λ ω (x + z) (y + z)) ≤ δ / 3 := by
    refine (pr_mono fun ω hω h ↦ ?_).trans hsplit
    have hs : Short L ω := fun a b hab ↦ hL a b (hω _ hab).2
    have hzΛ {a : Pt} (ha : a ∈ box z u) : a ∈ Λ := mem_box.mpr fun i ↦ by
      have h₁ := abs_le.mp (mem_box.mp hz i)
      have h₂ := abs_le.mp (mem_box.mp ha i)
      rw [Pi.zero_apply] at h₁ ⊢
      rw [abs_le]
      push_cast
      omega
    have hzΛ' {a : Pt} (ha : a ∈ box z m) : a ∈ Λ := mem_box.mpr fun i ↦ by
      have h₁ := abs_le.mp (mem_box.mp hz i)
      have h₂ := abs_le.mp (mem_box.mp ha i)
      rw [Pi.zero_apply] at h₁ ⊢
      rw [abs_le]
      push_cast
      omega
    have hwide {a : Pt} (ha : a ∈ box z u) (h : Reach L z m a ω) : Wide n Λ a ω := by
      obtain ⟨a', ⟨i, hi⟩, h⟩ := h
      refine wide_of_conn hs hL₁ (h.mono (fun b hb ↦ mem_coe.mpr (hzΛ' hb)) subset_rfl)
        (hzΛ ha) (i := i) ?_
      have h₂ := mem_box.mp ha i
      have h₃ := abs_sub_le (a' i) (a i) (z i)
      rw [hm] at hi
      push_cast at hi
      omega
    have hx' : x + z ∈ box z u := by simpa only [zero_add] using add_mem_box (w := z) hx
    have hy' : y + z ∈ box z u := by simpa only [zero_add] using add_mem_box (w := z) hy
    exact ⟨_, hx', _, hy', hzΛ hx', hzΛ hy', hwide hx' h.1.1, hwide hy' h.1.2, h.2⟩
  have h₂ : pr J hq D₀ (E 0) ≤ pr J hq Λ (E z) := by
    refine pr_shift_le hF.inv z (fun a ha ↦ mem_box.mpr fun i ↦ ?_) (hE z) fun ω h ↦ ?_
    · have h₁ := abs_le.mp (mem_box.mp hz i)
      have h₂ := abs_le.mp (mem_box.mp (hK ha) i)
      rw [Pi.zero_apply] at h₁ h₂ ⊢
      rw [Pi.add_apply, abs_le]
      push_cast
      omega
    · have h₁ := h.1.shift z
      have h₂ := h.2.shift z
      rw [add_zero, zero_add] at h₁ h₂
      exact ⟨h₁, h₂⟩
  have h₃ : pr J hq Λ (fun ω ↦ E z ω ∧ Conn Λ ω (x + z) (y + z)) ≤
      pr J hq (Λ.map (shift (-z))) fun ω ↦
        E 0 ω ∧ Conn (Λ.map (shift (-z))) ω (x + 0) (y + 0) := by
    refine pr_shift_le hF.inv (-z) (fun a ha ↦ mem_map_of_mem (shift (-z)) ha) (hG 0 _)
      fun ω h ↦ ?_
    have h₁ := h.1.1.shift (-z)
    have h₂ := h.1.2.shift (-z)
    have h₃ := h.2.shift (z := -z) (S' := Λ.map (shift (-z))) fun a ha ↦
      mem_coe.mpr (mem_map_of_mem (shift (-z)) ha)
    rw [add_neg_cancel, add_neg_cancel_right] at h₁ h₂
    rw [add_neg_cancel_right, add_neg_cancel_right] at h₃
    exact ⟨⟨by rwa [add_zero], by rwa [add_zero]⟩, by rwa [add_zero, add_zero]⟩
  have h₄ : pr J hq D₁ (fun ω ↦ E 0 ω ∧ Conn D₁ ω (x + 0) (y + 0)) ≤
      pr J hq D fun ω ↦ E 0 ω ∧ Conn (box 0 (m + K₁)) ω (x + 0) (y + 0) := by
    have hD₁ : D₁ ⊆ box 0 (m + K₁) := hK₁.trans (box_mono (by omega))
    refine (pr_mono fun ω _ h ↦ ⟨h.1, h.2.mono (coe_subset.mpr hD₁) subset_rfl⟩).trans
      (pr_mono_set (hD₁.trans hD) (hG 0 _))
  have h₅ := hD₀ D
  have h₆ := hD₁ (Λ.map (shift (-z)))
  have h₇ := pr_and_not_add (J := J) (hq := hq) (D := D) (𝓔 := E 0)
    (𝓕 := fun ω ↦ Conn (box 0 (m + K₁)) ω (x + 0) (y + 0))
  have h₈ := pr_and_not_add (J := J) (hq := hq) (D := Λ) (𝓔 := E z)
    (𝓕 := fun ω ↦ Conn Λ ω (x + z) (y + z))
  have h₉ : pr J hq D (fun ω ↦ (Reach L 0 m x ω ∧ Reach L 0 m y ω) ∧
      ¬ Conn (box 0 (m + K₁)) ω x y) = pr J hq D fun ω ↦ E 0 ω ∧
        ¬ Conn (box 0 (m + K₁)) ω (x + 0) (y + 0) := by
    simp only [E, add_zero]
  rw [h₉]
  linarith

theorem uniq_iff {z : Pt} {u M : ℕ} : Uniq L z u M ω ↔ ∀ x ∈ box z u, ∀ y ∈ box z u,
    Reach L z M x ω → Reach L z M y ω → Conn (box z M) ω x y :=
  ⟨fun h x hx y hy ⟨x', hx', h₁⟩ ⟨y', hy', h₂⟩ ↦ h x hx y hy x' y' hx' hy' h₁ h₂,
    fun h x hx y hy x' y' hx' hy' h₁ h₂ ↦ h x hx y hy ⟨x', hx', h₁⟩ ⟨y', hy', h₂⟩⟩

theorem box_map (z w : Pt) (u : ℕ) : (box z u).map (shift w) = box (z + w) u := by
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact add_mem_box hx
  · intro hx
    refine ⟨x - w, mem_box.mpr fun i ↦ ?_, sub_add_cancel x w⟩
    have h₁ := mem_box.mp hx i
    rwa [Pi.add_apply, ← sub_sub, sub_right_comm] at h₁

theorem uniq_shift {z : Pt} {u M : ℕ} (w : Pt) :
    Uniq L (z + w) u M (ω.map (shift w).sym2Map) ↔ Uniq L z u M ω := by
  have hreach {x : Pt} (h : Reach L (z + w) M (x + w) (ω.map (shift w).sym2Map)) :
      Reach L z M x ω := by
    obtain ⟨x', ⟨i, hi⟩, h⟩ := h
    rw [← sub_add_cancel x' w] at h hi
    rw [← box_map, conn_shift_iff] at h
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub] at hi
    exact ⟨x' - w, ⟨i, hi⟩, h⟩
  rw [uniq_iff, uniq_iff]
  constructor
  · intro h x hx y hy h₁ h₂
    have h₃ := h _ (add_mem_box hx) _ (add_mem_box hy) (h₁.shift w) (h₂.shift w)
    rwa [← box_map, conn_shift_iff] at h₃
  · intro h x hx y hy h₁ h₂
    rw [← box_map] at hx hy
    obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
    rw [← box_map]
    exact (conn_shift_iff w).mpr (h x hx' y hy' (hreach h₁) (hreach h₂))

/-- **Local uniqueness.** -/
theorem exists_uniq (hF : FiniteRange J F) (hL : ∀ x y, J s(x, y) ≠ 0 → ∀ i, |x i - y i| ≤ L)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hL₁ : 1 ≤ L) (u : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ M, u ≤ M ∧ ∀ (z : Pt) (D : Finset Pt),
      box z M ⊆ D → pr J hq D (fun ω ↦ ¬ Uniq L z u M ω) ≤ δ := by
  set S := box 0 u
  have hS : (0 : ℝ) < #(S ×ˢ S) := by
    have h₁ : (0 : Pt) ∈ S := mem_box.mpr fun i ↦ by simp
    exact_mod_cast card_pos.mpr ⟨((0 : Pt), (0 : Pt)), mem_product.mpr ⟨h₁, h₁⟩⟩
  obtain ⟨m, hum, h⟩ := exists_reach_le hF hL hconn hq hL₁ u
    (show 0 < δ / #(S ×ˢ S) by positivity)
  have h' (p : Pt × Pt) : ∃ M, m ≤ M ∧ (p ∈ S ×ˢ S → ∀ D, box 0 M ⊆ D →
      pr J hq D (fun ω ↦ (Reach L 0 m p.1 ω ∧ Reach L 0 m p.2 ω) ∧
        ¬ Conn (box 0 M) ω p.1 p.2) ≤ δ / #(S ×ˢ S)) := by
    by_cases hp : p ∈ S ×ˢ S
    · obtain ⟨M, h₁, h₂⟩ := h p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
      exact ⟨M, h₁, fun _ ↦ h₂⟩
    · exact ⟨m, le_rfl, fun h ↦ absurd h hp⟩
  choose f hf₁ hf₂ using h'
  set M := m + (S ×ˢ S).sup f with hM
  have h₀ (D : Finset Pt) (hD : box 0 M ⊆ D) : pr J hq D (fun ω ↦ ¬ Uniq L 0 u M ω) ≤ δ := by
    refine (pr_mono fun ω hω h ↦ ?_).trans ((pr_exists_le (S ×ˢ S) fun p ω ↦
      (Reach L 0 m p.1 ω ∧ Reach L 0 m p.2 ω) ∧ ¬ Conn (box 0 M) ω p.1 p.2).trans ?_)
    · have hs : Short L ω := fun a b hab ↦ hL a b (hω _ hab).2
      rw [uniq_iff] at h
      push Not at h
      obtain ⟨x, hx, y, hy, h₁, h₂, h₃⟩ := h
      exact ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, ⟨h₁.anti hs (by omega) (box_mono hum hx),
        h₂.anti hs (by omega) (box_mono hum hy)⟩, h₃⟩
    · refine (sum_le_sum fun p hp ↦ (?_ : _ ≤ δ / #(S ×ˢ S))).trans_eq ?_
      · have h₁ : f p ≤ M := (le_sup hp).trans (Nat.le_add_left _ _)
        refine le_trans (pr_mono fun ω _ h ↦ ⟨h.1, fun h₂ ↦ h.2 (h₂.mono
          (coe_subset.mpr (box_mono h₁)) subset_rfl)⟩) (hf₂ p hp D ((box_mono h₁).trans hD))
      · rw [sum_const, nsmul_eq_mul]
        field_simp
  refine ⟨M, by omega, fun z D hD ↦ ?_⟩
  have h₁ : box 0 M ⊆ D.map (shift (-z)) := by
    have h₂ := map_subset_map (f := shift (-z)).mpr hD
    rwa [box_map, add_neg_cancel] at h₂
  refine le_trans (le_of_eq ?_) (h₀ _ h₁)
  rw [pr_map (shift (-z)) (hF.inv (-z))]
  refine congrArg _ (funext fun ω ↦ propext (not_congr ?_))
  have h₂ := uniq_shift (L := L) (z := z) (u := u) (M := M) (ω := ω) (-z)
  rw [add_neg_cancel] at h₂
  exact h₂.symm

end StatMech.FKDomain
