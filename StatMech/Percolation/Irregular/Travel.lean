module

public import StatMech.Percolation.Irregular.Long

/-!
# Clusters that leave an interval

`real_sdiff_le` bounds the probability that the cluster of `0` has at least `n` points on the line
and fewer than `n` points in a window. In the proof the point `0` is replaced by the points in the
middle of an interval, and the probability is averaged over them. If the cluster of such a point has
few points in the interval, then it leaves the interval, and its open pairs cover one side of it
(`covered_side`). The pairs longer than `D` cover little of it (`sum_real_long_le`). The other pairs
have contacts with other large clusters at most of the places that they cover (`contact_large`),
and there are few contacts (`mean_contact_le`).
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset MeasureTheory Filter Topology
open Peapods.LongRange (Config)
open StatMech.Network (openBonds)
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess
namespace Travel
open Hidden (prob)
open Chain (richness meager)
open TwoClusters (seenFrom)
open Renorm (seenFrom_mem_rich real_seenFrom measurableSet_rich)
open Jump (crossing_mono crossing_nonneg)

variable {K : ℕ → ℝ≥0} {D G M N R X Z m n : ℕ} {ω : Config 1}

/-! ### Windows inside the interval -/

theorem see_eq_pull (b : ℤ) (a : ℕ) (h : a + n ≤ N) (ω : Config 1) :
    see (b + a) n ω = pull a h (see b N ω) := by
  funext e
  have hz (i : ℕ) : b + a + (i : ℤ) = b + ((i + a : ℕ) : ℤ) := by push_cast; ring
  exact congrArg ω (congrArg₂ (fun x y ↦ s(point x, point y)) (hz _) (hz _))

theorem prob_eq_real (K : ℕ → ℝ≥0) (a : ℤ) (N : ℕ) (P : (IntervalEdge N → Bool) → Prop) :
    prob (rate K N) P = (lineLaw K).real {ω | P (see a N ω)} := by
  rw [lineLaw_see K a N P]
  exact (Hidden.bitMean_ite _ _).symm

theorem le_size_of_rich {x : Fin N} (h₁ : R ≤ (x : ℕ)) (h₂ : (x : ℕ) + R < N)
    (h : ω ∈ Rich R n (((x : ℕ) : ℤ) + 1)) : n ≤ size (interval N) (inside N ω) x := by
  have h₃ : (x : ℕ) - R + (2 * R + 1) ≤ N := by omega
  have h₄ : ((x : ℕ) : ℤ) + 1 - R = 1 + ((x : ℕ) - R : ℕ) := by omega
  have h₅ : n ≤ size (interval (2 * R + 1))
      (openBonds (see (((x : ℕ) : ℤ) + 1 - R) (2 * R + 1) ω)) (center R) := h
  rw [h₄, see_eq_pull 1 _ h₃] at h₅
  refine (h₅.trans (size_pull _ h₃ _ _)).trans_eq ?_
  have h₆ : shift ((x : ℕ) - R) h₃ (center R) = x := Fin.ext (by simp only [shift, center]; omega)
  rw [h₆]
  rfl

theorem rich_of_le_size {x : Fin N} (h₁ : (x : ℕ) ≤ R) (h₂ : N ≤ (x : ℕ) + R + 1)
    (h : n ≤ size (interval N) (inside N ω) x) : ω ∈ Rich R n (((x : ℕ) : ℤ) + 1) := by
  have h₃ : R - (x : ℕ) + N ≤ 2 * R + 1 := by omega
  have h₄ : (1 : ℤ) = ((x : ℕ) : ℤ) + 1 - R + (R - (x : ℕ) : ℕ) := by omega
  unfold inside at h
  rw [h₄, see_eq_pull _ _ h₃] at h
  have h₅ := h.trans (size_pull _ h₃ _ _)
  have h₆ : shift (R - (x : ℕ)) h₃ x = center R := Fin.ext (by simp only [shift, center]; omega)
  rwa [h₆] at h₅

/-! ### Contacts of a cluster that leaves the interval -/

/-- A cluster with few points in the interval, which leaves it, has many contacts. -/
theorem contact_large {x : Fin (4 * X)} (hx₁ : X ≤ (x : ℕ)) (hx₂ : (x : ℕ) < 3 * X)
    (hDG : D ≤ G) (hG : 4 * G ≤ X) (hm : 0 < m) (hn : seenFrom ((x : ℕ) + 1) ω ∈ LargeAt n)
    (hs : size (interval (4 * X)) (inside (4 * X) ω) x < n)
    (hM : 2 * M ≤ size (interval (4 * X)) (inside (4 * X) ω) x)
    (hl : (#{t ∈ range (4 * X) | Covered (IsLong D) ω x t} : ℝ) < X / 8)
    (hd : (#{t ∈ Ico G (4 * X - G) | Dusty (inside (4 * X) ω) M D m t} : ℝ) < X / 8)
    (hDn : (D : ℝ) * n ≤ m * (X / 4)) :
    (X : ℝ) / 4 ≤ ∑ e ∈ contacts (inside (4 * X) ω) M D m with
      (interval (4 * X)).Linked (inside (4 * X) ω) x e.1.1, (separation e : ℝ) := by
  set A := inside (4 * X) ω with hA
  obtain ⟨J, hJ, hJc, hJX⟩ : ∃ J ⊆ Ico G (4 * X - G), (∀ t ∈ J, Covered (fun _ _ ↦ True) ω x t) ∧
      3 * X ≤ 4 * #J := by
    rcases covered_side hn hs with h | h
    · refine ⟨Ico (x : ℕ) (4 * X - G), Ico_subset_Ico (by omega) le_rfl, fun t ht ↦ ?_, ?_⟩
      · obtain ⟨h₁, h₂⟩ := mem_Ico.mp ht
        exact h t h₁ (by omega)
      · rw [Nat.card_Ico]
        omega
    · refine ⟨Ico G x, Ico_subset_Ico le_rfl (by omega), fun t ht ↦ h t (mem_Ico.mp ht).2, ?_⟩
      rw [Nat.card_Ico]
      omega
  set I : Finset ℕ := {t ∈ J | ¬Covered (IsLong D) ω x t} with hIdef
  have hI : ∀ t ∈ I, ∃ e ∈ A, (interval (4 * X)).Linked A x e.1.1 ∧ separation e ≤ D ∧
      (e.1.1 : ℕ) ≤ t ∧ t < e.1.2 := fun t ht ↦ by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp ht
    obtain ⟨h₃, h₄⟩ := mem_Ico.mp (hJ h₁)
    obtain ⟨y, v, hy, -, ho, hc⟩ := hJc t h₁
    have h₅ : (((y : ℕ) : ℤ) - v).natAbs ≤ D := by
      by_contra! h
      exact h₂ ⟨y, v, hy, h, ho, hc⟩
    obtain ⟨w, rfl⟩ : ∃ w : ℕ, v = w := ⟨v.toNat, by omega⟩
    rcases hc with ⟨h₆, h₇⟩ | ⟨h₆, h₇⟩
    · have hlt : y < (⟨w, by omega⟩ : Fin (4 * X)) := Fin.lt_def.mpr (by simp only; omega)
      refine ⟨⟨(y, ⟨w, by omega⟩), hlt⟩, mem_filter.mpr ⟨mem_univ _, ho⟩, hy, ?_, ?_, ?_⟩
      · simp only [separation]
        omega
      · simp only
        omega
      · simp only
        omega
    · have hlt : (⟨w, by omega⟩ : Fin (4 * X)) < y := Fin.lt_def.mpr (by simp only; omega)
      have he : (⟨(⟨w, by omega⟩, y), hlt⟩ : IntervalEdge (4 * X)) ∈ A :=
        mem_filter.mpr ⟨mem_univ _, by rw [see, linePair, Sym2.eq_swap]; exact ho⟩
      refine ⟨_, he, hy.trans ((interval (4 * X)).edge_linked _ he).symm, ?_, ?_, ?_⟩
      · simp only [separation]
        omega
      · simp only
        omega
      · simp only
        omega
  have h₁ := cover_le (m := m) hM hI
  have h₂ : #J ≤ #I + #{t ∈ range (4 * X) | Covered (IsLong D) ω x t} := by
    refine (card_le_card fun t ht ↦ ?_).trans (card_union_le _ _)
    by_cases h : Covered (IsLong D) ω x t
    · have := (mem_Ico.mp (hJ ht)).2
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, h⟩)
  have h₃ : #{t ∈ I | Dusty A M D m t} ≤ #{t ∈ Ico G (4 * X - G) | Dusty A M D m t} :=
    card_le_card fun t ht ↦ by
      obtain ⟨h, h'⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hJ (mem_filter.mp h).1, h'⟩
  have h₁ : (m : ℝ) * #I ≤ m * #{t ∈ I | Dusty A M D m t} + D * size (interval (4 * X)) A x +
      m * ∑ e ∈ contacts A M D m with (interval (4 * X)).Linked A x e.1.1, (separation e : ℝ) := by
    exact_mod_cast h₁
  have h₂ : (#J : ℝ) ≤ #I + #{t ∈ range (4 * X) | Covered (IsLong D) ω x t} := by exact_mod_cast h₂
  have h₃ : (#{t ∈ I | Dusty A M D m t} : ℝ) ≤
      #{t ∈ Ico G (4 * X - G) | Dusty A M D m t} := by exact_mod_cast h₃
  have h₄ : (3 : ℝ) * X ≤ 4 * #J := by exact_mod_cast hJX
  have h₅ : (D : ℝ) * size (interval (4 * X)) A x ≤ D * n :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs.le) (Nat.cast_nonneg _)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_contra! hno
  have h₆ : (m : ℝ) * (5 / 8 * X) < m * #I := mul_lt_mul_of_pos_left (by linarith) hm'
  have h₇ : (m : ℝ) * #{t ∈ I | Dusty A M D m t} < m * (X / 8) :=
    mul_lt_mul_of_pos_left (by linarith) hm'
  have h₈ := mul_lt_mul_of_pos_left hno hm'
  linarith

/-! ### Dusty places -/

theorem few_of_dusty {t : ℕ} (h₁ : Z ≤ t + 3 * D) (h₂ : t + 4 * D + Z ≤ N)
    (h : Dusty (inside N ω) M D m t) : Few D Z (2 * M) (2 * m) (seenFrom (t + 3 * D - Z) ω) := by
  refine lt_of_le_of_lt ((card_le_card fun i hi ↦ ?_).trans
    (card_image_le (f := fun z : Fin N ↦ (z : ℕ) - (t + 3 * D)))) h
  obtain ⟨h₃, h₄⟩ := mem_filter.mp hi
  have h₃ := mem_range.mp h₃
  rw [seenFrom_mem_rich] at h₄
  refine mem_image.mpr ⟨⟨i + (t + 3 * D), by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
  · simp only
    omega
  · simp only
    omega
  · refine le_size_of_rich (R := Z) (by simp only; omega) (by simp only; omega) ?_
    have h₅ : ((i + (t + 3 * D) : ℕ) : ℤ) + 1 = ((i + Z : ℕ) : ℤ) + 1 + (t + 3 * D - Z : ℕ) := by
      omega
    rwa [← h₅] at h₄
  · simp only
    omega

/-- **Few places are dusty.** -/
theorem real_dusty_le (K : ℕ → ℝ≥0) (hX : 0 < X) (hG : Z + 4 * D ≤ G)
    (hp : (lineLaw K).real {ω | Few D Z (2 * M) (2 * m) ω} ≤ 1 / 64) :
    (lineLaw K).real {ω | (X : ℝ) / 8 ≤
      #{t ∈ Ico G (4 * X - G) | Dusty (inside (4 * X) ω) M D m t}} ≤
        2048 * (D + 2 * Z + 1) / X := by
  have hX' : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have h := real_count_ge_le (K := K) (local_few (D := D) (Z := Z) (M := 2 * M) (m := 2 * m))
    (4 * X) (r := X / 16) (by positivity)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (h.trans_eq ?_)
  · have hω : (X : ℝ) / 8 ≤ #{t ∈ Ico G (4 * X - G) | Dusty (inside (4 * X) ω) M D m t} := hω
    have h₁ : #{t ∈ Ico G (4 * X - G) | Dusty (inside (4 * X) ω) M D m t} ≤
        #{t ∈ range (4 * X) | Few D Z (2 * M) (2 * m) (seenFrom t ω)} := by
      refine card_le_card_of_injOn (fun t ↦ t + 3 * D - Z) (fun t ht ↦ ?_) fun t ht t' ht' h ↦ ?_
      · obtain ⟨h₁, h₂⟩ := mem_filter.mp (mem_coe.mp ht)
        obtain ⟨h₃, h₄⟩ := mem_Ico.mp h₁
        have h₅ : t + 3 * D - Z < 4 * X := by omega
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr h₅, ?_⟩)
        exact few_of_dusty (by omega) (by omega) h₂
      · have h₁ := mem_Ico.mp (mem_filter.mp (mem_coe.mp ht)).1
        have h₂ := mem_Ico.mp (mem_filter.mp (mem_coe.mp ht')).1
        simp only at h
        omega
    have h₁ : (#{t ∈ Ico G (4 * X - G) | Dusty (inside (4 * X) ω) M D m t} : ℝ) ≤
        #{t ∈ range (4 * X) | Few D Z (2 * M) (2 * m) (seenFrom t ω)} := by exact_mod_cast h₁
    rw [Set.mem_ofPred_eq]
    push_cast
    nlinarith
  · push_cast
    field_simp
    ring

/-! ### The probability of a cluster that leaves the interval -/

/-- The bound with all its terms. -/
theorem real_sdiff_le (hK : Summable K) (hX : 0 < X) (hD : 0 < D) (hm : 0 < m) (hDM : 4 * D ≤ M)
    (hK₂ : ∀ d, 2 * D ≤ d → 4 / 3 / (d : ℝ) ^ 2 ≤ K d) (hn : 2 * M ≤ n) (hZ : Z + 4 * D ≤ G)
    (hG : 4 * G ≤ X) (hp : (lineLaw K).real {ω | Few D Z (2 * M) (2 * m) ω} ≤ 1 / 64)
    (hDn : (D : ℝ) * n ≤ m * (X / 4)) :
    (lineLaw K).real (LargeAt n \ Rich (4 * X) n 0) ≤
      4 * M * crossing K X / X + 2048 * (D + 2 * Z + 1) / X + 32 * n * longPart K D (4 * X) / X +
        12800 * n * crossing K D * D * √(2 * D / M) / (m * X) := by
  have hX' : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set p := (lineLaw K).real (LargeAt n \ Rich (4 * X) n 0) with hpdef
  set a := (lineLaw K).real (LargeAt (2 * M) \ Rich X (2 * M) 0) with hadef
  have ha : a ≤ 4 * M * crossing K X / X := by
    refine (Chain.real_largeAt_sdiff_le hK hX (2 * M)).trans_eq ?_
    push_cast
    ring
  let Du : Set (Config 1) := {ω | (X : ℝ) / 8 ≤
    #{t ∈ Ico G (4 * X - G) | Dusty (inside (4 * X) ω) M D m t}}
  have hDu : (lineLaw K).real Du ≤ 2048 * (D + 2 * Z + 1) / X := real_dusty_le K hX hZ hp
  let L (x : Fin (4 * X)) : Set (Config 1) := {ω |
    size (interval (4 * X)) (inside (4 * X) ω) x < n ∧ (X : ℝ) / 8 ≤
      #{t ∈ range (4 * X) | Covered (IsLong D) ω x t}}
  let Q (x : Fin (4 * X)) (ξ : IntervalEdge (4 * X) → Bool) : Prop :=
    size (interval (4 * X)) (openBonds ξ) x < n ∧ (X : ℝ) / 4 ≤
      ∑ e ∈ contacts (openBonds ξ) M D m with
        (interval (4 * X)).Linked (openBonds ξ) x e.1.1, (separation e : ℝ)
  have hmeas (n R : ℕ) : MeasurableSet (LargeAt n \ Rich R n 0) :=
    (measurableSet_largeAt n).diff (measurableSet_rich R n 0)
  have key (x : Fin (4 * X)) (hx₁ : X ≤ (x : ℕ)) (hx₂ : (x : ℕ) < 3 * X) : p ≤
      a + (lineLaw K).real Du + (lineLaw K).real (L x) + prob (rate K (4 * X)) (Q x) := by
    rw [prob_eq_real K 1 (4 * X) (Q x), hpdef, ← real_seenFrom K ((x : ℕ) + 1) (hmeas n (4 * X)),
      hadef, ← real_seenFrom K ((x : ℕ) + 1) (hmeas (2 * M) X)]
    set A : Set (Config 1) := {ω | seenFrom ((x : ℕ) + 1) ω ∈
      LargeAt (2 * M) \ Rich X (2 * M) 0} with hA
    set B : Set (Config 1) := {ω | Q x (see 1 (4 * X) ω)} with hB
    have hU : (lineLaw K).real (A ∪ Du ∪ L x ∪ B) ≤ (lineLaw K).real A + (lineLaw K).real Du +
        (lineLaw K).real (L x) + (lineLaw K).real B := by
      linarith [measureReal_union_le (μ := lineLaw K) (A ∪ Du ∪ L x) B,
        measureReal_union_le (μ := lineLaw K) (A ∪ Du) (L x),
        measureReal_union_le (μ := lineLaw K) A Du]
    refine (measureReal_mono fun ω hω ↦ ?_).trans hU
    obtain ⟨h₂, h₃⟩ := hω
    have hcast : (0 : ℤ) + ((x : ℕ) + 1 : ℕ) = ((x : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [seenFrom_mem_rich, hcast] at h₃
    have hs : size (interval (4 * X)) (inside (4 * X) ω) x < n := by
      by_contra! h
      exact h₃ (rich_of_le_size x.2.le (by omega) h)
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨⟨⟨h₄, h₅⟩, h₆⟩, h₇⟩ := hno
    have hM : 2 * M ≤ size (interval (4 * X)) (inside (4 * X) ω) x := by
      by_contra! h
      refine h₄ ⟨largeAt_antitone hn h₂, fun h' ↦ h.not_ge ?_⟩
      rw [seenFrom_mem_rich, hcast] at h'
      exact le_size_of_rich hx₁ (by omega) h'
    refine h₇ ⟨hs, contact_large hx₁ hx₂ (by omega) hG hm h₂ hs hM ?_ (not_le.mp h₅) hDn⟩
    exact not_le.mp fun h ↦ h₆ ⟨hs, h⟩
  set S : Finset (Fin (4 * X)) := {x | X ≤ (x : ℕ) ∧ (x : ℕ) < 3 * X} with hSdef
  have hS : 2 * X ≤ #S := by
    calc 2 * X = #(Ico X (3 * X)) := by rw [Nat.card_Ico]; omega
      _ ≤ #(S.image Fin.val) := card_le_card fun i hi ↦ by
          obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
          exact mem_image.mpr ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h₁, h₂⟩, rfl⟩
      _ ≤ #S := card_image_le
  have hS' : 2 * (X : ℝ) ≤ #S := by exact_mod_cast hS
  have h₁ : ∑ x : Fin (4 * X), (lineLaw K).real (L x) ≤
      n * (4 * X) * (2 * longPart K D (4 * X)) / (X / 8) := by
    have h := sum_real_long_le hK D (4 * X) n (r := (X : ℝ) / 8) (by positivity)
    push_cast at h
    exact h
  have h₂ : ∑ x : Fin (4 * X), prob (rate K (4 * X)) (Q x) ≤
      n / (X / 4) * (2 * crossing K D * (800 * (4 * X * D) * √(2 * D / M) / m)) := by
    have h := mean_contact_le (N := 4 * X) hK hD (by omega) hm hDM hK₂
    push_cast at h
    exact (sum_prob_contact_le (by positivity) n).trans
      (mul_le_mul_of_nonneg_left h (by positivity))
  have h₃ : #S * p ≤ #S * (a + (lineLaw K).real Du) +
      (n * (4 * X) * (2 * longPart K D (4 * X)) / (X / 8) +
        n / (X / 4) * (2 * crossing K D * (800 * (4 * X * D) * √(2 * D / M) / m))) := by
    calc #S * p = ∑ _x ∈ S, p := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (a + (lineLaw K).real Du + ((lineLaw K).real (L x) +
            prob (rate K (4 * X)) (Q x))) := sum_le_sum fun x hx ↦ by
          obtain ⟨-, hx₁, hx₂⟩ := mem_filter.mp hx
          exact (key x hx₁ hx₂).trans_eq (by ring)
      _ = #S * (a + (lineLaw K).real Du) + (∑ x ∈ S, (lineLaw K).real (L x) +
            ∑ x ∈ S, prob (rate K (4 * X)) (Q x)) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_add_distrib]
      _ ≤ _ := add_le_add_right (add_le_add
          ((sum_le_univ_sum_of_nonneg fun x ↦ measureReal_nonneg).trans h₁)
          ((sum_le_univ_sum_of_nonneg fun x ↦ Hidden.prob_nonneg _ _).trans h₂)) _
  have hL := longPart_nonneg K D (4 * X)
  have hc := crossing_nonneg K D
  set u := 32 * n * longPart K D (4 * X) / X +
    12800 * n * crossing K D * D * √(2 * D / M) / (m * X) with hu
  have hu₀ : 0 ≤ u := by positivity
  have h₄ : n * (4 * X) * (2 * longPart K D (4 * X)) / (X / 8) +
      n / (X / 4) * (2 * crossing K D * (800 * (4 * X * D) * √(2 * D / M) / m)) = 2 * X * u := by
    rw [hu]
    field_simp
    ring
  rw [h₄] at h₃
  have h₅ : (#S : ℝ) * p ≤ #S * (a + (lineLaw K).real Du + u) := by
    have := mul_le_mul_of_nonneg_right hS' hu₀
    linarith
  have h₆ : p ≤ a + (lineLaw K).real Du + u := le_of_mul_le_mul_left h₅ (by linarith)
  rw [hu] at h₆
  linarith

end Travel
end StatMech.Excess
