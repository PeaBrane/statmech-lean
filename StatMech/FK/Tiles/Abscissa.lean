module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentrating the abscissas of reflected copies

The vertical cuts of the finite reflection template in Section 9.1 of
*Square-lattice FK interfaces and nested loops for `1 ≤ q < 4`*. A physical fold keeps
every old copy and adds its reflection. The lifted errors come in opposite pairs and
have exactly computable second moment, even when physical copies are far apart.
-/

@[expose] public section
noncomputable section
open Classical

namespace StatMech.Tiles

/-- Physical abscissas with multiplicities, in chronological order of the cuts. -/
def abscissas (x₀ : ℝ) (cuts : List ℝ) : List ℝ :=
  cuts.foldl (fun xs c ↦ xs ++ xs.map (fun a ↦ 2 * c - a)) [x₀]

theorem abscissas_snoc (x₀ : ℝ) (cuts : List ℝ) (c : ℝ) :
    abscissas x₀ (cuts ++ [c]) =
      abscissas x₀ cuts ++ (abscissas x₀ cuts).map (fun a ↦ 2 * c - a) := by
  simp [abscissas, List.foldl_append]

theorem length_abscissas (x₀ : ℝ) (cuts : List ℝ) :
    (abscissas x₀ cuts).length = 2 ^ cuts.length := by
  induction cuts using List.reverseRecOn with
  | nil => simp [abscissas]
  | append_singleton cuts c ih =>
    rw [abscissas_snoc]
    simp [ih, pow_succ, mul_two]

/-- Cuts to the right of all copies, with current rightmost copy `m`. The first step has
clearance less than `ρ`, and every step has clearance at most one half-period `H`. -/
inductive RightCuts (x₀ H ρ : ℝ) : List ℝ → ℝ → Prop
  | nil : RightCuts x₀ H ρ [] x₀
  | step {cuts : List ℝ} {m c : ℝ} (prev : RightCuts x₀ H ρ cuts m)
      (right : m < c) (near : c ≤ m + H) (first : cuts = [] → c < x₀ + ρ) :
      RightCuts x₀ H ρ (cuts ++ [c]) (2 * c - x₀)

variable {x₀ H ρ m : ℝ} {cuts : List ℝ}

/-- The index of a right-cut schedule is its actual rightmost copy. -/
theorem RightCuts.extrema (h : RightCuts x₀ H ρ cuts m) :
    IsLeast {a | a ∈ abscissas x₀ cuts} x₀ ∧ IsGreatest {a | a ∈ abscissas x₀ cuts} m := by
  induction h with
  | nil =>
    simp [abscissas, IsLeast, IsGreatest, lowerBounds, upperBounds]
  | @step cuts m c _ hr _ _ ih =>
    obtain ⟨⟨hx, hlo⟩, ⟨hm, hhi⟩⟩ := ih
    have hxm : x₀ ≤ m := hlo hm
    rw [abscissas_snoc]
    refine ⟨⟨List.mem_append_left _ hx, ?_⟩,
      ⟨List.mem_append_right _ (List.mem_map_of_mem hx), ?_⟩⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hlo ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      linarith [show b ≤ m from hhi hb]
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · linarith [show a ≤ m from hhi ha]
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      linarith [show x₀ ≤ b from hlo hb]

/-- Project a point through the vertical folds in reverse order. -/
def abscissaProjection (cuts : List ℝ) (s : ℝ) : ℝ :=
  cuts.foldr (fun c t ↦ min t (2 * c - t)) s

/-- The left tail is unchanged, the right tail reflects about the last cut, and the
central portion only samples the original clearances `H` on the left and `ρ` on the right. -/
theorem RightCuts.projection (h : RightCuts x₀ H ρ cuts m) (hH : 0 < H) (hρ : 0 < ρ) (s : ℝ) :
    (s ≤ x₀ → abscissaProjection cuts s = s) ∧
    (cuts ≠ [] → m ≤ s → abscissaProjection cuts s = m + x₀ - s) ∧
    (x₀ ≤ s → s ≤ m → abscissaProjection cuts s ∈ Set.Icc (x₀ - H) (x₀ + ρ)) := by
  induction h generalizing s with
  | nil =>
    refine ⟨fun _ ↦ rfl, fun hne ↦ (hne rfl).elim, fun hl hu ↦ ?_⟩
    change x₀ - H ≤ s ∧ s ≤ x₀ + ρ
    constructor <;> linarith
  | @step cuts m c h hr hn hf ih =>
    have hxm : x₀ ≤ m := h.extrema.1.2 h.extrema.2.1
    have hfold : abscissaProjection (cuts ++ [c]) s =
        abscissaProjection cuts (min s (2 * c - s)) := by
      simp [abscissaProjection, List.foldr_append]
    rw [hfold]
    refine ⟨fun hs ↦ ?_, fun _ hs ↦ ?_, fun hl hu ↦ ?_⟩
    · rw [min_eq_left (by linarith : s ≤ 2 * c - s)]
      exact (ih s).1 hs
    · rw [min_eq_right (by linarith : 2 * c - s ≤ s), (ih _).1 (by linarith)]
      ring
    let t := min s (2 * c - s)
    have ht : x₀ ≤ t := le_min hl (by linarith)
    have htc : t ≤ c := by
      rcases le_total s c with hs | hs
      · exact (min_le_left _ _).trans hs
      exact (min_le_right _ _).trans (by linarith)
    change abscissaProjection cuts t ∈ _
    by_cases he : cuts = []
    · rw [he]
      change x₀ - H ≤ t ∧ t ≤ x₀ + ρ
      constructor <;> linarith [hf he]
    rcases le_total t m with hm | hm
    · exact (ih t).2.2 ht hm
    rw [(ih t).2.1 he hm, Set.mem_Icc]
    constructor <;> linarith

/-- A copy `a` has lifted error `e` from `μ` modulo `2H`. -/
def AbscissaLift (H μ a e : ℝ) : Prop :=
  ∃ k : ℤ, a = μ + e + k * (2 * H)

private def nextErrors (es : List ℝ) (v : ℝ) : List ℝ :=
  es.map (fun e ↦ e - v) ++ es.map (fun e ↦ v - e)

private theorem nextErrors_sum (es : List ℝ) (v : ℝ) : (nextErrors es v).sum = 0 := by
  induction es with
  | nil => simp [nextErrors]
  | cons e es ih =>
    simp only [nextErrors, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    linarith

private theorem nextErrors_sq (es : List ℝ) (v : ℝ) :
    ((nextErrors es v).map (· ^ 2)).sum =
      2 * ((es.map (· ^ 2)).sum - 2 * v * es.sum + es.length * v ^ 2) := by
  induction es with
  | nil => simp [nextErrors]
  | cons e es ih =>
    simp only [nextErrors, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

private theorem nextErrors_lift {xs es : List ℝ} {μ : ℝ}
    (h : List.Forall₂ (AbscissaLift H μ) xs es) (v : ℝ) (k : ℤ) :
    List.Forall₂ (AbscissaLift H (μ + v))
      (xs ++ xs.map (fun a ↦ 2 * (μ + v + k * H) - a)) (nextErrors es v) := by
  unfold nextErrors
  apply List.rel_append
  · rw [List.forall₂_map_right_iff]
    apply h.imp
    rintro a e ⟨i, hi⟩
    exact ⟨i, by rw [hi]; ring⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply h.imp
  rintro a e ⟨i, hi⟩
  exact ⟨k - i, by rw [hi, Int.cast_sub]; ring⟩

private theorem exists_cut (h : RightCuts x₀ H ρ cuts m) (hH : 0 < H) {v : ℝ}
    (hv : 0 < v) (hvH : v ≤ H) (hρ : v < ρ) {μ : ℝ} (hμ : cuts = [] → μ = x₀) :
    ∃ k : ℤ, RightCuts x₀ H ρ (cuts ++ [μ + v + k * H]) (2 * (μ + v + k * H) - x₀) := by
  by_cases he : cuts = []
  · have hm : m = x₀ := by simpa [abscissas, he] using h.extrema.2.1
    refine ⟨0, h.step ?_ ?_ ?_⟩ <;> simp [hm, hμ he, hv, hvH, hρ]
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc hH (μ + v) m
  rw [Set.mem_Ioc, zsmul_eq_mul] at hk
  exact ⟨k, h.step hk.1 hk.2 (fun h' ↦ (he h').elim)⟩

/-- After `n` cuts the lifted mean is `x₀ + n * v` and the variance is `n * v ^ 2`.
The errors are paired with the physical list, preserving the multiplicity of each residue.
The last congruence controls the right-tail reflection. -/
theorem abscissa_drift (x₀ H ρ v : ℝ) (hH : 0 < H) (hv : 0 < v) (hvH : v ≤ H)
    (hρ : v < ρ) (n : ℕ) :
    ∃ (cuts : List ℝ) (m : ℝ) (es : List ℝ), cuts.length = n ∧ RightCuts x₀ H ρ cuts m ∧
      List.Forall₂ (AbscissaLift H (x₀ + n * v)) (abscissas x₀ cuts) es ∧ es.sum = 0 ∧
      (es.map (· ^ 2)).sum = (es.length : ℝ) * n * v ^ 2 ∧
      ∃ k : ℤ, m + x₀ = 2 * (x₀ + n * v) + k * (2 * H) := by
  induction n with
  | zero =>
    refine ⟨[], x₀, [0], rfl, .nil, .cons ⟨0, by simp⟩ .nil, by simp, by simp, 0, ?_⟩
    simp [two_mul]
  | succ n ih =>
    obtain ⟨cuts, m, es, hlen, h, hlift, hsum, hsq, -⟩ := ih
    let μ := x₀ + n * v
    have hμ : cuts = [] → μ = x₀ := by
      intro he
      simp [μ, ← hlen, he]
    obtain ⟨k, hk⟩ := exists_cut h hH hv hvH hρ hμ
    have hstep : x₀ + (↑(n + 1) : ℝ) * v = μ + v := by
      simp [μ, add_mul, add_assoc]
    rw [hstep]
    refine ⟨_, _, nextErrors es v, ?_, hk, ?_, nextErrors_sum es v, ?_, k, ?_⟩
    · simp [hlen]
    · rw [abscissas_snoc]
      exact nextErrors_lift hlift v k
    · rw [nextErrors_sq, hsq, hsum]
      simp only [nextErrors, List.length_append, List.length_map, Nat.cast_add, Nat.cast_one]
      ring
    · ring

/-- Number of physical copies outside every open interval of radius `w` about `A` modulo
`2H`. This includes copies at distance exactly `w`. -/
def abscissaMisses (A H w : ℝ) (xs : List ℝ) : ℕ :=
  (xs.filter (fun a ↦ decide (∀ k : ℤ, w ≤ |a - (A + k * (2 * H))|))).length

/-- Chebyshev's inequality for the physical copies, using any list of lifted errors. -/
theorem abscissaMisses_le {A w : ℝ} {xs es : List ℝ} (hw : 0 < w)
    (h : List.Forall₂ (AbscissaLift H A) xs es) :
    (abscissaMisses A H w xs : ℝ) * w ^ 2 ≤ (es.map (· ^ 2)).sum := by
  induction h with
  | nil => simp [abscissaMisses]
  | @cons a e xs es h _ ih =>
    obtain ⟨i, hi⟩ := h
    unfold abscissaMisses at ih ⊢
    by_cases hb : ∀ k : ℤ, w ≤ |a - (A + k * (2 * H))|
    · have ha : w ≤ |e| := by
        rw [show e = a - (A + i * (2 * H)) by rw [hi]; ring]
        exact hb i
      have he : w ^ 2 ≤ e ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hw.le ha 2
      simp [hb]
      linarith
    simp [hb]
    linarith [sq_nonneg e]

/-- A fixed depth suffices uniformly over the initial and target abscissas. Choose the
positive displacement in `(0, 2H]` even when the initial point already has the target residue. -/
theorem abscissa_concentration_of_depth (x₀ A H w ε ρ : ℝ) (hH : 0 < H) (hw : 0 < w)
    (n : ℕ) (hn : (0 : ℝ) < n) (hstep : 2 * H < n * min H ρ)
    (herr : (2 * H) ^ 2 < n * (ε * w ^ 2)) :
    ∃ (cuts : List ℝ) (m : ℝ), cuts.length = n ∧ RightCuts x₀ H ρ cuts m ∧
      (∃ k : ℤ, m + x₀ = 2 * A + k * (2 * H)) ∧
      (abscissaMisses A H w (abscissas x₀ cuts) : ℝ) < ε * (abscissas x₀ cuts).length := by
  obtain ⟨j, hj, -⟩ := existsUnique_add_zsmul_mem_Ioc (show 0 < 2 * H by positivity) A x₀
  rw [Set.mem_Ioc, zsmul_eq_mul] at hj
  let D := A + j * (2 * H) - x₀
  have hD : 0 < D := sub_pos.mpr hj.1
  have hDH : D ≤ 2 * H := by unfold D; linarith [hj.2]
  let v := D / n
  have hv : 0 < v := div_pos hD hn
  have hnD : n * v = D := mul_div_cancel₀ D hn.ne'
  have hvsmall : v < min H ρ := by
    apply (mul_lt_mul_iff_right₀ hn).mp
    rw [hnD]
    exact hDH.trans_lt hstep
  have hvbound : n * v ^ 2 < ε * w ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hn).mp
    calc
      _ = D ^ 2 := by rw [← hnD]; ring
      _ ≤ (2 * H) ^ 2 := pow_le_pow_left₀ hD.le hDH 2
      _ < _ := herr
  obtain ⟨cuts, m, es, hlen, h, hlift, -, hsq, k, hk⟩ :=
    abscissa_drift x₀ H ρ v hH hv (hvsmall.le.trans (min_le_left _ _))
      (hvsmall.trans_le (min_le_right _ _)) n
  have hμ : x₀ + n * v = A + j * (2 * H) := by rw [hnD]; unfold D; ring
  rw [hμ] at hlift hk
  refine ⟨cuts, m, hlen, h, ⟨2 * j + k, ?_⟩, ?_⟩
  · rw [hk]
    push_cast
    ring
  have hA : List.Forall₂ (AbscissaLift H A) (abscissas x₀ cuts) es := by
    apply hlift.imp
    rintro a e ⟨i, hi⟩
    exact ⟨j + i, by rw [hi, Int.cast_add]; ring⟩
  have hpos : 0 < (es.length : ℝ) := by
    rw [← hA.length_eq, length_abscissas]
    positivity
  apply (mul_lt_mul_iff_left₀ (pow_pos hw 2)).mp
  refine (abscissaMisses_le hw hA).trans_lt ?_
  rw [hsq, hA.length_eq]
  convert mul_lt_mul_of_pos_left hvbound hpos using 1 <;> ring

/-- For any first-cut clearance `ρ`, finitely many cuts to the right concentrate the
physical copies near `A` modulo `2H`. The rightmost copy gives the right-tail residue `2A`
after adding `x₀`. The depth is fixed before choosing either abscissa. -/
theorem abscissa_concentration (H w ε : ℝ) (hH : 0 < H) (hw : 0 < w) (hε : 0 < ε)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ n : ℕ, 0 < n ∧ ∀ x₀ A : ℝ,
      ∃ (cuts : List ℝ) (m : ℝ), cuts.length = n ∧ RightCuts x₀ H ρ cuts m ∧
        (∃ k : ℤ, m + x₀ = 2 * A + k * (2 * H)) ∧
        (abscissaMisses A H w (abscissas x₀ cuts) : ℝ) < ε * (abscissas x₀ cuts).length := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * H / min H ρ) ((2 * H) ^ 2 / (ε * w ^ 2)))
  have ⟨hs, he⟩ := max_lt_iff.mp hn
  have hmin := lt_min hH hρ
  have hn' : (0 : ℝ) < n := (div_pos (by positivity) hmin).trans hs
  refine ⟨n, by exact_mod_cast hn', fun x₀ A ↦ ?_⟩
  exact abscissa_concentration_of_depth x₀ A H w ε ρ hH hw n hn'
    ((div_lt_iff₀ hmin).mp hs) ((div_lt_iff₀ (by positivity)).mp he)

end StatMech.Tiles
