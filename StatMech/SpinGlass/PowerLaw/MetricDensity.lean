module

public import StatMech.SpinGlass.PowerLaw.MetricData
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic

/-!
# Geometry of retained sites in a lattice cube

Site dilution in Pei, *Power-law spin-glass order on positive-density sets without
moment assumptions*. The ball argument takes signed displacements around the
periodic seam. The covering argument uses real grid cells in the free cube and
selects one retained site in each occupied cell. All constants are independent
of the side length and the pattern of deleted sites.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.SpinGlass.PowerLaw.Metric

variable {d L : ℕ} {ρ C : ℝ}

/-- Separation of two coordinates in the free cube, indexed starting at zero. -/
def coordGap (a b : Fin L) : ℝ := |(a.val : ℝ) - b.val|

/-- Separation of two coordinates with opposite faces identified. -/
def circularGap (a b : Fin L) : ℝ := min (coordGap a b) (L - coordGap a b)

private theorem coordGap_le_side (a b : Fin L) : coordGap a b ≤ L := by
  have ha : (a.val : ℝ) ≤ L := Nat.cast_le.mpr a.isLt.le
  have hb : (b.val : ℝ) ≤ L := Nat.cast_le.mpr b.isLt.le
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) a.val],
    by linarith [Nat.cast_nonneg (α := ℝ) b.val]⟩

-- At a tie keep the ordinary displacement. Either choice is injective for a fixed center.
private def signedGap (a b : Fin L) : ℤ :=
  let k := (a.val : ℤ) - b.val
  if 2 * k.natAbs ≤ L then k else if 0 ≤ k then k - L else k + L

private theorem signedGap_injective (a : Fin L) : Function.Injective (signedGap a) := by
  intro b c he
  apply Fin.ext
  simp only [signedGap] at he
  split_ifs at he <;> omega

private theorem signedGap_length (a b : Fin L) :
    ((signedGap a b).natAbs : ℝ) = circularGap a b := by
  let k := (a.val : ℤ) - b.val
  have hk : k.natAbs ≤ L := by unfold k; omega
  have hl : (signedGap a b).natAbs = min k.natAbs (L - k.natAbs) := by
    unfold k
    simp only [signedGap]
    split_ifs <;> omega
  have he : (k.natAbs : ℝ) = coordGap a b := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simp only [k, Int.cast_sub, Int.cast_natCast, coordGap]
  rw [hl, Nat.cast_min, Nat.cast_sub hk, he, circularGap]

private def shiftCode {n : ℕ} (k : ℤ) (hk : k.natAbs ≤ n) : Fin (2 * n + 1) :=
  ⟨(k + n).toNat, by omega⟩

private theorem shiftCode_inj {n : ℕ} {k l : ℤ} {hk : k.natAbs ≤ n} {hl : l.natAbs ≤ n}
    (h : shiftCode k hk = shiftCode l hl) : k = l := by
  have he : (k + n).toNat = (l + n).toNat := congrArg Fin.val h
  omega

variable {V : Type*} [Fintype V] [MetricSpace V] {X : V → Fin d → Fin L}

/-- Closed balls fit in a product of signed integer intervals even when they wrap. -/
theorem density_ball (hinj : Function.Injective X)
    (hlo : ∀ x y i, circularGap (X x i) (X y i) ≤ dist x y)
    (x : V) {r : ℝ} (hr : 0 ≤ r) : mass (ball x r) ≤ (2 * r + 1) ^ d := by
  have hb (y : ↥(ball x r)) (i : Fin d) :
      (signedGap (X x i) (X y i)).natAbs ≤ ⌊r⌋₊ := by
    have hy : dist x y ≤ r := (mem_filter.mp y.property).2
    apply Nat.le_floor
    rw [signedGap_length]
    exact (hlo x y i).trans hy
  let f : ↥(ball x r) → Fin d → Fin (2 * ⌊r⌋₊ + 1) :=
    fun y i ↦ shiftCode _ (hb y i)
  have hf : Function.Injective f := by
    intro y z he
    apply Subtype.ext
    apply hinj
    funext i
    exact signedGap_injective (X x i) (shiftCode_inj (congrFun he i))
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  refine (Nat.cast_le.mpr hcard).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hr]) _

omit [MetricSpace V] in
private theorem representatives {A : Type*} [Fintype A] (f : V → A) :
    ∃ S : Finset V, S.card ≤ Fintype.card A ∧ ∀ x, ∃ y ∈ S, f x = f y := by
  classical
  have hs : Set.SurjOn f Set.univ ↑(univ.image f) := by
    intro a ha
    obtain ⟨x, _, hx⟩ := mem_image.mp ha
    exact ⟨x, Set.mem_univ _, hx⟩
  obtain ⟨S, _, hi, he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  refine ⟨S, ?_, fun x ↦ ?_⟩
  · rw [← card_image_of_injOn hi]
    exact card_le_univ _
  have hx : f x ∈ S.image f := he.symm ▸ mem_image_of_mem f (mem_univ x)
  obtain ⟨y, hy, hfy⟩ := mem_image.mp hx
  exact ⟨y, hy, hfy.symm⟩

private def gridIndex (s : ℝ) (hs : 0 ≤ s) (a : Fin L) : Fin (⌊s * L⌋₊ + 1) :=
  ⟨⌊s * a.val⌋₊, Nat.lt_succ_of_le <| Nat.floor_mono <|
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a.isLt.le) hs⟩

private theorem same_cell {s : ℝ} {hs : 0 ≤ s} {a b : Fin L}
    (he : gridIndex s hs a = gridIndex s hs b) : s * coordGap a b ≤ 1 := by
  have ha := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg (α := ℝ) a.val))
  have hb := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg (α := ℝ) b.val))
  have ha' := Nat.lt_floor_add_one (s * a.val)
  have hb' := Nat.lt_floor_add_one (s * b.val)
  have he' : ⌊s * a.val⌋₊ = ⌊s * b.val⌋₊ := congrArg Fin.val he
  rw [he'] at ha ha'
  rw [coordGap, ← abs_of_nonneg hs, ← abs_mul, mul_sub, abs_le]
  constructor <;> linarith

/-- A cover with retained centers. The count is expressed before applying the density bound. -/
theorem density_cover (hC : 0 < C)
    (hhi : ∀ x y, ∀ r : ℝ, 0 ≤ r → (∀ i, coordGap (X x i) (X y i) ≤ r) → dist x y ≤ C * r)
    {u : ℝ} (hu : 0 < u) (huL : u ≤ L) :
    ∃ S : Finset V, mass S * u ^ d ≤ ((C + 1) * L) ^ d ∧ ∀ x, ∃ y ∈ S, dist x y ≤ u := by
  have hs : 0 ≤ C / u := by positivity
  let f := fun x i ↦ gridIndex (C / u) hs (X x i)
  obtain ⟨S, hc, hrep⟩ := representatives f
  refine ⟨S, ?_, fun x ↦ ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
    have hm : mass S ≤ ((⌊C / u * L⌋₊ : ℝ) + 1) ^ d := by
      unfold mass
      exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ u ^ d)).trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (C / u * L + 1) * u := by
        gcongr
        exact Nat.floor_le (by positivity)
      _ = C * L + u := by field_simp
      _ ≤ _ := by linarith
  obtain ⟨y, hy, he⟩ := hrep x
  refine ⟨y, hy, (hhi x y (u / C) (by positivity) ?_).trans (by rw [mul_div_cancel₀ _ hC.ne'])⟩
  intro i
  have hi := same_cell (congrFun he i)
  rw [div_mul_eq_mul_div, div_le_iff₀ hu, one_mul, mul_comm C] at hi
  exact (le_div_iff₀ hC).mpr hi

/-- One constant for volume, diameter and covers at every side length. -/
def densityH (d : ℕ) (ρ C : ℝ) : ℝ := max 1 (max (3 ^ d) ((C + 1) ^ d / ρ))

/-- Lower bound required by the metric comparison theorem. -/
theorem one_le_densityH (d : ℕ) (ρ C : ℝ) : 1 ≤ densityH d ρ C := le_max_left _ _

private theorem exp_scale_pow (hd : 0 < d) (t : ℝ) : exp (t / d) ^ d = exp t := by
  rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]

variable [DecidableEq V]

/-- Arbitrary retained sites of density at least ρ. The upper comparison uses the free
coordinate gaps and the lower comparison uses the circular gaps, for both boundary choices. -/
theorem density_geometry (hd : 0 < d) (hL : 0 < L) (hρ : 0 < ρ) (hC : 0 < C)
    (hinj : Function.Injective X) (hdens : ρ * (L : ℝ) ^ d ≤ pop V)
    (hlo : ∀ x y i, circularGap (X x i) (X y i) ≤ dist x y)
    (hhi : ∀ x y, ∀ r : ℝ, 0 ≤ r → (∀ i, coordGap (X x i) (X y i) ≤ r) → dist x y ≤ C * r) :
    Geometry V d (densityH d ρ C) := by
  have hn : 0 < pop V := lt_of_lt_of_le (by positivity) hdens
  have hH := one_le_densityH d ρ C
  have hHp : 0 < densityH d ρ C := by linarith
  have hbox : ((C + 1) * L) ^ d ≤ densityH d ρ C * pop V := by
    have hc : (C + 1) ^ d / ρ ≤ densityH d ρ C := le_max_of_le_right (le_max_right _ _)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ).mp hc) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hdens hHp.le
  constructor
  · intro x _ y _
    refine (hhi x y L (by positivity) (fun i ↦ coordGap_le_side _ _)).trans ?_
    apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
    rw [mul_pow (densityH d ρ C), exp_scale_pow hd, exp_log hn]
    refine le_trans ?_ (hbox.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hH hd.ne') hn.le))
    exact pow_le_pow_left₀ (by positivity) (by gcongr; linarith) _
  · intro x r hr
    have hr' : 0 ≤ r := by linarith
    have hc : (3 : ℝ) ^ d ≤ densityH d ρ C := le_max_of_le_right (le_max_left _ _)
    refine (density_ball hinj hlo x hr').trans ?_
    rw [rpow_natCast]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ r ^ d))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  intro t _ ht
  have hnL : pop V ≤ (L : ℝ) ^ d := by
    have hc := Fintype.card_le_of_injective X hinj
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
    unfold pop
    exact_mod_cast hc
  have hu : exp (t / d) ≤ L := by
    apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
    rw [exp_scale_pow hd]
    exact ((exp_le_exp.mpr ht).trans_eq (exp_log hn)).trans hnL
  obtain ⟨S, hc, hrep⟩ := density_cover hC hhi (exp_pos _) hu
  rw [exp_scale_pow hd] at hc
  exact ⟨S, (le_div_iff₀ (exp_pos _)).mpr (hc.trans hbox), hrep⟩

/-- The free and periodic Euclidean formulas give the same constant depending only on d and ρ.
The metric on the retained sites is specified by its squared distance, so no product metric
instance (which would use the maximum coordinate distance) is needed. -/
theorem density_geometry_euclidean (hd : 0 < d) (hL : 0 < L) (hρ : 0 < ρ)
    (hinj : Function.Injective X) (hdens : ρ * (L : ℝ) ^ d ≤ pop V)
    (hmetric : (∀ x y, dist x y ^ 2 = ∑ i, coordGap (X x i) (X y i) ^ 2) ∨
      (∀ x y, dist x y ^ 2 = ∑ i, circularGap (X x i) (X y i) ^ 2)) :
    Geometry V d (densityH d ρ (√d)) := by
  obtain ⟨δ, hlo, hhi, he⟩ : ∃ δ : Fin L → Fin L → ℝ,
      (∀ a b, circularGap a b ≤ δ a b) ∧ (∀ a b, δ a b ≤ coordGap a b) ∧
      (∀ x y, dist x y ^ 2 = ∑ i, δ (X x i) (X y i) ^ 2) := by
    rcases hmetric with h | h
    · exact ⟨coordGap, fun _ _ ↦ min_le_left _ _, fun _ _ ↦ le_rfl, h⟩
    · exact ⟨circularGap, fun _ _ ↦ le_rfl, fun _ _ ↦ min_le_left _ _, h⟩
  have hnn (a b : Fin L) : 0 ≤ δ a b := by
    refine le_trans ?_ (hlo a b)
    rw [← signedGap_length]
    positivity
  apply density_geometry hd hL hρ (by positivity) hinj hdens
  · intro x y i
    refine (hlo _ _).trans (le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_)
    rw [he]
    exact single_le_sum (fun j _ ↦ sq_nonneg (δ (X x j) (X y j))) (mem_univ i)
  intro x y r hr hxy
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [he, mul_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin d, r ^ 2 := sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (hnn _ _) ((hhi _ _).trans (hxy i)) _
    _ = _ := by simp

end StatMech.SpinGlass.PowerLaw.Metric
