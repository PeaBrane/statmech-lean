module

public import StatMech.FK.Plane.Chain
public import StatMech.FK.Plane.Scales
public import StatMech.FK.Plane.Unique

/-!
# Exits from a domain of polynomial size

A connection over a horizontal distance of at least `2 n` in a box of radius `54 n ^ 3` leaves the
rectangle `Om n` through its left or right side. The inequality of Wu and Yang gives the same for
the free law on this rectangle (`exists_side`). Together with local uniqueness this gives the
structure `Arms` (`exists_arms`).
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
open StatMech.Network
namespace StatMech.FKDomain

variable {J : Sym2 Pt → ℝ≥0} {F D : Finset Pt} {q : ℝ} {hq : 1 ≤ q} {L : ℕ}

/-- The law on `D` depends only on the couplings inside `D`. -/
theorem pr_congr {J' : Sym2 Pt → ℝ≥0} (h : ∀ e ∈ D.sym2, J e = J' e)
    (𝓔 : Finset (Sym2 Pt) → Prop) : pr J hq D 𝓔 = pr J' hq D 𝓔 :=
  chance_act_congr (funext fun e ↦ by rw [h e.val e.property]) _ _ _ _

/-- **From a large set to a smaller one.** Let `Λ ⊆ D ⊆ B`, and let `D` contain all points of `B`
that are coupled to `Λ`. If `S` is joined in `B` to the outside of `Λ`, then it is joined in `D` to
the outside of `Λ`, with a worse probability. -/
theorem pr_not_meet_le (hq₂ : q < 2) {B Λ : Finset Pt} {S T : Set Pt} (hΛ : Λ ⊆ D) (hD : D ⊆ B)
    (hnb : ∀ y ∈ Λ, ∀ z ∈ B, J s(y, z) ≠ 0 → z ∈ D) (hS : S ⊆ Λ) (hT : Disjoint T Λ) :
    pr J hq D (fun ω ↦ ¬ Meet D S {z | z ∈ D ∧ z ∉ Λ} ω) ≤
      pr J hq B (fun ω ↦ ¬ Meet B S T ω) ^ (((2 - q) / 500) ^ 2) := by
  let J' : Sym2 Pt → ℝ≥0 := fun e ↦ if e ∈ B.sym2 then J e else 0
  have hJ' {e : Sym2 Pt} (he : e ∈ B.sym2) : J e = J' e := (ite_eq_left he).symm
  have hB {y z : Pt} (h : 0 < J' s(y, z)) : z ∈ B ∧ J s(y, z) ≠ 0 := by
    by_cases he : s(y, z) ∈ B.sym2
    · exact ⟨(mk_mem_sym2_iff.mp he).2, by rw [hJ' he]; exact h.ne'⟩
    · exact absurd h (by rw [show J' s(y, z) = 0 from ite_eq_right he]; exact lt_irrefl 0)
  rw [pr_congr fun e he ↦ hJ' (sym2_mono hD he), pr_congr fun e he ↦ hJ' he, pr_not, pr_not]
  have h₁ := free_apart_le (J := J') hq hq₂ hΛ (fun y hy z h ↦ hnb y hy z (hB h).1 (hB h).2) S hS
  have h₂ := free_le_wired (J := J') hq (hΛ.trans hD) (fun y _ z h ↦ (hB h).1) hS
  refine (sub_le_sub_left ?_ 1).trans (h₁.trans (Real.rpow_le_rpow
    (sub_nonneg.mpr (chance_le_one _ _)) (sub_le_sub_left (le_trans ?_ h₂) 1) (sq_nonneg _)))
  · exact chance_mono _ fun A ⟨x, y, hx, hy, h⟩ ↦
      ⟨x.val, hx, y.val, ⟨y.property, hy⟩, linked_iff_conn.mp h⟩
  · refine chance_mono _ fun A ⟨x, hx, y, hy, h⟩ ↦ ?_
    have hxB : x ∈ B := hD (hΛ (hS hx))
    exact ⟨⟨x, hxB⟩, ⟨y, h.mem hxB⟩, hx, Set.disjoint_left.mp hT hy, linked_iff_conn.mpr h⟩

/-- **An exit through one of the sides.** -/
theorem exists_side (hF : FiniteRange J F) (hL : ∀ x y, J s(x, y) ≠ 0 → ∀ i, |x i - y i| ≤ L)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hL₁ : 1 ≤ L)
    (hq₂ : q < 2) (h : 0 < wiredTheta J q (zero_lt_one.trans_le hq) 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₀, ∀ u ≥ u₀, ∀ᶠ n : ℕ in atTop, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n Set.univ ω) ≤ δ := by
  set κ := ((2 - q) / 500) ^ 2 with hκ'
  have hκ : 0 < κ := pow_pos (by linarith) 2
  obtain ⟨u₀, h₁⟩ := exists_connect (hq := hq) hF hL hconn hL₁ hq₂ h
    (δ := (δ ^ 2) ^ κ⁻¹) (by positivity)
  refine ⟨u₀, fun u hu ↦ ?_⟩
  filter_upwards [h₁ u hu, eventually_ge_atTop (u + L + 1)] with n ⟨K, hK, h₂⟩ hn
  have hh := le_hgt n
  have hh' : hgt n = (54 * n ^ 3 : ℕ) := by rw [hgt]; push_cast; rfl
  let Λ : Finset Pt := (Om n).filter fun x ↦ |x 0| ≤ n - L
  have hD : Om n ⊆ box 0 (54 * n ^ 3) := fun x hx ↦ by
    have h₃ := mem_Om.mp hx
    refine mem_box.mpr fun i ↦ ?_
    rw [← hh', Pi.zero_apply, sub_zero, abs_le]
    fin_cases i
    · change -hgt n ≤ x 0 ∧ x 0 ≤ hgt n
      omega
    · exact ⟨h₃.2.2.1, h₃.2.2.2⟩
  have h₃ := pr_not_meet_le (J := J) (hq := hq) (S := box 0 u) (T := box (across K) u) hq₂
    (filter_subset _ _ : Λ ⊆ Om n) hD (fun y hy z hz hyz ↦ ?_) (fun x hx ↦ ?_)
    (Set.disjoint_left.mpr fun y hy hy' ↦ ?_)
  · have h₄ : pr J hq (Om n) (fun ω ↦ ¬ (Exit L u 1 n Set.univ ω ∨ Exit L u (-1) n Set.univ ω)) ≤
        δ ^ 2 := by
      refine (pr_mono fun ω _ h₅ h₆ ↦ h₅ ?_).trans (h₃.trans ((Real.rpow_le_rpow pr_nonneg h₂
        hκ.le).trans_eq (Real.rpow_inv_rpow (sq_nonneg δ) hκ.ne')))
      obtain ⟨x, hx, y, ⟨hy, hyΛ⟩, hxy⟩ := h₆
      have h₇ : (n - L : ℤ) < |y 0| := by
        by_contra! h₇
        exact hyΛ (mem_filter.mpr ⟨hy, h₇⟩)
      rcases lt_abs.mp h₇ with h₈ | h₈
      · exact .inl ⟨x, hx, y, ⟨by rwa [one_mul], Set.mem_univ _⟩, hxy⟩
      · exact .inr ⟨x, hx, y, ⟨by rwa [neg_one_mul], Set.mem_univ _⟩, hxy⟩
    by_contra! h₅
    have h₆ := h₅ 1 (.inl rfl)
    have h₇ := h₅ (-1) (.inr rfl)
    have h₈ := (pr_not_mul_le (J := J) (hq := hq) (D := Om n) (monotone_exit (L := L) (u := u)
      (σ := 1) (n := n) (I := Set.univ)) (monotone_exit (σ := -1))).trans h₄
    nlinarith
  · obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    have h₄ := abs_le.mp (hL y z hyz 0)
    have h₅ := abs_le.mp hy'
    have h₆ := abs_le.mp (mem_box.mp hz 1)
    rw [← hh', Pi.zero_apply] at h₆
    rw [mem_Om]
    omega
  · have h₄ := abs_le.mp (mem_box.mp hx 0)
    have h₅ := abs_le.mp (mem_box.mp hx 1)
    rw [Pi.zero_apply] at h₄ h₅
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_Om.mpr (by omega), ?_⟩)
    rw [abs_le]
    omega
  · have h₄ := abs_le.mp (mem_box.mp hy 0)
    have h₅ := abs_le.mp (mem_filter.mp hy').2
    have h₆ : across K 0 = K := rfl
    rw [h₆] at h₄
    omega

/-- **Arms.** An infinite cluster of the wired measure gives local uniqueness and the exits. -/
theorem exists_arms (hF : FiniteRange J F) (hL : ∀ x y, J s(x, y) ≠ 0 → ∀ i, |x i - y i| ≤ L)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hL₁ : 1 ≤ L)
    (hq₂ : q < 2) (h : 0 < wiredTheta J q (zero_lt_one.trans_le hq) 0) :
    ∃ (M M' : ℕ → ℕ) (ε : ℕ → ℝ), Arms J hq L M M' ε := by
  have h₀ (u : ℕ) : (0 : ℝ) < 1 / (u + 1) := by positivity
  choose M hM hU using fun u : ℕ ↦ exists_uniq (hq := hq) hF hL hconn hL₁ u (h₀ u)
  let S (u : ℕ) : Set ℝ := {δ | 0 ≤ δ ∧ ∀ᶠ n : ℕ in atTop, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n Set.univ ω) ≤ δ}
  have hS (u : ℕ) : (S u).Nonempty := ⟨1, zero_le_one, Eventually.of_forall fun n ↦
    ⟨1, .inl rfl, pr_le_one⟩⟩
  have hS₀ (u : ℕ) : BddBelow (S u) := ⟨0, fun δ hδ ↦ hδ.1⟩
  have hS₁ (u : ℕ) : 0 ≤ sInf (S u) := le_csInf (hS u) fun δ hδ ↦ hδ.1
  refine ⟨M, M, fun u ↦ sInf (S u) + 1 / (u + 1), ?_, hM, fun _ ↦ le_rfl,
    Eventually.of_forall fun u z D hD ↦ (hU u z D hD).trans (le_add_of_nonneg_left (hS₁ u)),
    Eventually.of_forall fun u ↦ ?_⟩
  · rw [← add_zero (0 : ℝ)]
    refine Tendsto.add ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_order.mpr ⟨fun c hc ↦ Eventually.of_forall fun u ↦ hc.trans_le (hS₁ u),
      fun c hc ↦ ?_⟩
    obtain ⟨u₀, h₁⟩ := exists_side (hq := hq) hF hL hconn hL₁ hq₂ h (half_pos hc)
    filter_upwards [eventually_ge_atTop u₀] with u hu
    exact (csInf_le (hS₀ u) ⟨(half_pos hc).le, h₁ u hu⟩).trans_lt (half_lt_self hc)
  · obtain ⟨δ, hδ, h₁⟩ := exists_lt_of_csInf_lt (hS u) (lt_add_of_pos_right (sInf (S u)) (h₀ u))
    filter_upwards [hδ.2] with n ⟨σ, hσ, h₂⟩
    exact ⟨σ, hσ, h₂.trans h₁.le⟩

end StatMech.FKDomain
