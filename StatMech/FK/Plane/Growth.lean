module

public import StatMech.FK.Plane.Zigzag
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# From one scale to a larger one

If the two crossings at a scale `U` fail with probability at most `χ`, then long crossings fail
with probability at most a constant times `χ ^ κ` (`Fine.long`). Several disjoint strips give the
crossings at the scale `m U`, and they fail with probability at most a constant times `χ ^ 2`
(`Fine.next`).
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain

variable {J : Sym2 Pt → ℝ≥0} {a b q : ℝ} {c L R : ℕ} {hq : 1 ≤ q} {U : Fin 2 → ℕ} {χ κ : ℝ}

theorem Fine.mono {χ' : ℝ} (h : Fine J hq L U χ) (hχ : χ ≤ χ') : Fine J hq L U χ' :=
  fun k ↦ (h k).trans hχ

theorem Fine.nonneg (h : Fine J hq L U χ) : 0 ≤ χ := pr_nonneg.trans (h 0)

/-- The zigzag joins the start of the first horizontal leg to the end of the leg that starts
at `x`. -/
def Zig (U : Fin 2 → ℕ) (L R : ℕ) (k : Fin 2) (x₁ o₁ x ζ o : ℤ) : Finset (Sym2 Pt) → Prop :=
  Meet (region k (U k) (U (k + 1)) R x₁ x ζ o) ((flat k (U k) (U (k + 1)) x₁ 1 o₁).st L)
    ((flat k (U k) (U (k + 1)) x ζ o).en L)

theorem Fine.le_rpow (h : Fine J hq L U χ) (hκ₁ : κ ≤ 1) (hχ : χ ≤ 1) : χ ≤ χ ^ κ := by
  rcases h.nonneg.eq_or_lt with rfl | h₀
  · exact Real.rpow_nonneg le_rfl _
  · simpa using Real.rpow_le_rpow_of_exponent_ge h₀ hχ hκ₁

theorem Fine.zig_zero (h : Fine J hq L U χ) (hJ : Model J a b c L R) (k : Fin 2) (x₁ o₁ : ℤ)
    {D : Finset Pt} (hD : ∀ z : Pt, x₁ - 4 * U k ≤ z k → z k ≤ x₁ + 16 * U k →
      o₁ - 4 * U (k + 1) ≤ z (k + 1) → z (k + 1) ≤ o₁ + 16 * U (k + 1) → z ∈ D) :
    pr J hq D (fun ω ↦ ¬ Zig U L R k x₁ o₁ x₁ 1 o₁ ω) ≤ χ := by
  have h₀ : pr J hq D (fun ω ↦ ¬ (flat k (U k) (U (k + 1)) x₁ 1 o₁).Cr L ω) ≤ χ := by
    refine h.cross hJ.inv (.inl rfl) (.inl rfl) rfl ?_ fun z h₁ h₂ h₃ h₄ ↦ ?_
    · simp only [flat]
      ring
    · simp only [flat] at h₁ h₂ h₃ h₄
      exact hD z (by omega) (by omega) (by omega) (by omega)
  have hsub : (flat k (U k) (U (k + 1)) x₁ 1 o₁).pts ⊆
      region k (U k) (U (k + 1)) R x₁ x₁ 1 o₁ := fun z hz ↦ ?_
  · exact le_trans (pr_mono fun ω _ h₁ (h₂ : (flat k (U k) (U (k + 1)) x₁ 1 o₁).Cr L ω) ↦
      h₁ (h₂.mono hsub subset_rfl subset_rfl subset_rfl)) h₀
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
  simp only [flat] at h₁ h₂ h₃ h₄
  exact ⟨by omega, by omega, by omega, .inr ⟨by omega, by omega, by omega⟩⟩

theorem Fine.zig_succ (h : Fine J hq L U χ) (hJ : Model J a b c L R) (hκ : 0 < κ)
    (hglue : Glues J hq κ (8 * L : ℕ) R) (hU : ∀ k, 20 * L + 4 * R < U k) (k : Fin 2)
    {x₁ o₁ x ζ o : ℤ} (hx : x₁ ≤ x)
    (hζo : ζ = 1 ∧ o = o₁ ∨ ζ = -1 ∧ o = -12 * U (k + 1) - o₁) {D : Finset Pt}
    (hD : ∀ z : Pt, x₁ - 4 * U k ≤ z k → z k ≤ x + 22 * U k →
      o₁ - 4 * U (k + 1) ≤ z (k + 1) → z (k + 1) ≤ o₁ + 16 * U (k + 1) → z ∈ D) :
    pr J hq D (fun ω ↦ ¬ Zig U L R k x₁ o₁ (x + 6 * U k) (-ζ) (-12 * U (k + 1) - o) ω) ≤
      pr J hq D (fun ω ↦ ¬ Zig U L R k x₁ o₁ x ζ o ω) + 8 * χ ^ κ := by
  have hp := hU k
  have hr := hU (k + 1)
  have hζ : ζ = 1 ∨ ζ = -1 := hζo.imp And.left And.left
  have hcr {Q : Leg} (hτ : Q.τ = 1 ∨ Q.τ = -1) (hτ' : Q.τ' = 1 ∨ Q.τ' = -1)
      (hs : Q.e = Q.s + 12 * U Q.k) (hc : Q.d = Q.c + 4 * U (Q.k + 1))
      (hD : ∀ z : Pt, Q.s - 4 * U Q.k ≤ Q.τ * z Q.k → Q.τ * z Q.k ≤ Q.e + 4 * U Q.k →
        Q.c - U (Q.k + 1) ≤ Q.τ' * z (Q.k + 1) → Q.τ' * z (Q.k + 1) ≤ Q.d + U (Q.k + 1) → z ∈ D) :
      4 * pr J hq D (fun ω ↦ ¬ Q.Cr L ω) ^ κ ≤ 4 * χ ^ κ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pr_nonneg (h.cross hJ.inv hτ hτ' hs hc hD) hκ.le)
      (by norm_num)
  have hband {z : Pt} (h₁ : o - 4 * U (k + 1) ≤ ζ * z (k + 1))
      (h₂ : ζ * z (k + 1) ≤ 16 * U (k + 1) + o) :
      o₁ - 4 * U (k + 1) ≤ z (k + 1) ∧ z (k + 1) ≤ o₁ + 16 * U (k + 1) := by
    rcases hζo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hB : ∀ z ∈ (flat k (U k) (U (k + 1)) x₁ 1 o₁).st L, z k ≤ x₁ + L := by
    rintro z ⟨-, h₁⟩
    simp only [flat] at h₁
    omega
  have hBE : (flat k (U k) (U (k + 1)) x₁ 1 o₁).st L ⊆
      region k (U k) (U (k + 1)) R x₁ x ζ o := by
    rintro z ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩
    simp only [flat] at h₁ h₂ h₃ h₄ h₅
    refine ⟨by omega, ?_, ?_, .inl (by omega)⟩ <;>
      rcases hζo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h₁ := hJ.rise_le (hq := hq) (D := D) hglue hζ hx hp hr hB hBE fun z h₁ h₂ h₃ h₄ ↦
    have h₅ := hband (z := z) (by omega) (by omega)
    hD z (by omega) (by omega) h₅.1 h₅.2
  have h₂ := hJ.flat_le (hq := hq) (D := D) hglue hζ hx hp hr hB hBE fun z h₁ h₂ h₃ h₄ ↦
    have h₅ := hband (z := z) (by omega) (by omega)
    hD z (by omega) (by omega) h₅.1 h₅.2
  have h₃ := hcr (Q := rise k (U k) (U (k + 1)) x ζ o) hζ (.inl rfl)
    (by simp only [rise]; ring) (by simp only [rise, fin_add_two]; ring) fun z h₁ h₂ h₃ h₄ ↦ by
      simp only [rise, fin_add_two] at h₁ h₂ h₃ h₄
      have h₅ := hband (z := z) (by omega) (by omega)
      exact hD z (by omega) (by omega) h₅.1 h₅.2
  have h₄ := hcr (Q := ⟨k, 1, ζ, x + 6 * U k, x + 18 * U k, 7 * U (k + 1) + o,
    11 * U (k + 1) + o⟩) (.inl rfl) hζ (by ring) (by ring) fun z h₁ h₂ h₃ h₄ ↦ by
      simp only at h₁ h₂ h₃ h₄
      have h₅ := hband (z := z) (by omega) (by omega)
      exact hD z (by omega) (by omega) h₅.1 h₅.2
  refine (h₂.trans (add_le_add (h₁.trans (add_le_add_right h₃ _)) h₄)).trans_eq ?_
  change pr J hq D (fun ω ↦ ¬ Zig U L R k x₁ o₁ x ζ o ω) + _ + _ = _
  ring

/-- The zigzag with `i` turns. -/
theorem Fine.not_zigzag_le (h : Fine J hq L U χ) (hJ : Model J a b c L R) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hglue : Glues J hq κ (8 * L : ℕ) R) (hχ : χ ≤ 1) (hU : ∀ k, 20 * L + 4 * R < U k) (k : Fin 2)
    (x₁ o₁ : ℤ) (i : ℕ) {D : Finset Pt}
    (hD : ∀ z : Pt, x₁ - 4 * U k ≤ z k → z k ≤ x₁ + 6 * (U k * i) + 16 * U k →
      o₁ - 4 * U (k + 1) ≤ z (k + 1) → z (k + 1) ≤ o₁ + 16 * U (k + 1) → z ∈ D) :
    ∃ ζ o : ℤ, (ζ = 1 ∧ o = o₁ ∨ ζ = -1 ∧ o = -12 * U (k + 1) - o₁) ∧
      pr J hq D (fun ω ↦ ¬ Zig U L R k x₁ o₁ (x₁ + 6 * (U k * i)) ζ o ω) ≤
        (8 * i + 1) * χ ^ κ := by
  induction i with
  | zero =>
    refine ⟨1, o₁, .inl ⟨rfl, rfl⟩, ?_⟩
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, one_mul] at hD ⊢
    exact (h.zig_zero hJ k x₁ o₁ hD).trans (h.le_rpow hκ₁ hχ)
  | succ i ih =>
    have hi : (U k : ℤ) * (i + 1 : ℕ) = U k * i + U k := by
      push_cast
      ring
    have hi₀ : (0 : ℤ) ≤ U k * i := by positivity
    rw [hi] at hD ⊢
    obtain ⟨ζ, o, hζo, ih⟩ := ih fun z h₁ h₂ h₃ h₄ ↦ hD z h₁ (by omega) h₃ h₄
    refine ⟨-ζ, -12 * U (k + 1) - o, ?_, ?_⟩
    · rcases hζo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, by ring⟩
    · rw [show x₁ + 6 * ((U k : ℤ) * i + U k) = x₁ + 6 * (U k * i) + 6 * U k by ring]
      refine ((h.zig_succ hJ hκ hglue hU k (by omega) hζo fun z h₁ h₂ h₃ h₄ ↦
        hD z h₁ (by omega) h₃ h₄).trans (add_le_add_left ih _)).trans_eq ?_
      push_cast
      ring

/-- **Long crossings.** -/
theorem Fine.long (h : Fine J hq L U χ) (hJ : Model J a b c L R) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hglue : Glues J hq κ (8 * L : ℕ) R) (hχ : χ ≤ 1) (hU : ∀ k, 20 * L + 4 * R < U k) (k : Fin 2)
    (x₁ o₁ : ℤ) (i : ℕ) {D : Finset Pt}
    (hD : ∀ z : Pt, x₁ - 4 * U k ≤ z k → z k ≤ x₁ + 6 * (U k * i) + 16 * U k →
      o₁ - 4 * U (k + 1) ≤ z (k + 1) → z (k + 1) ≤ o₁ + 16 * U (k + 1) → z ∈ D) {s e c d : ℤ}
    (hs : x₁ + L ≤ s) (hse : s + L ≤ e) (he : e + L ≤ x₁ + 6 * (U k * i) + 12 * U k)
    (hc : c ≤ o₁ - R) (hd : o₁ + 12 * U (k + 1) + R ≤ d) :
    pr J hq D (fun ω ↦ ¬ (leg k s e c d).Cr L ω) ≤ (8 * i + 1) * χ ^ κ := by
  obtain ⟨ζ, o, hζo, h₁⟩ := h.not_zigzag_le hJ hκ hκ₁ hglue hχ hU k x₁ o₁ i hD
  refine (pr_mono fun ω hω h₂ h₃ ↦ h₂ (cross_of_meet hse (hJ.short hω) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) h₃)).trans h₁
  · obtain ⟨-, h₄, h₅, -⟩ := hz
    rcases hζo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have h₄ := hz.2
    simp only [flat] at h₄
    omega
  · have h₄ := hz.2
    simp only [flat] at h₄
    omega

/-- **The next scale.** -/
theorem Fine.next (h : Fine J hq L U χ) (hJ : Model J a b c L R) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hglue : Glues J hq κ (8 * L : ℕ) R) (hχ : χ ≤ 1) (hU : ∀ k, 20 * L + 4 * R < U k) {m : ℕ}
    (hm : 1 ≤ m) : Fine J hq L (fun k ↦ 6 * m * U k) (((96 * m + 1) * χ ^ κ) ^ m) := by
  intro k
  change pr J hq (slab k (-(4 * (6 * m * U k : ℕ))) (16 * (6 * m * U k : ℕ))
    (-(6 * m * U (k + 1) : ℕ)) (5 * (6 * m * U (k + 1) : ℕ))) (fun ω ↦
      ¬ (leg k 0 (12 * (6 * m * U k : ℕ)) 0 (4 * (6 * m * U (k + 1) : ℕ))).Cr L ω) ≤ _
  have hp := hU k
  have hr := hU (k + 1)
  set p : ℕ := U k with hpU
  set r : ℕ := U (k + 1) with hrU
  have h₁ : ((6 * m * p : ℕ) : ℤ) = 6 * (p * m : ℕ) := by push_cast; ring
  have h₂ : ((6 * m * r : ℕ) : ℤ) = 6 * (r * m : ℕ) := by push_cast; ring
  have hpm : p ≤ p * m := Nat.le_mul_of_pos_right _ hm
  have hrm : r ≤ r * m := Nat.le_mul_of_pos_right _ hm
  simp only [h₁, h₂]
  let D' (j : ℕ) : Finset Pt := if j < m then slab k (-(10 * p)) (12 * (6 * (p * m : ℕ)) + 10 * p)
    (24 * (r * j : ℕ)) (24 * (r * j : ℕ) + 20 * r) else ∅
  have hD' {j : ℕ} (hj : j < m) : D' j = slab k (-(10 * p)) (12 * (6 * (p * m : ℕ)) + 10 * p)
    (24 * (r * j : ℕ)) (24 * (r * j : ℕ) + 20 * r) := ite_eq_left hj
  have hrj {j j' : ℕ} (hj : j < j') : r * j + r ≤ r * j' := by
    calc r * j + r = r * (j + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left r hj
  set Q := leg k 0 (12 * (6 * (p * m : ℕ))) 0 (4 * (6 * (r * m : ℕ)))
  refine (pr_mono fun ω _ h' ↦ (fun j _ ↦ h' : ∀ j ∈ Finset.range m, ¬ Q.Cr L ω)).trans
    ((pr_forall_not_le (Finset.range m) (D' := D') (𝓕 := fun _ ↦ Q.Cr L) (fun j ↦ ?_)
      (fun j hj j' hj' hjj ↦ ?_) fun _ ↦ monotone_meet).trans ?_)
  · by_cases hj : j < m
    · rw [hD' hj]
      intro z hz
      have h₃ := mem_slab.mp hz
      have h₄ := hrj hj
      rw [mem_slab]
      omega
    · rw [show D' j = ∅ from ite_eq_right hj]
      exact empty_subset _
  · rw [hD' (mem_range.mp hj), hD' (mem_range.mp hj'), Finset.disjoint_left]
    intro z hz hz'
    have h₃ := mem_slab.mp hz
    have h₄ := mem_slab.mp hz'
    rcases Nat.lt_or_gt_of_ne hjj with h₅ | h₅
    · have := hrj h₅
      omega
    · have := hrj h₅
      omega
  · refine (prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr pr_le_one)
      (g := fun _ ↦ (96 * m + 1) * χ ^ κ) fun j hj ↦ ?_).trans_eq (by rw [prod_const, card_range])
    have hj := mem_range.mp hj
    rw [← pr_not]
    have h₆ : (U k : ℤ) * (12 * m : ℕ) = 12 * (p * m : ℕ) := by push_cast; ring
    refine (h.long hJ hκ hκ₁ hglue hχ hU k (-(6 * p)) (4 * r + 24 * (r * j : ℕ)) (12 * m)
      (fun z h₃ h₄ h₅ h₆' ↦ ?_) ?_ ?_ ?_ ?_ ?_).trans_eq (by push_cast; ring)
    · rw [hD' hj, mem_slab]
      rw [h₆] at h₄
      omega
    · omega
    · omega
    · rw [h₆]
      omega
    · omega
    · have h₄ := hrj hj
      omega

end StatMech.FKDomain
