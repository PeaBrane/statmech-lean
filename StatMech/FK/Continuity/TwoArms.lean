module

public import StatMech.FK.Continuity.Boxes
public import StatMech.FK.Continuity.TwoLarge

/-!
# Arms from many vertices

If two disjoint boxes have no coupling between them, then the arms from their centers are at most as
likely as independent arms in the two wired boxes (`chance_two_arms_le`). With a second moment
(`sq_mul_chance_none_le`) this shows that one of many vertices has an arm.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.Network

/-- **Second moment.** If every event `F i` with `i ∈ s` has probability at least `θ`, then it is
unlikely that none of them occurs, unless the events have large correlations. -/
theorem sq_mul_chance_none_le {Ω ι : Type*} [Fintype Ω] (μ : Weight Ω) (s : Finset ι)
    (F : ι → Ω → Prop) {θ : ℝ} (hθ : 0 ≤ θ) (h : ∀ i ∈ s, θ ≤ chance μ (F i)) :
    (θ * #s) ^ 2 * chance μ (fun ω ↦ ∀ i ∈ s, ¬ F i ω) ≤
      ∑ i ∈ s, ∑ j ∈ s, chance μ (fun ω ↦ F i ω ∧ F j ω) - (θ * #s) ^ 2 := by
  set m := θ * #s
  have hm : 0 ≤ m := by positivity
  let ind (P : Prop) : ℝ := if P then 1 else 0
  have h₁ : μ.expect (fun ω ↦ m ^ 2 • ind (∀ i ∈ s, ¬ F i ω)) ≤
      μ.expect fun ω ↦ ((∑ i ∈ s, ∑ j ∈ s, ind (F i ω ∧ F j ω)) +
        ((-(2 * m)) • ∑ i ∈ s, ind (F i ω))) + m ^ 2 := by
    refine μ.expect_mono fun ω ↦ ?_
    have h₂ : ∑ i ∈ s, ∑ j ∈ s, ind (F i ω ∧ F j ω) = (∑ i ∈ s, ind (F i ω)) ^ 2 := by
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      by_cases h₃ : F i ω <;> by_cases h₄ : F j ω <;> simp [ind, h₃, h₄]
    rw [h₂, smul_eq_mul, smul_eq_mul]
    by_cases h₃ : ∀ i ∈ s, ¬ F i ω
    · rw [sum_eq_zero fun i hi ↦ ite_eq_right (h₃ i hi), show ind (∀ i ∈ s, ¬ F i ω) = 1 from
        ite_eq_left h₃]
      nlinarith
    · rw [show ind (∀ i ∈ s, ¬ F i ω) = 0 from ite_eq_right h₃]
      nlinarith [sq_nonneg (∑ i ∈ s, ind (F i ω) - m)]
  rw [Weight.expect_smul, Weight.expect_add, Weight.expect_add, Weight.expect_const,
    Weight.expect_smul, expect_sum, expect_sum] at h₁
  simp only [expect_sum, smul_eq_mul] at h₁
  have h₂ : m ≤ ∑ i ∈ s, chance μ (F i) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum h)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  change m ≤ ∑ i ∈ s, μ.expect (fun ω ↦ ind (F i ω)) at h₂
  change m ^ 2 * μ.expect (fun ω ↦ ind (∀ i ∈ s, ¬ F i ω)) ≤
    ∑ i ∈ s, ∑ j ∈ s, μ.expect (fun ω ↦ ind (F i ω ∧ F j ω)) - m ^ 2
  nlinarith

variable {V : Type*} {J : Sym2 V → ℝ≥0} {q : ℝ} {Λ₁ Λ₂ Δ : Finset V}

/-- The arm from `x` to the outside of `Λ₁` in a larger wired box, after the outside of `Λ₁` is
wired. -/
theorem chance_wire_arm (hJ : ∀ x, Summable fun y ↦ (J s(x, y) : ℝ)) (hq : 0 < q) {x : V}
    (hx : x ∈ Λ₁) (h : Λ₁ ⊆ Δ) : chance (((wiredBoxNet Δ).wireSet (outBox Λ₁ Δ)).fk
      (boxAct J (fun y ↦ ∑' z : {z // z ∉ Δ}, (J s(y, z.val) : ℝ)) Δ)
        (boxAct_nonneg (outside_nonneg J Δ)) q hq)
          ((wiredBoxNet Δ).Joined {some ⟨x, h hx⟩} (outBox Λ₁ Δ)) = wiredArm J q hq x Λ₁ := by
  have h₁ := chance_wire_box (J := J) hx h (outside_nonneg J Δ) hq
  simp only [tsum_split hJ h] at h₁
  exact h₁

/-- **Two distant arms.** -/
theorem chance_two_arms_le (hJ : ∀ x, Summable fun y ↦ (J s(x, y) : ℝ)) (hq : 1 ≤ q) {x y : V}
    (hx : x ∈ Λ₁) (hy : y ∈ Λ₂) (h₁ : Λ₁ ⊆ Δ) (h₂ : Λ₂ ⊆ Δ) (hdis : Disjoint Λ₁ Λ₂)
    (hJ₀ : ∀ a ∈ Λ₁, ∀ b ∈ Λ₂, J s(a, b) = 0) :
    chance (wiredBox J q (zero_lt_one.trans_le hq) Δ)
        (fun A ↦ ToOutside x Δ A ∧ ToOutside y Δ A) ≤
      wiredArm J q (zero_lt_one.trans_le hq) x Λ₁ *
        wiredArm J q (zero_lt_one.trans_le hq) y Λ₂ := by
  have hq₀ := zero_lt_one.trans_le hq
  set N := wiredBoxNet Δ
  set W₁ := outBox Λ₁ Δ
  set W₂ := outBox Λ₂ Δ
  have hv := boxAct_nonneg (J := J) (Λ := Δ) (outside_nonneg J Δ)
  let R : Finset (Δ.sym2 ⊕ Δ) := univ.filter fun e ↦ N.src e ∈ W₁ ∧ N.dst e ∈ W₁
  have hR : ∀ e, e ∈ R ↔ N.src e ∈ W₁ ∧ N.dst e ∈ W₁ := fun e ↦ by
    rw [mem_filter]
    exact and_iff_right (mem_univ e)
  have hmono (z : Δ) (W : Set (Option Δ)) : Monotone (N.Joined {some z} W) :=
    fun A B hAB ⟨y, hy, z, hz, hl⟩ ↦ ⟨y, hy, z, hz, linked_mono _ _ hAB hl⟩
  -- An open edge with an end in `Λ₁` has no end in `Λ₂`.
  have hedge : ∀ e, e ∉ R → boxAct J (fun y ↦ ∑' z : {z // z ∉ Δ}, (J s(y, z.val) : ℝ)) Δ e ≠ 0 →
      N.src e ∈ W₂ ∧ N.dst e ∈ W₂ := by
    rintro (e | y) heR hne
    · have hJe : J s(((boxNet Δ).src e).val, ((boxNet Δ).dst e).val) ≠ 0 := by
        change J s((Quot.out e.val).1, (Quot.out e.val).2) ≠ 0
        rw [ends_eq]
        exact fun h₀ ↦ hne (by simp [boxAct, h₀])
      have hmem : ((boxNet Δ).src e).val ∈ Λ₁ ∨ ((boxNet Δ).dst e).val ∈ Λ₁ := by
        by_contra hno
        rw [not_or] at hno
        exact heR ((hR _).mpr ⟨inBox_some_of_not hno.1, inBox_some_of_not hno.2⟩)
      rcases hmem with ha | hb
      · exact ⟨inBox_some_of_not (disjoint_left.mp hdis ha),
          inBox_some_of_not fun hb ↦ hJe (hJ₀ _ ha _ hb)⟩
      · exact ⟨inBox_some_of_not fun ha ↦ hJe (by rw [Sym2.eq_swap]; exact hJ₀ _ hb _ ha),
          inBox_some_of_not (disjoint_left.mp hdis hb)⟩
    · have hy : y.val ∈ Λ₁ := by
        by_contra hno
        exact heR ((hR _).mpr ⟨inBox_some_of_not hno, rfl⟩)
      exact ⟨inBox_some_of_not (disjoint_left.mp hdis hy), rfl⟩
  have hx₀ : (some ⟨x, h₁ hx⟩ : Option Δ) ∉ W₁ := fun h' ↦ by
    rw [show W₁ = {o | inBox Λ₁ o = none} from rfl, Set.mem_ofPred_eq, inBox_some hx] at h'
    exact absurd h' (by simp)
  calc chance (wiredBox J q hq₀ Δ) (fun A ↦ ToOutside x Δ A ∧ ToOutside y Δ A)
      ≤ chance (N.fk (boxAct J _ Δ) hv q hq₀) fun A ↦
          N.Joined {some ⟨x, h₁ hx⟩} W₁ (A \ R) ∧ N.Joined {some ⟨y, h₂ hy⟩} W₂ (A ∩ R) := by
        refine chance_mono_of_mass _ fun A hA ⟨⟨a, ha, hla⟩, b, hb, hlb⟩ ↦ ?_
        obtain rfl : a = ⟨x, h₁ hx⟩ := Subtype.ext ha
        obtain rfl : b = ⟨y, h₂ hy⟩ := Subtype.ext hb
        constructor
        · by_contra hno
          have := N.eq_of_compatible A (σ := fun o ↦ N.Linked (A \ R) (some ⟨x, h₁ hx⟩) o)
            (fun e he ↦ propext ?_) hla
          · exact hno ⟨_, rfl, none, rfl, this.mp rfl⟩
          · by_cases heR : e ∈ R
            · exact iff_of_false (fun h' ↦ hno ⟨_, rfl, _, ((hR e).mp heR).1, h'⟩)
                fun h' ↦ hno ⟨_, rfl, _, ((hR e).mp heR).2, h'⟩
            · have hl := N.edge_linked (A \ R) (mem_sdiff.mpr ⟨he, heR⟩)
              exact ⟨fun h' ↦ h'.trans hl, fun h' ↦ h'.trans (Eq.symm hl)⟩
        · by_contra hno
          have := N.eq_of_compatible A (σ := fun o ↦ N.Linked (A ∩ R) (some ⟨y, h₂ hy⟩) o)
            (fun e he ↦ propext ?_) hlb
          · exact hno ⟨_, rfl, none, rfl, this.mp rfl⟩
          · by_cases heR : e ∈ R
            · have hl := N.edge_linked (A ∩ R) (mem_inter.mpr ⟨he, heR⟩)
              exact ⟨fun h' ↦ h'.trans hl, fun h' ↦ h'.trans (Eq.symm hl)⟩
            · have h₃ := hedge e heR (act_ne_zero N hA he)
              exact iff_of_false (fun h' ↦ hno ⟨_, rfl, _, h₃.1, h'⟩)
                fun h' ↦ hno ⟨_, rfl, _, h₃.2, h'⟩
    _ ≤ chance ((N.wireSet W₁).fk (boxAct J _ Δ) hv q hq₀) (N.Joined {some ⟨x, h₁ hx⟩} W₁) *
          chance (N.fk (boxAct J _ Δ) hv q hq₀) fun A ↦ N.Joined {some ⟨y, h₂ hy⟩} W₂ (A ∩ R) := by
        convert N.chance_and_le_wire hv hq W₁ hR (hmono _ _) (N.Joined {some ⟨y, h₂ hy⟩} W₂)
    _ ≤ _ := by
        rw [chance_wire_arm hJ hq₀ hx h₁]
        refine mul_le_mul_of_nonneg_left ?_ (chance_nonneg _ _)
        rw [← chance_wire_arm hJ hq₀ hy h₂]
        exact (chance_mono _ fun A h' ↦ hmono _ _ inter_subset_left h').trans
          (chance_le_wire hv hq W₂ (hmono _ _))

end StatMech.Network
