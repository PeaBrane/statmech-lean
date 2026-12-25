module

public import StatMech.FK.Separation.Volume
import StatMech.FK.Continuity.Resample
import StatMech.Potts.Cubic.Volume.Compare

/-!
# Wired boxes in larger boxes

An arm to the outside of a large wired box first leaves a smaller box `Λ`, and then it joins a
neighborhood of `Λ` to the outside without the edges at `Λ`. Given the edges that do not touch
`Λ`, the first event is at most as likely as in the wired box `Λ`. So the probability of the arm is
at most a product. This is the inequality (2.3) of Wu and Yang (arXiv:2612.37386).
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.Network

/-- Events are compared only on configurations of positive weight. -/
theorem chance_mono_of_mass {Ω : Type*} [Fintype Ω] (μ : Weight Ω) {P Q : Ω → Prop}
    (h : ∀ ω, μ.mass ω ≠ 0 → P ω → Q ω) : chance μ P ≤ chance μ Q := by
  rw [chance_eq, chance_eq]
  refine div_le_div_of_nonneg_right (sum_le_sum fun ω _ ↦ ?_) μ.pos.le
  by_cases hω : μ.mass ω = 0
  · rw [hω, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg ω)
  by_cases hP : P ω
  · rw [ite_eq_left hP, ite_eq_left (h ω hω hP)]
  · rw [ite_eq_right hP]
    split_ifs <;> norm_num

section Wire
variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E) {v : E → ℝ} {q : ℝ}

omit [Fintype V] in
/-- An edge without activity is closed. -/
theorem act_ne_zero [Fintype V] {hv : ∀ e, 0 ≤ v e} {hq : 0 < q} {A : Finset E}
    (h : (G.fk v hv q hq).mass A ≠ 0) {e : E} (he : e ∈ A) : v e ≠ 0 := fun h₀ ↦
  h (mul_eq_zero_of_left (prod_eq_zero he h₀) _)

/-- Let `P` be an increasing event for the edges that do not have both ends in `W`, and let `Q` be
any event for the other edges. Given `Q`, the probability of `P` is at most its probability when
`W` is wired. -/
theorem chance_and_le_wire (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (W : Set V) {R : Finset E}
    (hR : ∀ e, e ∈ R ↔ G.src e ∈ W ∧ G.dst e ∈ W) {P : Finset E → Prop} (hP : Monotone P)
    (Q : Finset E → Prop) :
    chance (G.fk v hv q (zero_lt_one.trans_le hq)) (fun A ↦ P (A \ R) ∧ Q (A ∩ R)) ≤
      chance ((G.wireSet W).fk v hv q (zero_lt_one.trans_le hq)) P *
        chance (G.fk v hv q (zero_lt_one.trans_le hq)) fun A ↦ Q (A ∩ R) := by
  have hq₀ := zero_lt_one.trans_le hq
  set p := chance ((G.wireSet W).fk v hv q hq₀) P
  -- The conditional law of the edges outside `R`, for given edges `B` in `R`.
  have key : ∀ B ⊆ R, ∑ S ∈ Rᶜ.powerset, bondMass v S * q ^ G.count (B ∪ S) *
      (if P S then 1 else 0) ≤ p * ∑ S ∈ Rᶜ.powerset, bondMass v S * q ^ G.count (B ∪ S) := by
    intro B hB
    have hb : ∀ S, 0 ≤ bondMass v S * q ^ G.count (B ∪ S) := fun S ↦
      mul_nonneg (bondMass_nonneg hv S) (pow_nonneg hq₀.le _)
    let ν : Weight (Finset E) :=
      { mass := fun S ↦ if S ⊆ Rᶜ then bondMass v S * q ^ G.count (B ∪ S) else 0
        nonneg := fun S ↦ by
          split_ifs
          exacts [hb S, le_rfl]
        pos := sum_pos' (fun S _ ↦ by
          split_ifs
          exacts [hb S, le_rfl]) ⟨∅, mem_univ _, by
            rw [ite_eq_left (empty_subset _), bondMass, prod_empty, one_mul]
            exact pow_pos hq₀ _⟩ }
    have hν : chance ν P ≤ p := by
      refine Weight.expect_holley _ _ (fun S S' ↦ ?_) (monotone_indicator hP)
      change (if S ⊆ Rᶜ then bondMass v S * q ^ G.count (B ∪ S) else 0) *
          (bondMass v S' * q ^ (G.wireSet W).count S') ≤
        (if S ∩ S' ⊆ Rᶜ then bondMass v (S ∩ S') * q ^ G.count (B ∪ S ∩ S') else 0) *
          (bondMass v (S ∪ S') * q ^ (G.wireSet W).count (S ∪ S'))
      by_cases hS : S ⊆ Rᶜ
      swap
      · rw [ite_eq_right hS, zero_mul]
        refine mul_nonneg ?_ (mul_nonneg (bondMass_nonneg hv _) (pow_nonneg hq₀.le _))
        split_ifs
        exacts [hb _, le_rfl]
      rw [ite_eq_left hS, ite_eq_left (inter_subset_left.trans hS)]
      have hc := Cubic.Volume.count_hom G (G.wireSet W)
        (fun x ↦ if h : x ∈ W then none else some ⟨x, h⟩) (A := B ∪ S) (B := S')
        (C := B ∪ S ∩ S') (D := S ∪ S') (fun e he ↦ ?_)
        fun e he ↦ (mem_union.mp he).elim (fun h ↦ .inr ⟨e, mem_union_right _ h, rfl, rfl⟩) .inl
      swap
      · rcases mem_union.mp he with he | he
        · refine ⟨mem_union_left _ he, ?_⟩
          obtain ⟨h₁, h₂⟩ := (hR e).mp (hB he)
          rw [dite_eq_left h₁, dite_eq_left h₂]
          exact rfl
        · exact ⟨mem_union_right _ (mem_inter.mp he).1,
            (G.wireSet W).edge_linked S' (mem_inter.mp he).2⟩
      have hb : bondMass v (S ∩ S') * bondMass v (S ∪ S') = bondMass v S * bondMass v S' := by
        rw [mul_comm]
        exact prod_union_inter
      calc _ = bondMass v S * bondMass v S' *
            q ^ (G.count (B ∪ S) + (G.wireSet W).count S') := by
            rw [pow_add]
            ring
        _ ≤ bondMass v S * bondMass v S' *
            q ^ (G.count (B ∪ S ∩ S') + (G.wireSet W).count (S ∪ S')) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hc)
              (mul_nonneg (bondMass_nonneg hv _) (bondMass_nonneg hv _))
        _ = _ := by
            rw [← hb, pow_add]
            ring
    have hsum : ∀ f : Finset E → ℝ, ∑ S, ν.mass S * f S =
        ∑ S ∈ Rᶜ.powerset, bondMass v S * q ^ G.count (B ∪ S) * f S := by
      intro f
      have : (Rᶜ.powerset : Finset (Finset E)) = univ.filter (· ⊆ Rᶜ) := by
        ext S
        simp
      rw [this, sum_filter]
      refine sum_congr rfl fun S _ ↦ ?_
      change (if S ⊆ Rᶜ then _ else 0) * f S = _
      split_ifs
      · rfl
      · rw [zero_mul]
    have h₁ := hsum fun S ↦ if P S then 1 else 0
    have h₂ := hsum fun _ ↦ 1
    simp only [mul_one] at h₂
    rw [chance_eq, div_le_iff₀ ν.pos, h₁, h₂] at hν
    exact hν
  rw [chance_eq (G.fk v hv q hq₀), chance_eq (G.fk v hv q hq₀), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (G.fk v hv q hq₀).pos.le
  suffices h : ∑ A, G.fkMass v q A * (if P (A \ R) ∧ Q (A ∩ R) then 1 else 0) ≤
      p * ∑ A, G.fkMass v q A * (if Q (A ∩ R) then 1 else 0) by convert h <;> rfl
  rw [sum_univ_split Rᶜ, sum_univ_split Rᶜ, compl_compl, mul_sum]
  refine sum_le_sum fun B hB ↦ ?_
  have hB := mem_powerset.mp hB
  have hsplit : ∀ S ∈ Rᶜ.powerset, (B ∪ S) \ R = S ∧ (B ∪ S) ∩ R = B ∧
      G.fkMass v q (B ∪ S) = bondMass v B * (bondMass v S * q ^ G.count (B ∪ S)) := by
    intro S hS
    have hS : ∀ e ∈ S, e ∉ R := fun e he ↦ mem_compl.mp (mem_powerset.mp hS he)
    refine ⟨?_, ?_, ?_⟩
    · ext e
      have h₁ : e ∈ B → e ∈ R := fun h ↦ hB h
      have h₂ := hS e
      simp only [mem_sdiff, mem_union]
      tauto
    · ext e
      have h₁ : e ∈ B → e ∈ R := fun h ↦ hB h
      have h₂ := hS e
      simp only [mem_inter, mem_union]
      tauto
    · rw [fkMass, bondMass, prod_union (Finset.disjoint_left.mpr fun e he he' ↦ hS e he' (hB he)),
        mul_assoc]
      rfl
  have hl : ∀ S ∈ Rᶜ.powerset, G.fkMass v q (B ∪ S) *
      (if P ((B ∪ S) \ R) ∧ Q ((B ∪ S) ∩ R) then 1 else 0) =
        bondMass v B * (if Q B then 1 else 0) *
          (bondMass v S * q ^ G.count (B ∪ S) * (if P S then 1 else 0)) := by
    intro S hS
    obtain ⟨h₁, h₂, h₃⟩ := hsplit S hS
    rw [h₁, h₂, h₃]
    by_cases hP : P S <;> by_cases hQ : Q B <;> simp [hP, hQ]
  have hr : ∀ S ∈ Rᶜ.powerset, G.fkMass v q (B ∪ S) * (if Q ((B ∪ S) ∩ R) then 1 else 0) =
      bondMass v B * (if Q B then 1 else 0) * (bondMass v S * q ^ G.count (B ∪ S)) := by
    intro S hS
    obtain ⟨-, h₂, h₃⟩ := hsplit S hS
    rw [h₂, h₃]
    ring
  rw [sum_congr rfl hl, sum_congr rfl hr, ← mul_sum, ← mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (key B hB) (mul_nonneg (bondMass_nonneg hv B) ?_)
  split_ifs <;> norm_num

/-- Lemma 2.1 of Wu and Yang, for the law with activities. -/
theorem fk_apart_le (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (hq₂ : q < 2) (S T : Set V) :
    chance (G.fk v hv q (zero_lt_one.trans_le hq)) (fun A ↦ ¬ G.Joined S T A) ≤
      chance ((G.wireSet T).fk v hv q (zero_lt_one.trans_le hq)) (fun A ↦ ¬ G.Joined S T A) ^
        (((2 - q) / 500) ^ 2) := by
  have hp : ∀ e, v e / (1 + v e) ∈ Set.Icc (0 : ℝ) 1 := fun e ↦
    ⟨div_nonneg (hv e) (by linarith [hv e]), (div_le_one (by linarith [hv e])).mpr
      (by linarith)⟩
  rw [← rc_chance_eq_fk _ hv _ hp, ← rc_chance_eq_fk _ hv _ hp]
  exact G.rc_apart_le hp hq hq₂ S T

end Wire

variable {V : Type*} {J : Sym2 V → ℝ≥0} {q : ℝ} {Λ Δ : Finset V}

/-- The couplings of a vertex to all vertices outside `Λ`. -/
theorem outside_nonneg (J : Sym2 V → ℝ≥0) (Λ : Finset V) (y : V) :
    0 ≤ ∑' z : {z // z ∉ Λ}, (J s(y, z.val) : ℝ) := tsum_nonneg fun _ ↦ NNReal.coe_nonneg _

/-- **From a box to a larger one** (the inequality (2.3) of Wu and Yang). Let `Λ'` contain `Λ` and
all neighbors of `Λ`. If `x ∈ Λ` is joined to the outside of `Δ`, then `x` is joined to the outside
of `Λ`, and `Λ'` is joined to the outside of `Δ`. In the wired law the probability is at most the
product of the two probabilities. -/
theorem wiredArm_le_mul (hJ : ∀ x, Summable fun y ↦ (J s(x, y) : ℝ)) (hq : 1 ≤ q) {x : V}
    {Λ Λ' Δ : Finset V} (hx : x ∈ Λ) (hΛ : Λ ⊆ Λ') (hΔ : Λ' ⊆ Δ)
    (hnb : ∀ y ∈ Λ, ∀ z, 0 < J s(y, z) → z ∈ Λ') :
    wiredArm J q (zero_lt_one.trans_le hq) x Δ ≤
      wiredArm J q (zero_lt_one.trans_le hq) x Λ *
        chance (wiredBox J q (zero_lt_one.trans_le hq) Δ) fun A ↦
          ∃ y : Δ, y.val ∈ Λ' ∧ (wiredBoxNet Δ).Linked A (some y) none := by
  have hq₀ := zero_lt_one.trans_le hq
  have h : Λ ⊆ Δ := hΛ.trans hΔ
  set N := wiredBoxNet Δ
  set W := outBox Λ Δ
  have hv := boxAct_nonneg (J := J) (Λ := Δ) (outside_nonneg J Δ)
  let R : Finset (Δ.sym2 ⊕ Δ) := univ.filter fun e ↦ N.src e ∈ W ∧ N.dst e ∈ W
  have hR : ∀ e, e ∈ R ↔ N.src e ∈ W ∧ N.dst e ∈ W := fun e ↦ by
    rw [mem_filter]
    exact and_iff_right (mem_univ e)
  have hP : Monotone (N.Joined {some ⟨x, h hx⟩} W) :=
    fun A B hAB ⟨y, hy, z, hz, hl⟩ ↦ ⟨y, hy, z, hz, linked_mono _ _ hAB hl⟩
  let Q : Finset (Δ.sym2 ⊕ Δ) → Prop := fun A ↦ ∃ y : Δ, y.val ∈ Λ' ∧ N.Linked A (some y) none
  have h₁ := chance_wire_box (J := J) hx h (outside_nonneg J Δ) hq₀
  simp only [tsum_split hJ h] at h₁
  -- An open edge that touches `Λ` has both ends in `Λ'`.
  have hedge : ∀ e, e ∉ R → boxAct J (fun y ↦ ∑' z : {z // z ∉ Δ}, (J s(y, z.val) : ℝ)) Δ e ≠ 0 →
      (∃ y : Δ, y.val ∈ Λ' ∧ N.src e = some y) ∧ ∃ y : Δ, y.val ∈ Λ' ∧ N.dst e = some y := by
    rintro (e | y) heR hne
    · have hJe : 0 < J s(((boxNet Δ).src e).val, ((boxNet Δ).dst e).val) := by
        change 0 < J s((Quot.out e.val).1, (Quot.out e.val).2)
        rw [ends_eq]
        exact pos_of_ne_zero fun h₀ ↦ hne (by simp [boxAct, h₀])
      have hmem : ((boxNet Δ).src e).val ∈ Λ ∨ ((boxNet Δ).dst e).val ∈ Λ := by
        by_contra hno
        rw [not_or] at hno
        exact heR ((hR _).mpr ⟨inBox_some_of_not hno.1, inBox_some_of_not hno.2⟩)
      have hswap : 0 < J s(((boxNet Δ).dst e).val, ((boxNet Δ).src e).val) := by
        rw [Sym2.eq_swap]
        exact hJe
      rcases hmem with ha | hb
      · exact ⟨⟨_, hΛ ha, rfl⟩, _, hnb _ ha _ hJe, rfl⟩
      · exact ⟨⟨_, hnb _ hb _ hswap, rfl⟩, _, hΛ hb, rfl⟩
    · have hy : y.val ∈ Λ := by
        by_contra hno
        exact heR ((hR _).mpr ⟨inBox_some_of_not hno, rfl⟩)
      refine absurd ?_ hne
      have h₀ : ∑' z : {z // z ∉ Δ}, (J s(y.val, z.val) : ℝ) = 0 := by
        rw [tsum_congr fun z : {z // z ∉ Δ} ↦ ?_, tsum_zero]
        rw [NNReal.coe_eq_zero]
        by_contra hz
        exact z.property (hΔ (hnb _ hy _ (pos_of_ne_zero hz)))
      change Real.exp (∑' z : {z // z ∉ Δ}, (J s(y.val, z.val) : ℝ)) - 1 = 0
      rw [h₀, Real.exp_zero, sub_self]
  calc wiredArm J q hq₀ x Δ
      ≤ chance (N.fk (boxAct J _ Δ) hv q hq₀)
          fun A ↦ N.Joined {some ⟨x, h hx⟩} W (A \ R) ∧ Q (A ∩ R) := by
        refine chance_mono_of_mass _ fun A hA ⟨y, hy, hl⟩ ↦ ?_
        obtain rfl : y = ⟨x, h hx⟩ := Subtype.ext hy
        constructor
        · by_contra hno
          have := N.eq_of_compatible A (σ := fun o ↦ N.Linked (A \ R) (some ⟨x, h hx⟩) o)
            (fun e he ↦ propext ?_) hl
          · exact hno ⟨_, rfl, none, rfl, this.mp rfl⟩
          · by_cases heR : e ∈ R
            · exact iff_of_false (fun h' ↦ hno ⟨_, rfl, _, ((hR e).mp heR).1, h'⟩)
                fun h' ↦ hno ⟨_, rfl, _, ((hR e).mp heR).2, h'⟩
            · have hl := N.edge_linked (A \ R) (mem_sdiff.mpr ⟨he, heR⟩)
              exact ⟨fun h' ↦ h'.trans hl, fun h' ↦ h'.trans (Eq.symm hl)⟩
        · by_contra hno
          have := N.eq_of_compatible A (σ := fun o ↦ N.Linked (A ∩ R) o none)
            (fun e he ↦ propext ?_) hl
          · exact hno ⟨_, hΛ hx, this.mpr rfl⟩
          · by_cases heR : e ∈ R
            · have hl := N.edge_linked (A ∩ R) (mem_inter.mpr ⟨he, heR⟩)
              exact ⟨fun h' ↦ (Eq.symm hl).trans h', fun h' ↦ hl.trans h'⟩
            · obtain ⟨⟨a, ha, hsa⟩, b, hb, hdb⟩ := hedge e heR (act_ne_zero N hA he)
              rw [hsa, hdb]
              exact iff_of_false (fun h' ↦ hno ⟨a, ha, h'⟩) fun h' ↦ hno ⟨b, hb, h'⟩
    _ ≤ chance ((N.wireSet W).fk (boxAct J _ Δ) hv q hq₀) (N.Joined {some ⟨x, h hx⟩} W) *
          chance (N.fk (boxAct J _ Δ) hv q hq₀) fun A ↦ Q (A ∩ R) := by
        convert N.chance_and_le_wire hv hq W hR hP Q
    _ ≤ _ := by
        rw [h₁]
        exact mul_le_mul_of_nonneg_left (chance_mono _ fun A ⟨y, hy, hl⟩ ↦
          ⟨y, hy, N.linked_mono _ inter_subset_left hl⟩) (chance_nonneg _ _)

/-! ## Free and wired boxes -/

theorem boxAct_mono {w w' : V → ℝ} (h : ∀ y ∈ Λ, w y ≤ w' y) : boxAct J w Λ ≤ boxAct J w' Λ := by
  rintro (e | y)
  · exact le_rfl
  · exact sub_le_sub_right (Real.exp_le_exp.mpr (h y.val y.property)) 1

/-- An arm in a free box is at most as likely as in a smaller wired box. -/
theorem freeArm_le_wiredArm (hJ : ∀ x, Summable fun y ↦ (J s(x, y) : ℝ)) (hq : 1 ≤ q) {x : V}
    (hx : x ∈ Λ) (h : Λ ⊆ Δ) : freeArm J q (zero_lt_one.trans_le hq) x Λ Δ ≤
      wiredArm J q (zero_lt_one.trans_le hq) x Λ := by
  have hq₀ := zero_lt_one.trans_le hq
  have h₀ : ∀ y : V, (0 : ℝ) ≤ (fun _ ↦ 0 : V → ℝ) y := fun _ ↦ le_rfl
  have hP : Monotone ((wiredBoxNet Δ).Joined {some ⟨x, h hx⟩} (outBox Λ Δ)) :=
    fun A B hAB ⟨y, hy, z, hz, hl⟩ ↦ ⟨y, hy, z, hz, linked_mono _ _ hAB hl⟩
  have hL := lumps_free Δ
  have h₁ := hL.chance_eq (fun e ↦ sub_nonneg.mpr (Real.one_le_exp (J e.val).coe_nonneg)) hq₀
    ((wiredBoxNet Δ).Joined {some ⟨x, h hx⟩} (outBox Λ Δ))
  simp only [lumpAct_free] at h₁
  calc freeArm J q hq₀ x Λ Δ
      ≤ chance ((wiredBoxNet Δ).fk (boxAct J (fun _ ↦ 0) Δ) (boxAct_nonneg h₀) q hq₀)
          ((wiredBoxNet Δ).Joined {some ⟨x, h hx⟩} (outBox Λ Δ)) := by
        rw [← h₁]
        exact chance_mono _ fun A ⟨y, z, hy, hz, hl⟩ ↦ ⟨some y, congrArg some (Subtype.ext hy),
          some z, inBox_some_of_not hz, hL.linked_of hl⟩
    _ ≤ _ := chance_le_wire (boxAct_nonneg h₀) hq (outBox Λ Δ) hP
    _ = _ := chance_wire_box hx h h₀ hq₀
    _ ≤ _ := by
        refine chance_fk_mono _ (boxAct_nonneg (outside_nonneg J Λ)) (boxAct_mono fun y _ ↦ ?_)
          hq fun A B hAB ⟨y, hy, hl⟩ ↦ ⟨y, hy, linked_mono _ _ hAB hl⟩
        rw [← tsum_split hJ h]
        linarith [outside_nonneg J Δ y]

/-- The free probability of an infinite cluster is at most the wired one. -/
theorem freeTheta_le_wiredTheta (hJ : ∀ x, Summable fun y ↦ (J s(x, y) : ℝ)) (hq : 1 ≤ q) (x : V) :
    freeTheta J q (zero_lt_one.trans_le hq) x ≤ wiredTheta J q (zero_lt_one.trans_le hq) x := by
  have hq₀ := zero_lt_one.trans_le hq
  have : Nonempty {Λ : Finset V // x ∈ Λ} := ⟨⟨{x}, mem_singleton_self x⟩⟩
  refine ciInf_mono ⟨0, Set.forall_mem_range.mpr fun Λ ↦
    Real.iSup_nonneg fun Δ ↦ chance_nonneg _ _⟩ fun Λ ↦ ?_
  have : Nonempty {Δ : Finset V // Λ.val ⊆ Δ} := ⟨⟨Λ.val, Subset.rfl⟩⟩
  exact ciSup_le fun Δ ↦ freeArm_le_wiredArm hJ hq Λ.property Δ.property

/-- Let the free box `Δ` contain all neighbors of `Λ`. After the outside of `Λ` is wired, the arms
from `K` have the same probability as in the wired box `Λ`. -/
theorem chance_wire_free (hq₀ : 0 < q) (h : Λ ⊆ Δ) (hnb : ∀ y ∈ Λ, ∀ z, 0 < J s(y, z) → z ∈ Δ)
    {K : Set V} (hK : K ⊆ Λ) :
    chance (((wiredBoxNet Δ).wireSet (outBox Λ Δ)).fk (boxAct J (fun _ ↦ 0) Δ)
      (boxAct_nonneg fun _ ↦ le_rfl) q hq₀) ((wiredBoxNet Δ).Joined
        {o | ∃ y : Δ, y.val ∈ K ∧ o = some y} (outBox Λ Δ)) =
      chance (wiredBox J q hq₀ Λ) fun A ↦
        ∃ y : Λ, y.val ∈ K ∧ (wiredBoxNet Λ).Linked A (some y) none := by
  have h₀ : ∀ y : V, (0 : ℝ) ≤ (fun _ ↦ 0 : V → ℝ) y := fun _ ↦ le_rfl
  have h₂ := (lumps_wired Λ Δ).chance_eq (boxAct_nonneg (J := J) h₀) hq₀ fun A ↦
    ∃ y : Λ, y.val ∈ K ∧ (wiredBoxNet Λ).Linked A (some y) none
  have hact : boxAct J (fun y ↦ 0 + ∑ z ∈ Δ \ Λ, (J s(y, z) : ℝ)) Λ =
      boxAct J (fun y ↦ ∑' z : {z // z ∉ Λ}, (J s(y, z.val) : ℝ)) Λ := by
    have hw : ∀ y ∈ Λ, 0 + ∑ z ∈ Δ \ Λ, (J s(y, z) : ℝ) =
        ∑' z : {z // z ∉ Λ}, (J s(y, z.val) : ℝ) := by
      intro y hy
      rw [zero_add]
      symm
      have hz : ∀ z ∉ Δ, (J s(y, z) : ℝ) = 0 := fun z hz ↦ by
        rw [NNReal.coe_eq_zero]
        by_contra hne
        exact hz (hnb y hy z (pos_of_ne_zero hne))
      rw [tsum_eq_sum (s := (Δ \ Λ).subtype (· ∉ Λ)) fun z hz' ↦ hz _ fun hzΔ ↦
        hz' (mem_subtype.mpr (mem_sdiff.mpr ⟨hzΔ, z.property⟩))]
      exact sum_subtype_of_mem (fun z ↦ (J s(y, z) : ℝ)) fun z hz ↦ (mem_sdiff.mp hz).2
    exact le_antisymm (boxAct_mono fun y hy ↦ (hw y hy).le) (boxAct_mono fun y hy ↦ (hw y hy).ge)
  simp only [lumpAct_wired h, hact] at h₂
  refine Eq.trans (congrArg _ (funext fun A ↦ propext ?_)) h₂
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hz⟩
    obtain ⟨a, ha, hl⟩ := (toOutside_lump (hK hy) h A).mpr ⟨_, rfl, hz⟩
    exact ⟨a, ha ▸ hy, hl⟩
  · rintro ⟨y, hy, hl⟩
    obtain ⟨_, rfl, hz⟩ := (toOutside_lump y.property h A).mp ⟨y, rfl, hl⟩
    exact ⟨_, ⟨⟨y.val, h y.property⟩, hy, rfl⟩, hz⟩

/-- An arm from a set in a free box is at most as likely as in a smaller wired box. -/
theorem free_le_wired (hq : 1 ≤ q) (h : Λ ⊆ Δ) (hnb : ∀ y ∈ Λ, ∀ z, 0 < J s(y, z) → z ∈ Δ)
    {K : Set V} (hK : K ⊆ Λ) :
    chance (freeBox J q (zero_lt_one.trans_le hq) Δ)
        (fun A ↦ ∃ y z : Δ, y.val ∈ K ∧ z.val ∉ Λ ∧ (boxNet Δ).Linked A y z) ≤
      chance (wiredBox J q (zero_lt_one.trans_le hq) Λ) fun A ↦
        ∃ y : Λ, y.val ∈ K ∧ (wiredBoxNet Λ).Linked A (some y) none := by
  have hq₀ := zero_lt_one.trans_le hq
  have h₀ : ∀ y : V, (0 : ℝ) ≤ (fun _ ↦ 0 : V → ℝ) y := fun _ ↦ le_rfl
  let S : Set (Option Δ) := {o | ∃ y : Δ, y.val ∈ K ∧ o = some y}
  have hP : Monotone ((wiredBoxNet Δ).Joined S (outBox Λ Δ)) :=
    fun A B hAB ⟨y, hy, z, hz, hl⟩ ↦ ⟨y, hy, z, hz, linked_mono _ _ hAB hl⟩
  have hL := lumps_free Δ
  have h₁ := hL.chance_eq (fun e ↦ sub_nonneg.mpr (Real.one_le_exp (J e.val).coe_nonneg)) hq₀
    ((wiredBoxNet Δ).Joined S (outBox Λ Δ))
  simp only [lumpAct_free] at h₁
  rw [← chance_wire_free hq₀ h hnb hK]
  refine le_trans ?_ (chance_le_wire (boxAct_nonneg h₀) hq (outBox Λ Δ) hP)
  rw [← h₁]
  exact chance_mono _ fun A ⟨y, z, hy, hz, hl⟩ ↦
    ⟨some y, ⟨y, hy, rfl⟩, some z, inBox_some_of_not hz, hL.linked_of hl⟩

/-- Lemma 2.1 of Wu and Yang for a box: a wired box `Λ` inside a free box `Δ` that contains all
neighbors of `Λ`, and arms that start in a set `K`. -/
theorem free_apart_le (hq : 1 ≤ q) (hq₂ : q < 2) (h : Λ ⊆ Δ)
    (hnb : ∀ y ∈ Λ, ∀ z, 0 < J s(y, z) → z ∈ Δ) (K : Set V) (hK : K ⊆ Λ) :
    1 - chance (freeBox J q (zero_lt_one.trans_le hq) Δ)
        (fun A ↦ ∃ y z : Δ, y.val ∈ K ∧ z.val ∉ Λ ∧ (boxNet Δ).Linked A y z) ≤
      (1 - chance (wiredBox J q (zero_lt_one.trans_le hq) Λ) fun A ↦
        ∃ y : Λ, y.val ∈ K ∧ (wiredBoxNet Λ).Linked A (some y) none) ^
          (((2 - q) / 500) ^ 2) := by
  have hq₀ := zero_lt_one.trans_le hq
  have h₀ : ∀ y : V, (0 : ℝ) ≤ (fun _ ↦ 0 : V → ℝ) y := fun _ ↦ le_rfl
  set N := wiredBoxNet Δ
  set W := outBox Λ Δ
  let S : Set (Option Δ) := {o | ∃ y : Δ, y.val ∈ K ∧ o = some y}
  have hL := lumps_free Δ
  have h₁ := hL.chance_eq (fun e ↦ sub_nonneg.mpr (Real.one_le_exp (J e.val).coe_nonneg)) hq₀
    (N.Joined S W)
  simp only [lumpAct_free] at h₁
  have hfree : chance (N.fk (boxAct J (fun _ ↦ 0) Δ) (boxAct_nonneg h₀) q hq₀) (N.Joined S W) ≤
      chance (freeBox J q hq₀ Δ)
        fun A ↦ ∃ y z : Δ, y.val ∈ K ∧ z.val ∉ Λ ∧ (boxNet Δ).Linked A y z := by
    rw [← h₁]
    refine chance_mono _ fun A ⟨_, ⟨y, hy, rfl⟩, z, hz, hl⟩ ↦ ?_
    rcases z with _ | z
    · have := N.eq_of_compatible _ (σ := Option.isSome) (fun e he ↦ ?_) hl
      · exact absurd this (by simp)
      · obtain ⟨f, -, hf⟩ := mem_lump.mp he
        obtain rfl := Option.some.inj hf
        rfl
    · refine ⟨y, z, hy, fun hzΛ ↦ ?_, hL.linked_iff.mp hl⟩
      have hz : inBox Λ (some z) = none := hz
      rw [inBox_some hzΛ] at hz
      exact absurd hz (by simp)
  have hwire := chance_wire_free (J := J) hq₀ h hnb hK
  have key := N.fk_apart_le (boxAct_nonneg (J := J) h₀) hq hq₂ S W
  rw [chance_not, chance_not, hwire] at key
  linarith

end StatMech.Network
