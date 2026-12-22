module

public import StatMech.Percolation.CriticalDensity.LowerBridges

/-!
# From one scale to a larger one

For a fixed set `S` of blocks, the event that `S` is the set of unbridged blocks does not depend on
the short pairs that touch the blocks of `S`, because on this event all long open pairs are far from
these blocks. So, given this event, the blocks of `S` are crossed independently. This bounds the
probability that a block is not crossed at scale `C n` from below by the same bound at scale `n`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
namespace StatMech.Excess.Lower

variable {K : ℕ → ℝ≥0} {ω ω' : Conf} {c : ℤ} {n m L R : ℕ} {S : Finset ℕ}

/-! ### The set of unbridged blocks -/

/-- The indices `i < m` of the unbridged blocks among those around `9 n i`. -/
def freeBlocks (n L R m : ℕ) (ω : Conf) : Finset ℕ :=
  (range m).filter fun i ↦ ω ∈ Unbridged n L R (9 * n * i)

/-- The short pairs that touch a block of `S`. -/
def touching (n : ℕ) (S : Finset ℕ) : Set (Sym2 ℤ) := {e | ∃ i ∈ S, e ∈ blockPairs n (9 * n * i)}

theorem natAbs_le_gap {e : Sym2 ℤ} {a b : ℤ} (ha : a ∈ e) (hb : b ∈ e) :
    (a - b).natAbs ≤ gap e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [gap_mk]
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl <;> omega

theorem gap_le_of_touching {e : Sym2 ℤ} (h : e ∈ touching n S) : gap e ≤ n :=
  h.elim fun _ h ↦ h.2.1

/-- Bridges stay bridges when short pairs change at blocks without long open pairs near them. -/
theorem bridge_of_agree (hR : R < n) (hS : ∀ i ∈ S, ω ∈ Quiet n L (5 * n) (9 * n * i))
    (h : ∀ e ∉ touching n S, ω' e = ω e) {u v : ℤ} (huv : n < (u - v).natAbs)
    (hω : ω ∈ Bridge L R u v) : ω' ∈ Bridge L R u v := by
  obtain ⟨⟨hL, ho⟩, hu, hv⟩ := hω
  have far {w w' : ℤ} (ho : ω s(w, w') = true) (h₁ : n < (w - w').natAbs)
      (h₂ : (w - w').natAbs ≤ L) {e : Sym2 ℤ} {F : Set (Sym2 ℤ)} (he : e ∈ ballPairs R F w) :
      e ∉ touching n S := by
    rintro ⟨i, hi, hgap, z, hz, hb⟩
    obtain ⟨-, a, ha, haw⟩ := he
    have h₃ := natAbs_le_gap ha hz
    unfold Block at hb
    have := quiet_apply (hS i hi) (u := w) (v := w') (by push_cast; omega) (by push_cast; omega) h₁
      (by omega)
    simp [this] at ho
  refine ⟨⟨hL, ?_⟩, esc_of_agree (fun e he ho' ↦ ⟨he.1, ?_⟩) hu,
    esc_of_agree (fun e he ho' ↦ ⟨he.1, ?_⟩) hv⟩
  · rw [h s(u, v) fun h ↦ huv.not_ge (gap_le_of_touching h), ho]
  · rw [h _ (far ho huv hL he), ho']
  · rw [h _ (far (w := v) (w' := u) (by rwa [Sym2.eq_swap]) (by omega) (by omega) he), ho']

theorem quiet_of_agree {r : ℕ} (h : ∀ e ∉ touching n S, ω' e = ω e) (hω : ω ∈ Quiet n L r c) :
    ω' ∈ Quiet n L r c := by
  refine Set.mem_iInter.mpr fun i ↦ ?_
  have := Set.mem_iInter.mp hω i
  simp only [Set.mem_ofPred_eq] at this ⊢
  rw [h _ fun h ↦ ?_, this]
  have := gap_le_of_touching h
  rw [gap_mk] at this
  split_ifs at this <;> omega

theorem unbridged_of_agree (hR : R < n) (hS : ∀ i ∈ S, ω ∈ Quiet n L (5 * n) (9 * n * i))
    (h : ∀ e ∉ touching n S, ω' e = ω e) (hω : ω ∈ Unbridged n L R c) :
    ω' ∈ Unbridged n L R c := by
  refine ⟨Set.mem_iInter.mpr fun i hi ↦ Set.mem_iInter.mp hω.1 i ?_, quiet_of_agree h hω.2⟩
  exact bridge_of_agree hR (fun i hi ↦ quiet_of_agree h (hS i hi)) (fun e he ↦ (h e he).symm)
    (by omega) hi

/-- That `S` is the set of unbridged blocks does not depend on the short pairs at these blocks. -/
theorem det_freeBlocks (hR : R < n) (L m : ℕ) (S : Finset ℕ) :
    Det (touching n S)ᶜ {ω | freeBlocks n L R m ω = S} := by
  have key {ω ω' : Conf} (h : ∀ e ∉ touching n S, ω' e = ω e) (hω : freeBlocks n L R m ω = S) :
      freeBlocks n L R m ω' = S := by
    have hS (i : ℕ) (hi : i ∈ S) : ω ∈ Quiet n L (5 * n) (9 * n * i) :=
      (mem_filter.mp (hω ▸ hi : i ∈ freeBlocks n L R m ω)).2.2
    refine Eq.trans (filter_congr fun i _ ↦ ⟨fun h' ↦ ?_, unbridged_of_agree hR hS h⟩) hω
    exact unbridged_of_agree hR (fun i hi ↦ quiet_of_agree h (hS i hi))
      (fun e he ↦ (h e he).symm) h'
  exact fun ω ω' h ↦ ⟨key fun e he ↦ (h e he).symm, key h⟩

theorem finite_freeBlocks (n L R m : ℕ) (S : Finset ℕ) :
    ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ)) {ω | freeBlocks n L R m ω = S} := by
  choose J hJ using fun i : ℕ ↦ finite_unbridged n L R (9 * n * i)
  refine ⟨(range m).biUnion J, fun ω ω' h ↦ ?_⟩
  have : freeBlocks n L R m ω' = freeBlocks n L R m ω := filter_congr fun i hi ↦
    hJ i ω ω' fun e he ↦ h e (Finset.coe_subset.mpr (subset_biUnion_of_mem J hi) he)
  simp only [Set.mem_ofPred_eq, this]

/-! ### Independent crossings -/

theorem disjoint_blockPairs {i j : ℕ} (hij : i ≠ j) :
    Disjoint (blockPairs n (9 * n * i)) (blockPairs n (9 * n * j)) := by
  have key {i j : ℕ} (hij : i < j) (e : Sym2 ℤ) (h₁ : e ∈ blockPairs n (9 * n * i))
      (h₂ : e ∈ blockPairs n (9 * n * j)) : False := by
    obtain ⟨hg, z, hz, hb⟩ := h₁
    obtain ⟨-, w, hw, hb'⟩ := h₂
    have h := natAbs_le_gap hz hw
    have hc : (9 * n * i : ℤ) + 9 * n ≤ 9 * n * j := by
      have : (i : ℤ) + 1 ≤ j := by exact_mod_cast hij
      nlinarith
    unfold Block at hb hb'
    omega
  refine Set.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
  rcases lt_or_gt_of_ne hij with h | h
  exacts [key h e h₁ h₂, key h e h₂ h₁]

/-- On the event that `S` is the set of unbridged blocks, these blocks are crossed independently. -/
theorem real_freeBlocks_inter (hR : R < n) (L m : ℕ) (S : Finset ℕ) :
    (lawZ K).real ({ω | freeBlocks n L R m ω = S} ∩ {ω | ∀ i ∈ S, ω ∈ Crossed n (9 * n * i)}) =
      (lawZ K).real {ω | freeBlocks n L R m ω = S} * (lawZ K).real (Crossed n 0) ^ S.card := by
  suffices h : ∀ T ⊆ S, (lawZ K).real ({ω | freeBlocks n L R m ω = S} ∩
      {ω | ∀ i ∈ T, ω ∈ Crossed n (9 * n * i)}) =
      (lawZ K).real {ω | freeBlocks n L R m ω = S} * (lawZ K).real (Crossed n 0) ^ T.card from
    h S subset_rfl
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    intro hT
    have hT' : T ⊆ S := (subset_insert i T).trans hT
    have hm (j : ℕ) := measurableSet_of_finite (finite_crossed n (9 * n * j))
    have hmT : MeasurableSet {ω : Conf | ∀ j ∈ T, ω ∈ Crossed n (9 * n * j)} := by
      have : {ω : Conf | ∀ j ∈ T, ω ∈ Crossed n (9 * n * j)} =
          ⋂ j ∈ T, Crossed n (9 * n * j) := by ext; simp
      rw [this]
      exact .biInter T.countable_toSet fun j _ ↦ hm j
    have hd : Det (blockPairs n (9 * n * i))ᶜ ({ω | freeBlocks n L R m ω = S} ∩
        {ω | ∀ j ∈ T, ω ∈ Crossed n (9 * n * j)}) := by
      have hsub : blockPairs n (9 * n * i) ⊆ touching n S := fun e he ↦
        show ∃ j ∈ S, _ from ⟨i, hT (mem_insert_self i T), he⟩
      refine .inter ((det_freeBlocks hR L m S).mono (Set.compl_subset_compl.mpr hsub))
        fun ω ω' h ↦ forall₂_congr fun j hj ↦ ?_
      refine (det_crossed n _).mono ?_ ω ω' h
      exact Set.subset_compl_iff_disjoint_right.mpr
        (disjoint_blockPairs (ne_of_mem_of_not_mem hj hi))
    have hset : {ω | freeBlocks n L R m ω = S} ∩
        {ω | ∀ j ∈ insert i T, ω ∈ Crossed n (9 * n * j)} =
        ({ω | freeBlocks n L R m ω = S} ∩ {ω | ∀ j ∈ T, ω ∈ Crossed n (9 * n * j)}) ∩
          Crossed n (9 * n * i) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, forall_mem_insert]
      tauto
    rw [hset]
    refine (law_inter hd (det_crossed n _) disjoint_compl_left
      ((measurableSet_of_finite (finite_freeBlocks n L R m S)).inter hmT) (hm i)).trans ?_
    change (lawZ K).real _ * (lawZ K).real _ = _
    rw [ih hT', real_crossed K n (9 * n * i), card_insert_of_notMem hi, pow_succ, mul_assoc]

/-- Summation over the possible sets of unbridged blocks. -/
theorem sum_freeBlocks (K : ℕ → ℝ≥0) (n L R m : ℕ) (P : Finset ℕ → Prop) :
    ∑ S ∈ (range m).powerset with P S, (lawZ K).real {ω | freeBlocks n L R m ω = S} =
      (lawZ K).real {ω | P (freeBlocks n L R m ω)} := by
  rw [← measureReal_biUnion_finset]
  · congr 1
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_filter, mem_powerset, exists_prop]
    exact ⟨fun ⟨S, h, h'⟩ ↦ h' ▸ h.2, fun h ↦ ⟨_, ⟨filter_subset _ _, h⟩, rfl⟩⟩
  · exact fun S _ T _ hST ↦ Set.disjoint_left.mpr fun ω h h' ↦ hST (h.symm.trans h')
  · exact fun S _ ↦ measurableSet_of_finite (finite_freeBlocks n L R m S)

/-! ### The step -/

/-- If each block is unbridged with probability at least `δ`, a bound `t ≤ 1 / C` for the
probability that a block is not crossed at scale `n` gives the bound `t ⌊C / 9⌋ δ / 2` at scale
`C n`. -/
theorem not_crossed_ge {C : ℕ} {δ t : ℝ} (hR : R < n) (hC : 1 ≤ C)
    (hU : ∀ c, δ ≤ (lawZ K).real (Unbridged n (C * n) R c)) (ht : 0 ≤ t)
    (htn : t ≤ 1 - (lawZ K).real (Crossed n 0)) (htC : t * C ≤ 1) :
    t * ((C / 9 : ℕ) * δ) / 2 ≤ 1 - (lawZ K).real (Crossed (C * n) 0) := by
  set m := C / 9
  set L := C * n
  set P : Finset ℕ → ℝ := fun S ↦ (lawZ K).real {ω | freeBlocks n L R m ω = S}
  have hnL : n ≤ L := Nat.le_mul_of_pos_left n hC
  have ht₁ : t ≤ 1 := htn.trans (sub_le_self _ measureReal_nonneg)
  have h₁ : (lawZ K).real (Crossed L 0) ≤ ∑ S ∈ (range m).powerset,
      P S * (lawZ K).real (Crossed n 0) ^ S.card := by
    calc _ ≤ (lawZ K).real (⋃ S ∈ (range m).powerset, ({ω | freeBlocks n L R m ω = S} ∩
          {ω | ∀ i ∈ S, ω ∈ Crossed n (9 * n * i)})) := by
          refine measureReal_mono (fun ω hω ↦ Set.mem_iUnion₂.mpr ⟨freeBlocks n L R m ω,
            mem_powerset.mpr (filter_subset _ _), rfl, fun i hi ↦ ?_⟩) (measure_ne_top _ _)
          obtain ⟨him, hi⟩ := mem_filter.mp hi
          have hi9 : 9 * (i + 1) ≤ C := by have := mem_range.mp him; omega
          have hcL : (9 * n * i : ℤ) + 9 * n ≤ L := by
            have : 9 * (i + 1) * n ≤ C * n := Nat.mul_le_mul_right n hi9
            have : (9 * (i + 1) * n : ℤ) ≤ L := by exact_mod_cast this
            linarith
          exact crossed_of_unbridged (by omega) (by positivity) (by omega) hω hi
      _ ≤ _ := (measureReal_biUnion_finset_le _ _).trans
          (le_of_eq (sum_congr rfl fun S _ ↦ real_freeBlocks_inter hR L m S))
  have h₂ : ∑ S ∈ (range m).powerset, P S * (lawZ K).real (Crossed n 0) ^ S.card ≤
      ∑ S ∈ (range m).powerset, (P S - t / 2 * (P S * S.card)) := by
    refine sum_le_sum fun S hS ↦ ?_
    have hcard : (S.card : ℝ) ≤ C := by
      have := card_le_card (mem_powerset.mp hS)
      rw [card_range] at this
      exact_mod_cast this.trans (Nat.div_le_self C 9)
    have h := one_sub_pow_le ht ht₁ (k := S.card)
      ((mul_le_mul_of_nonneg_left hcard ht).trans htC)
    have h' : (lawZ K).real (Crossed n 0) ^ S.card ≤ (1 - t) ^ S.card :=
      pow_le_pow_left₀ measureReal_nonneg (by linarith) _
    have := mul_le_mul_of_nonneg_left (h'.trans h)
      (measureReal_nonneg : 0 ≤ (lawZ K).real {ω | freeBlocks n L R m ω = S})
    refine this.trans_eq ?_
    simp only [P]
    ring
  have h₃ : ∑ S ∈ (range m).powerset, P S = 1 := by
    have := sum_freeBlocks K n L R m fun _ ↦ True
    simpa using this
  have h₄ : m * δ ≤ ∑ S ∈ (range m).powerset, P S * S.card := by
    calc _ = ∑ i ∈ range m, δ := by simp
      _ ≤ ∑ i ∈ range m, ∑ S ∈ (range m).powerset with i ∈ S, P S := by
          refine sum_le_sum fun i hi ↦ ?_
          have h : (lawZ K).real {ω | i ∈ freeBlocks n L R m ω} =
              (lawZ K).real (Unbridged n L R (9 * n * i)) := by
            congr 1
            ext ω
            simp [freeBlocks, mem_range.mp hi]
          refine (hU (9 * n * i)).trans_eq (h.symm.trans ?_)
          rw [← sum_freeBlocks K n L R m fun S ↦ i ∈ S]
          congr!
      _ = ∑ S ∈ (range m).powerset, ∑ i ∈ range m, if i ∈ S then P S else 0 := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ sum_filter _ _
      _ = _ := sum_congr rfl fun S hS ↦ by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm,
            filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hS)]
  rw [sum_sub_distrib, h₃, ← mul_sum] at h₂
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ t / 2)
  linarith

end StatMech.Excess.Lower
