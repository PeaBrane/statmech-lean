module

public import StatMech.Potts.Cubic.Volume.Decay
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod

/-!
# Wired order at large coupling in every dimension at least two

If the origin of a planar wired box is cut off from the faces, the boundary of its cluster
crosses the positive axis an odd number of times. Counting closed dual edges modulo two along
the rows of the box shows that a dual path of closed edges joins a crossing of the positive
axis to one of the negative axis. Such paths are rare at large coupling, uniformly in the box.
Higher dimensions follow by restricting the wired box to a plane.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Volume

section Dual
variable {l : ℕ}

/-- The two unit squares on either side of an edge, labelled by their lower left corners. -/
def dualNet (l : ℕ) : Network (Site 2) (bonds 2 l) where
  src e := e.1.2
  dst e := e.1.2 - dir (1 - e.1.1)

private theorem two_apply (z : Site 2) : z = ![z 0, z 1] := by
  funext i
  fin_cases i <;> rfl

private theorem add_dir_zero (a b : ℤ) : (![a, b] : Site 2) + dir 0 = ![a + 1, b] := by
  funext i
  fin_cases i <;> simp [dir]

private theorem add_dir_one (a b : ℤ) : (![a, b] : Site 2) + dir 1 = ![a, b + 1] := by
  funext i
  fin_cases i <;> simp [dir]

private theorem sub_dir_zero (a b : ℤ) : (![a, b] : Site 2) - dir 0 = ![a - 1, b] := by
  funext i
  fin_cases i <;> simp [dir]

private theorem sub_dir_one (a b : ℤ) : (![a, b] : Site 2) - dir 1 = ![a, b - 1] := by
  funext i
  fin_cases i <;> simp [dir]

private theorem telescope (F : ℕ → ZMod 2) (m : ℕ) :
    ∑ n ∈ range m, (F n + F (n + 1)) = F 0 + F m := by
  induction m with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ m ih =>
    rw [sum_range_succ, ih, add_assoc, ← add_assoc (F m), CharTwo.add_self_eq_zero, zero_add]

/-- A cluster cut off from the faces is surrounded by closed dual edges, which connect the two
halves of the axis. -/
theorem exists_dual_path {A : Finset (bonds 2 l)}
    (h : ¬(wiredNet 2 l).Linked A (collapse 2 l 0) none) :
    ∃ k < l, ∃ j : ℕ, (dualNet l).Linked Aᶜ ![(k : ℤ), 0] ![-(j + 1 : ℤ), 0] := by
  let s (a b : ℤ) : ZMod 2 :=
    if (wiredNet 2 l).Linked A (collapse 2 l 0) (collapse 2 l ![a, b]) then 1 else 0
  have hin {a b : ℤ} (hs : s a b ≠ 0) : a.natAbs < l ∧ b.natAbs < l := by
    have hc : ![a, b] ∈ inner 2 l := by
      by_contra hn
      refine hs (ite_eq_right ?_)
      rwa [collapse_none.mpr hn]
    exact ⟨mem_inner.mp hc 0, mem_inner.mp hc 1⟩
  have hs0 : s 0 0 = 1 := by
    refine ite_eq_left ?_
    rw [show (![0, 0] : Site 2) = 0 from (two_apply 0).symm]
    rfl
  -- An edge across which the indicator changes is a closed edge of the box.
  have hclosed (i : Fin 2) (a b : ℤ) (z : Site 2) (hz : ![a, b] + dir i = z)
      (hne : s a b + s (z 0) (z 1) ≠ 0) :
      ∃ e ∈ Aᶜ, e.1 = (i, ![a, b]) := by
    have hor : (a.natAbs < l ∧ b.natAbs < l) ∨ ((z 0).natAbs < l ∧ (z 1).natAbs < l) := by
      by_contra! hn
      refine hne ?_
      rw [by_contra fun h ↦ absurd (hn.1 (hin h).1) (not_le.mpr (hin h).2),
        by_contra fun h ↦ absurd (hn.2 (hin h).1) (not_le.mpr (hin h).2), add_zero]
    have h0 := natAbs_dir i 0
    have h1 := natAbs_dir i 1
    have hz0 : a + dir i 0 = z 0 := congrFun hz 0
    have hz1 : b + dir i 1 = z 1 := congrFun hz 1
    have hb : (i, (![a, b] : Site 2)) ∈ bonds 2 l := by
      refine mem_bonds.mpr ⟨mem_box.mpr fun j ↦ ?_, mem_box.mpr fun j ↦ ?_⟩
      · fin_cases j
        · change a.natAbs ≤ l
          omega
        · change b.natAbs ≤ l
          omega
      · change ((![a, b] + dir i) j).natAbs ≤ l
        rw [hz]
        fin_cases j
        · change (z 0).natAbs ≤ l
          omega
        · change (z 1).natAbs ≤ l
          omega
    refine ⟨⟨_, hb⟩, mem_compl.mpr fun hA ↦ hne ?_, rfl⟩
    have hl : (wiredNet 2 l).Linked A (collapse 2 l ![a, b]) (collapse 2 l z) := by
      have := (wiredNet 2 l).edge_linked A hA
      change (wiredNet 2 l).Linked A (collapse 2 l ![a, b]) (collapse 2 l (![a, b] + dir i)) at this
      rwa [hz] at this
    have heq : s a b = s (z 0) (z 1) := by
      simp only [s]
      rw [← two_apply z]
      exact if_congr ⟨fun h ↦ Eq.trans h hl, fun h ↦ Eq.trans h (Eq.symm hl)⟩ rfl rfl
    rw [heq, CharTwo.add_self_eq_zero]
  let C (f : Site 2) : Prop :=
    ∃ k < l, s k 0 + s (k + 1) 0 ≠ 0 ∧ (dualNet l).Linked Aᶜ ![(k : ℤ), 0] f
  let c (a b : ℤ) : ZMod 2 := if C ![a, b] then 1 else 0
  have hC {f g : Site 2} (hl : (dualNet l).Linked Aᶜ f g) : C f ↔ C g :=
    ⟨fun ⟨k, hk, hs, h⟩ ↦ ⟨k, hk, hs, Eq.trans h hl⟩,
      fun ⟨k, hk, hs, h⟩ ↦ ⟨k, hk, hs, Eq.trans h (Eq.symm hl)⟩⟩
  have hrow (a b : ℤ) : c a (b + 1) * (s a (b + 1) + s (a + 1) (b + 1)) =
      c a b * (s a (b + 1) + s (a + 1) (b + 1)) := by
    by_cases hp : s a (b + 1) + s (a + 1) (b + 1) = 0
    · rw [hp, mul_zero, mul_zero]
    obtain ⟨e, he, h₁⟩ := hclosed 0 a (b + 1) _ (add_dir_zero _ _) hp
    have hl := (dualNet l).edge_linked _ he
    change (dualNet l).Linked _ e.1.2 (e.1.2 - dir (1 - e.1.1)) at hl
    rw [h₁] at hl
    change (dualNet l).Linked _ ![a, b + 1] (![a, b + 1] - dir 1) at hl
    rw [sub_dir_one, add_sub_cancel_right] at hl
    simp only [c, hC hl]
  have hcol (a b : ℤ) : c (a + 1) b * (s (a + 1) b + s (a + 1) (b + 1)) =
      c a b * (s (a + 1) b + s (a + 1) (b + 1)) := by
    by_cases hp : s (a + 1) b + s (a + 1) (b + 1) = 0
    · rw [hp, mul_zero, mul_zero]
    obtain ⟨e, he, h₁⟩ := hclosed 1 (a + 1) b _ (add_dir_one _ _) hp
    have hl := (dualNet l).edge_linked _ he
    change (dualNet l).Linked _ e.1.2 (e.1.2 - dir (1 - e.1.1)) at hl
    rw [h₁] at hl
    change (dualNet l).Linked _ ![a + 1, b] (![a + 1, b] - dir 0) at hl
    rw [sub_dir_zero, add_sub_cancel_right] at hl
    simp only [c, hC hl]
  -- The number of selected edges in a row has constant parity, and vanishes in the last row.
  let R (b : ℤ) : ZMod 2 := ∑ n ∈ range (l + l), c (-l + n) b * (s (-l + n) b + s (-l + n + 1) b)
  have hzero {a b : ℤ} (h : l ≤ a.natAbs ∨ l ≤ b.natAbs) : s a b = 0 := by
    by_contra hn
    have := hin hn
    omega
  have hstep (b : ℤ) : R b + R (b + 1) = 0 := by
    rw [← sum_add_distrib]
    let F (n : ℕ) : ZMod 2 := c (-l + n) b * (s (-l + n) b + s (-l + n) (b + 1))
    have hF : ∑ n ∈ range (l + l), (F n + F (n + 1)) = 0 := by
      rw [telescope]
      simp only [F]
      rw [hzero (a := -l + (0 : ℕ)) (.inl (by omega)), hzero (a := -l + (0 : ℕ)) (.inl (by omega)),
        hzero (a := -l + (l + l : ℕ)) (.inl (by omega)),
        hzero (a := -l + (l + l : ℕ)) (.inl (by omega))]
      simp
    rw [← hF]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [F]
    rw [hrow, show (-l + (n + 1 : ℕ) : ℤ) = -l + n + 1 by push_cast; ring, hcol]
    generalize c (-l + n) b = u
    generalize s (-l + n) b = w
    generalize s (-l + n + 1) b = x
    generalize s (-l + n) (b + 1) = y
    generalize s (-l + n + 1) (b + 1) = z
    revert u w x y z
    decide
  have hR (n : ℕ) : R 0 = R n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih, Nat.cast_succ]
      exact CharTwo.add_eq_zero.mp (hstep n)
  have hR0 : R 0 = 0 := by
    rw [hR l]
    refine sum_eq_zero fun n _ ↦ ?_
    rw [hzero (.inr (by omega)), hzero (.inr (by omega)), add_zero, mul_zero]
  have hpos : ∑ n ∈ range l, c (-l + (l + n : ℕ)) 0 *
      (s (-l + (l + n : ℕ)) 0 + s (-l + (l + n : ℕ) + 1) 0) = 1 := by
    calc
      _ = ∑ n ∈ range l, (s (n : ℕ) 0 + s (n + 1 : ℕ) 0) := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [show (-l + (l + n : ℕ) : ℤ) = n by push_cast; ring, Nat.cast_succ]
        by_cases hp : s n 0 + s (n + 1) 0 = 0
        · rw [hp, mul_zero]
        · rw [show c n 0 = 1 from ite_eq_left ⟨n, mem_range.mp hn, hp, rfl⟩, one_mul]
      _ = 1 := by
        rw [telescope fun n ↦ s n 0, hzero (a := l) (.inl (by omega)), add_zero]
        exact hs0
  have hneg : ∑ n ∈ range l, c (-l + n) 0 * (s (-l + n) 0 + s (-l + n + 1) 0) ≠ 0 := by
    intro hn
    have hsum := hR0
    simp only [R] at hsum
    rw [sum_range_add, hn, hpos, zero_add] at hsum
    exact one_ne_zero hsum
  obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero hneg
  have hc : C ![-l + n, 0] := by
    by_contra hc
    exact hne (mul_eq_zero_of_left (ite_eq_right hc) _)
  obtain ⟨k, hk, _, hl⟩ := hc
  refine ⟨k, hk, l - n - 1, ?_⟩
  have := mem_range.mp hn
  rwa [show (-((l - n - 1 : ℕ) + 1 : ℤ)) = -l + n by omega]

variable {q : ℕ} [NeZero q] {β : ℝ}

/-- The planar wired arm is at least `2 / 3` once the activity is at least `16 * q`. -/
theorem planar_arm (h : 16 * q ≤ act β) (l : ℕ) : 2 / 3 ≤ wiredArm 2 q β l := by
  have hq := one_le_cast q
  have ht : 0 < act β := by linarith
  let G := wiredNet 2 l
  let μ := closedLaw G ht.le hq
  have hsp : Sparse μ (q / act β) := closedLaw_sparse G ht hq
  have hr : 4 * (q / act β) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ ht (by norm_num)]
    linarith
  have hr0 : 0 ≤ (q : ℝ) / act β := by positivity
  have hpath (k : ℕ) : (μ.expect fun A ↦
      if ∃ j : ℕ, (dualNet l).Linked A ![(k : ℤ), 0] ![-(j + 1 : ℤ), 0] then (1 : ℝ) else 0) ≤
        (1 / 4) ^ (k + 1) := by
    let g (f : Site 2) : ℕ := (k + 1) - ((f 0 - k).natAbs + (f 1).natAbs)
    have hg : g ![(k : ℤ), 0] = k + 1 := by simp [g]
    have key := hsp.prob_le (G := dualNet l) hr0 (h := g) (D := 4) (x := ![(k : ℤ), 0])
      (P := fun A ↦ ∃ j : ℕ, (dualNet l).Linked A ![(k : ℤ), 0] ![-(j + 1 : ℤ), 0])
      (fun e ↦ ?_) (fun e ↦ ?_) (fun f _ I hI ↦ ?_) fun A ⟨j, hj⟩ ↦ ⟨_, ?_, hj⟩
    · rw [hg] at key
      exact key.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _)
    · have h0 := natAbs_dir (1 - e.1.1) 0
      have h1 := natAbs_dir (1 - e.1.1) 1
      have hs : (dir (1 - e.1.1) 0).natAbs + (dir (1 - e.1.1) 1).natAbs ≤ 1 := by
        generalize 1 - e.1.1 = i
        fin_cases i <;> simp [dir]
      simp only [g, dualNet, Pi.sub_apply]
      omega
    · have hs : (dir (1 - e.1.1) 0).natAbs + (dir (1 - e.1.1) 1).natAbs ≤ 1 := by
        generalize 1 - e.1.1 = i
        fin_cases i <;> simp [dir]
      simp only [g, dualNet, Pi.sub_apply]
      omega
    · let F : Fin 2 × Bool → Fin 2 × Site 2 := fun s ↦
        (s.1, if s.2 then f else f + dir (1 - s.1))
      calc
        #I = #(I.map ⟨Subtype.val, Subtype.val_injective⟩) := (card_map _).symm
        _ ≤ #((univ : Finset (Fin 2 × Bool)).image F) := by
          refine card_le_card fun e he ↦ ?_
          obtain ⟨a, ha, rfl⟩ := mem_map.mp he
          rcases hI a ha with h | h
          · exact mem_image.mpr ⟨(a.1.1, true), mem_univ _, Prod.ext rfl h.symm⟩
          · exact mem_image.mpr
              ⟨(a.1.1, false), mem_univ _, Prod.ext rfl (sub_eq_iff_eq_add.mp h).symm⟩
        _ ≤ 4 := card_image_le.trans_eq (by simp)
    · simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
  have hout : (μ.expect fun A ↦ if ∃ k < l, ∃ j : ℕ,
      (dualNet l).Linked A ![(k : ℤ), 0] ![-(j + 1 : ℤ), 0] then (1 : ℝ) else 0) ≤ 1 / 3 := by
    calc
      _ ≤ μ.expect fun A ↦ ∑ k ∈ range l, if ∃ j : ℕ,
          (dualNet l).Linked A ![(k : ℤ), 0] ![-(j + 1 : ℤ), 0] then (1 : ℝ) else 0 := by
        refine μ.expect_mono fun A ↦ ?_
        have hn (k : ℕ) : (0 : ℝ) ≤ if ∃ j : ℕ,
            (dualNet l).Linked A ![(k : ℤ), 0] ![-(j + 1 : ℤ), 0] then (1 : ℝ) else 0 := by
          split <;> simp
        split
        · rename_i hx
          obtain ⟨k, hk, hj⟩ := hx
          exact (ite_eq_left hj).ge.trans (single_le_sum (fun k _ ↦ hn k) (mem_range.mpr hk))
        · exact sum_nonneg fun k _ ↦ hn k
      _ = ∑ k ∈ range l, μ.expect fun A ↦ if ∃ j : ℕ,
          (dualNet l).Linked A ![(k : ℤ), 0] ![-(j + 1 : ℤ), 0] then (1 : ℝ) else 0 := by
        simp only [Weight.expect_prob, mul_sum]
        exact sum_comm
      _ ≤ ∑ k ∈ range l, (1 / 4 : ℝ) ^ (k + 1) := sum_le_sum fun k _ ↦ hpath k
      _ ≤ 1 / 3 := by
        have hgeo (m : ℕ) : ∑ k ∈ range m, (1 / 4 : ℝ) ^ (k + 1) = (1 - (1 / 4) ^ m) / 3 := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [sum_range_succ, ih]
            ring
        have : (0 : ℝ) ≤ (1 / 4) ^ l := by positivity
        rw [hgeo]
        linarith
  rw [closedLaw_expect] at hout
  have hadd : wiredArm 2 q β l + ((wiredLaw 2 q β l).expect fun A ↦
      if (wiredNet 2 l).Linked A (collapse 2 l 0) none then (0 : ℝ) else 1) = 1 := by
    unfold wiredArm
    rw [← Weight.expect_add]
    refine Eq.trans (congrArg _ (funext fun A ↦ ?_)) ((wiredLaw 2 q β l).expect_const (1 : ℝ))
    split <;> simp
  have hle : ((wiredLaw 2 q β l).expect fun A ↦
      if (wiredNet 2 l).Linked A (collapse 2 l 0) none then (0 : ℝ) else 1) ≤ 1 / 3 := by
    refine le_trans (Weight.expect_mono _ fun A ↦ ?_) hout
    by_cases hA : (wiredNet 2 l).Linked A (collapse 2 l 0) none
    · rw [ite_eq_left hA]
      split <;> simp
    · rw [ite_eq_right hA]
      split
      · exact le_rfl
      · rename_i hn
        exact absurd (by convert exists_dual_path hA) hn
  linarith

end Dual

section Dimension
variable {k d q : ℕ} [NeZero q]

/-- Extend a site by zero coordinates. -/
def lift (d : ℕ) (z : Site k) : Site d := fun i ↦ if h : i.val < k then z ⟨i, h⟩ else 0

theorem lift_castLE (h : k ≤ d) (z : Site k) (i : Fin k) : lift d z (Fin.castLE h i) = z i :=
  dite_eq_left i.2

theorem lift_add_dir (h : k ≤ d) (z : Site k) (i : Fin k) :
    lift d (z + dir i) = lift d z + dir (Fin.castLE h i) := by
  funext j
  unfold lift
  rw [Pi.add_apply]
  by_cases hj : j.val < k
  · rw [dite_eq_left hj, dite_eq_left hj, add_dir_apply]
    simp [dir, Pi.single_apply, Fin.ext_iff]
  · rw [dite_eq_right hj, dite_eq_right hj]
    have : j ≠ Fin.castLE h i := fun he ↦ hj (he ▸ i.2)
    simp [dir, this]

/-- Wired connection of the centre improves with the dimension. -/
theorem wiredArm_mono_dim (hk : 0 < k) (h : k ≤ d) (β : ℝ) (l : ℕ) :
    wiredArm k q β l ≤ wiredArm d q β l := by
  have hbox {z : Site k} (hz : z ∈ box k l) : lift d z ∈ box d l := mem_box.mpr fun i ↦ by
    unfold lift
    split
    · exact mem_box.mp hz _
    · simp
  have hin {z : Site k} : lift d z ∈ inner d l ↔ z ∈ inner k l := by
    rw [mem_inner, mem_inner]
    constructor
    · exact fun hz i ↦ by simpa only [lift_castLE] using hz (Fin.castLE h i)
    · intro hz i
      unfold lift
      split
      · exact hz _
      · exact (Nat.zero_le _).trans_lt (hz ⟨0, hk⟩)
  let f : Option (inner k l) → Option (inner d l) := fun u ↦
    u.elim none fun z ↦ collapse d l (lift d z.1)
  have hf (z : Site k) : f (collapse k l z) = collapse d l (lift d z) := by
    by_cases hz : z ∈ inner k l
    · rw [collapse_some hz]
      rfl
    · rw [collapse_none.mpr hz, collapse_none.mpr (hin.not.mpr hz)]
      rfl
  let i : bonds k l ↪ bonds d l := ⟨fun e ↦ ⟨(Fin.castLE h e.1.1, lift d e.1.2), by
      obtain ⟨h₁, h₂⟩ := mem_bonds.mp e.2
      exact mem_bonds.mpr ⟨hbox h₁, by simpa only [← lift_add_dir h] using hbox h₂⟩⟩, by
    intro a b hab
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Subtype.ext_iff.mp hab)
    refine Subtype.ext (Prod.ext (Fin.castLE_injective h h₁) (funext fun j ↦ ?_))
    simpa only [lift_castLE] using congrFun h₂ (Fin.castLE h j)⟩
  have hs (e : bonds k l) : (wiredNet d l).src (i e) = f ((wiredNet k l).src e) := (hf _).symm
  have hd (e : bonds k l) : (wiredNet d l).dst (i e) = f ((wiredNet k l).dst e) := by
    refine Eq.trans ?_ (hf _).symm
    rw [lift_add_dir h]
    rfl
  refine event_le_of_hom f i hs hd (act_nonneg β) (one_le_cast q)
    (fun A B h ↦ (wiredNet d l).linked_mono A h) fun A hA ↦ ?_
  have hl := linked_map (H := wiredNet d l) (B := A.map i) f (fun e he ↦ ?_) hA
  · rw [hf] at hl
    rwa [show lift d (0 : Site k) = 0 from funext fun j ↦ by unfold lift; split <;> rfl] at hl
  · rw [← hs, ← hd]
    exact (wiredNet d l).edge_linked _ (mem_map_of_mem _ he)

/-- There is wired order at large coupling in every dimension at least two. -/
theorem order_pos_of_large (hd : 2 ≤ d) {β : ℝ} (h : 16 * q ≤ act β) : 2 / 3 ≤ order d q β :=
  le_ciInf fun l ↦ (planar_arm h l).trans (wiredArm_mono_dim two_pos hd β l)

/-- The set of couplings with wired order is nonempty, by a planar argument at large coupling. -/
theorem exists_order_pos (hd : 2 ≤ d) (q : ℕ) [NeZero q] : ∃ β, 0 ≤ β ∧ 0 < order d q β := by
  refine ⟨Real.log (1 + 16 * q), Real.log_nonneg (by linarith [one_le_cast q]), ?_⟩
  refine lt_of_lt_of_le (by norm_num) (order_pos_of_large (q := q) hd ?_)
  rw [act_of_nonneg (Real.log_nonneg (by linarith [one_le_cast q])),
    Real.exp_log (by positivity)]
  linarith

end Dimension

end StatMech.Cubic.Volume
