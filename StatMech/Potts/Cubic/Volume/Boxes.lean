module

public import StatMech.Potts.Cubic.Torus
public import StatMech.Potts.Cubic.Volume.Compare

/-!
# Boxes, their translates, and the torus

Free connection probabilities in a box are at most those in any larger set, in particular a
translated larger box or the torus. Wired connection probabilities go the other way. All of
them are continuous and nondecreasing in the coupling.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic.Volume

variable {d q l m r : ℕ} [NeZero q] {β : ℝ}

theorem one_le_cast (q : ℕ) [NeZero q] : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (NeZero.pos q)

theorem act_mono : Monotone act := fun _ _ h ↦
  max_le_max_right _ (sub_le_sub_right (Real.exp_le_exp.mpr h) _)

theorem act_continuous : Continuous act := (Real.continuous_exp.sub continuous_const).max
  continuous_const

theorem act_pos (h : 0 < β) : 0 < act β := by
  rw [act_of_nonneg h.le]
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr h)

theorem act_of_nonpos (h : β ≤ 0) : act β = 0 :=
  max_eq_right (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h))

theorem mem_inner {x : Site d} : x ∈ inner d l ↔ ∀ i, (x i).natAbs < l := by
  simp only [inner, mem_filter, mem_box, and_iff_right_iff_imp]
  exact fun h i ↦ (h i).le

theorem collapse_none : collapse d l x = none ↔ x ∉ inner d l := by
  unfold collapse
  split <;> simp_all

theorem collapse_some (h : x ∈ inner d l) : collapse d l x = some ⟨x, h⟩ := dite_eq_left h

theorem natAbs_dir (i j : Fin d) : (dir i j).natAbs ≤ 1 := by
  by_cases h : j = i
  · subst h
    simp [dir]
  · simp [dir, h]

theorem add_dir_apply (x : Site d) (i j : Fin d) :
    (x + dir i) j = x j + if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h
    simp [dir]
  · simp [dir, h]

/-- Probability of an event for a constant activity varies continuously with the coupling. -/
theorem expect_continuous {V E : Type*} [Fintype V] [Fintype E] (G : Network V E) (q : ℕ)
    [NeZero q] (g : Finset E → ℝ) : Continuous fun β ↦
      (G.fk (fun _ ↦ act β) (fun _ ↦ act_nonneg β) q
        (Nat.cast_pos.mpr (NeZero.pos q))).expect g := by
  have hm (A : Finset E) : Continuous fun β ↦ G.fkMass (fun _ ↦ act β) q A := by
    simp only [fkMass_const]
    exact (act_continuous.pow _).mul continuous_const
  unfold Weight.expect Weight.total
  simp only [smul_eq_mul]
  refine Continuous.mul (Continuous.inv₀ (continuous_finsetSum _ fun A _ ↦ hm A) fun β ↦ ?_)
    (continuous_finsetSum _ fun A _ ↦ (hm A).mul continuous_const)
  exact (G.fk (fun _ ↦ act β) (fun _ ↦ act_nonneg β) q
    (Nat.cast_pos.mpr (NeZero.pos q))).total_pos.ne'

theorem expect_mono_coupling {V E : Type*} [Fintype V] [Fintype E] (G : Network V E) (q : ℕ)
    [NeZero q] {g : Finset E → ℝ} (hg : Monotone g) : Monotone fun β ↦
      (G.fk (fun _ ↦ act β) (fun _ ↦ act_nonneg β) q (Nat.cast_pos.mpr (NeZero.pos q))).expect g :=
  fun β _ h ↦ G.fk_stochastic_mono (fun _ ↦ act_nonneg β) (fun _ ↦ act_mono h) (one_le_cast q)
    le_rfl hg

theorem linked_monotone {V E : Type*} (G : Network V E) (x y : V) :
    Monotone fun A : Finset E ↦ if G.Linked A x y then (1 : ℝ) else 0 :=
  indicator_monotone fun A _ h ↦ G.linked_mono A h

theorem wiredArm_mono (d q l : ℕ) [NeZero q] : Monotone fun β ↦ wiredArm d q β l :=
  expect_mono_coupling _ q (linked_monotone _ _ _)

theorem wiredArm_continuous (d q l : ℕ) [NeZero q] : Continuous fun β ↦ wiredArm d q β l :=
  expect_continuous _ q _

theorem freeArm_mono_coupling (d q l r : ℕ) [NeZero q] : Monotone fun β ↦ freeArm d q β l r :=
  expect_mono_coupling _ q (indicator_monotone fun A _ h ⟨y, hy, hl⟩ ↦
    ⟨y, hy, (freeNet d l).linked_mono A h hl⟩)

/-- The part of a larger box that contains a translate of a smaller one. -/
def edgeShift (x : Site d) (hx : ∀ i, (x i).natAbs + l ≤ m) : bonds d l ↪ bonds d m where
  toFun e := ⟨(e.1.1, e.1.2 - x), by
    obtain ⟨h₁, h₂⟩ := mem_bonds.mp e.2
    rw [mem_box] at h₁ h₂
    refine mem_bonds.mpr ⟨mem_box.mpr fun i ↦ ?_, mem_box.mpr fun i ↦ ?_⟩
    · have := h₁ i
      have := hx i
      simp only [Pi.sub_apply]
      omega
    · have := h₂ i
      have := hx i
      simp only [Pi.add_apply, Pi.sub_apply] at *
      omega⟩
  inj' e f h := by
    have h' := Subtype.ext_iff.mp h
    simp only [Prod.mk.injEq, sub_left_inj] at h'
    exact Subtype.ext (Prod.ext h'.1 h'.2)

/-- A free box seen from any of its sites has no longer arms than a larger free box. -/
theorem freeArm_shift (x : box d l) (hx : ∀ i, (x.1 i).natAbs + l ≤ m) (r : ℕ) :
    ((freeLaw d q β l).expect fun A ↦
      if ∃ y : box d l, r ≤ norm1 (y.1 - x.1) ∧ (freeNet d l).Linked A x y
        then (1 : ℝ) else 0) ≤ freeArm d q β m r := by
  have hf (y : box d l) : y.1 - x.1 ∈ box d m := mem_box.mpr fun i ↦ by
    have := mem_box.mp y.2 i
    have := hx i
    simp only [Pi.sub_apply]
    omega
  let f : box d l → box d m := fun y ↦ ⟨y.1 - x.1, hf y⟩
  have hs (e : bonds d l) : (freeNet d m).src (edgeShift x.1 hx e) = f ((freeNet d l).src e) := rfl
  have hd (e : bonds d l) : (freeNet d m).dst (edgeShift x.1 hx e) = f ((freeNet d l).dst e) :=
    Subtype.ext (sub_add_eq_add_sub _ _ _)
  refine event_le_of_hom f (edgeShift x.1 hx) hs hd (act_nonneg β) (one_le_cast q)
    (fun A B h ↦ ?_) fun A ↦ ?_
  · rintro ⟨y, hy, hl⟩
    exact ⟨y, hy, (freeNet d m).linked_mono A h hl⟩
  · rintro ⟨y, hy, hl⟩
    refine ⟨f y, hy, ?_⟩
    rw [show (⟨0, zero_mem_box d m⟩ : box d m) = f x from Subtype.ext (sub_self _).symm]
    refine linked_map f (fun e he ↦ ?_) hl
    rw [← hs, ← hd]
    exact (freeNet d m).edge_linked _ (mem_map_of_mem _ he)

theorem freeArm_mono_box (h : l ≤ m) (r : ℕ) : freeArm d q β l r ≤ freeArm d q β m r := by
  simpa only [freeArm, sub_zero] using
    freeArm_shift (q := q) (β := β) ⟨0, zero_mem_box d l⟩ (m := m) (fun i ↦ by simpa using h) r

theorem freeArm_antitone (d q l : ℕ) [NeZero q] (β : ℝ) : Antitone (freeArm d q β l) :=
  fun _ _ h ↦ prob_mono _ fun _ ⟨y, hy, hl⟩ ↦ ⟨y, h.trans hy, hl⟩

/-- A wired box connects any of its sites to the faces at least as well as a larger wired box
connects its centre. -/
theorem wiredArm_shift (x : Site d) (hx : ∀ i, (x i).natAbs + l ≤ m) :
    wiredArm d q β m ≤ (wiredLaw d q β l).expect fun A ↦
      if (wiredNet d l).Linked A (collapse d l x) none then (1 : ℝ) else 0 := by
  let f : Option (inner d m) → Option (inner d l) := fun u ↦
    u.elim none fun z ↦ collapse d l (z + x)
  have hf (z : Site d) : f (collapse d m z) = collapse d l (z + x) := by
    by_cases hz : z ∈ inner d m
    · rw [collapse_some hz]
      rfl
    rw [collapse_none.mpr hz]
    refine (collapse_none.mpr fun h ↦ hz (mem_inner.mpr fun i ↦ ?_)).symm
    have := mem_inner.mp h i
    have := hx i
    simp only [Pi.add_apply] at *
    omega
  have hs (e : bonds d l) : f ((wiredNet d m).src (edgeShift x hx e)) = (wiredNet d l).src e := by
    exact (hf _).trans (congrArg (collapse d l) (sub_add_cancel _ _))
  have hd (e : bonds d l) : f ((wiredNet d m).dst (edgeShift x hx e)) = (wiredNet d l).dst e := by
    refine (hf _).trans (congrArg (collapse d l) ?_)
    change e.1.2 - x + dir e.1.1 + x = e.1.2 + dir e.1.1
    abel
  have hc (e : bonds d m) (he : e ∉ Set.range (edgeShift x hx)) :
      f ((wiredNet d m).src e) = f ((wiredNet d m).dst e) := by
    refine (hf _).trans (Eq.trans ?_ (hf _).symm)
    have hout (h : e.1.2 + x ∈ box d l ∧ e.1.2 + dir e.1.1 + x ∈ box d l) : False := by
      refine he ⟨⟨(e.1.1, e.1.2 + x), mem_bonds.mpr ⟨h.1, ?_⟩⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      · simpa only [add_right_comm] using h.2
      · exact add_sub_cancel_right _ _
    have h₁ : e.1.2 + x ∉ inner d l := fun h ↦ hout ⟨(mem_filter.mp h).1, mem_box.mpr fun i ↦ by
      have := mem_inner.mp h i
      have := natAbs_dir e.1.1 i
      simp only [Pi.add_apply] at *
      omega⟩
    have h₂ : e.1.2 + dir e.1.1 + x ∉ inner d l := fun h ↦
      hout ⟨mem_box.mpr fun i ↦ by
        have := mem_inner.mp h i
        have := natAbs_dir e.1.1 i
        simp only [Pi.add_apply] at *
        omega, (mem_filter.mp h).1⟩
    rw [collapse_none.mpr h₁, collapse_none.mpr h₂]
  refine event_le_of_contract f (edgeShift x hx) hs hd hc (act_nonneg β) (one_le_cast q)
    (fun A B h ↦ (wiredNet d l).linked_mono A h) fun A hA ↦ ?_
  have h := linked_map (H := wiredNet d l)
    (B := A.preimage (edgeShift x hx) (edgeShift x hx).injective.injOn) f (fun e he ↦ ?_) hA
  · rwa [hf, zero_add] at h
  by_cases h : e ∈ Set.range (edgeShift x hx)
  · obtain ⟨a, rfl⟩ := h
    rw [hs, hd]
    exact (wiredNet d l).edge_linked _ (mem_preimage.mpr he)
  · exact congrArg _ (hc e h)

/-- Wired arms decrease with the box. -/
theorem wiredArm_antitone (d q : ℕ) [NeZero q] (β : ℝ) : Antitone (wiredArm d q β) :=
  fun _ _ h ↦ wiredArm_shift 0 fun _ ↦ by simpa using h

theorem wiredArm_nonneg (d q l : ℕ) [NeZero q] (β : ℝ) : 0 ≤ wiredArm d q β l := prob_nonneg _ _

theorem wiredArm_le_one (d q l : ℕ) [NeZero q] (β : ℝ) : wiredArm d q β l ≤ 1 := prob_le_one _ _

theorem order_le (d q l : ℕ) [NeZero q] (β : ℝ) : order d q β ≤ wiredArm d q β l :=
  ciInf_le ⟨0, by rintro _ ⟨l, rfl⟩; exact wiredArm_nonneg d q l β⟩ l

/-- The wired arms converge to the order parameter. -/
theorem wiredArm_tendsto (d q : ℕ) [NeZero q] (β : ℝ) :
    Tendsto (wiredArm d q β) atTop (𝓝 (order d q β)) :=
  tendsto_atTop_ciInf (wiredArm_antitone d q β)
    ⟨0, by rintro _ ⟨l, rfl⟩; exact wiredArm_nonneg d q l β⟩

theorem natAbs_valMinAbs_intCast {N : ℕ} [NeZero N] {a : ℤ} (h : 2 * a.natAbs < N) :
    ((a : ZMod N).valMinAbs).natAbs = a.natAbs := by
  rw [(ZMod.valMinAbs_spec (a : ZMod N) a).mpr ⟨rfl, by constructor <;> omega⟩]

/-- The free box embeds in the torus. -/
theorem freeArm_le_torusArm {N : ℕ} [NeZero N] (hN : 2 * l < N) :
    freeArm d q β l r ≤ torusArm d N q β r := by
  let f : box d l → Torus d N := fun y i ↦ (y.1 i : ZMod N)
  have hinj {y z : Site d} (hy : y ∈ box d l) (hz : z ∈ box d l)
      (h : (fun i ↦ (y i : ZMod N)) = fun i ↦ (z i : ZMod N)) : y = z := by
    funext i
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h i)
    have := mem_box.mp hy i
    have := mem_box.mp hz i
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  let i : bonds d l ↪ Fin d × Torus d N := ⟨fun e ↦ (e.1.1, fun i ↦ (e.1.2 i : ZMod N)), by
    intro e e' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext h₁ (hinj (mem_bonds.mp e.2).1 (mem_bonds.mp e'.2).1 h₂))⟩
  have hs (e : bonds d l) : (torusNet d N).src (i e) = f ((freeNet d l).src e) := rfl
  have hd (e : bonds d l) : (torusNet d N).dst (i e) = f ((freeNet d l).dst e) := by
    funext j
    change (e.1.2 j : ZMod N) + shift N e.1.1 j = ((e.1.2 + dir e.1.1) j : ℤ)
    by_cases h : j = e.1.1
    · subst h
      simp [shift, dir]
    · simp [shift, dir, h]
  refine event_le_of_hom f i hs hd (act_nonneg β) (one_le_cast q) (fun A B h ↦ ?_) fun A ↦ ?_
  · rintro ⟨y, hy, hl⟩
    exact ⟨y, hy, (torusNet d N).linked_mono A h hl⟩
  · rintro ⟨y, hy, hl⟩
    refine ⟨f y, hy.trans_eq (sum_congr rfl fun j _ ↦ ?_), ?_⟩
    · have := mem_box.mp y.2 j
      change _ = ((0 : ZMod N) - (y.1 j : ZMod N)).valMinAbs.natAbs
      rw [zero_sub, ZMod.natAbs_valMinAbs_neg, natAbs_valMinAbs_intCast (by omega)]
    · have h0 : (0 : Torus d N) = f ⟨0, zero_mem_box d l⟩ := by
        funext j
        simp [f]
      rw [h0]
      refine linked_map f (fun e he ↦ ?_) hl
      rw [← hs, ← hd]
      exact (torusNet d N).edge_linked _ (mem_map_of_mem _ he)

end StatMech.Cubic.Volume
