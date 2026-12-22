module

public import StatMech.Potts.Cubic.Volume.Boxes
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Free and wired pressures

A large box contains disjoint translates of a small one, and every factor of the partition sum
is at least one. This gives convergence of the free box pressures to their supremum. The wired
partition sum differs from the free one by at most `q` to the number of sites on the faces, so
its pressures have the same limit. The mean number of open edges is a subgradient of the
logarithm of either sum as a function of the logarithm of the activity.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic.Volume

section Spins
variable {V V' E E' I C : Type*} [Fintype E] [Fintype E'] [Fintype I]

theorem one_le_spinMass (G : Network V E) {t : ℝ} (ht : 0 ≤ t) (σ : V → C) :
    1 ≤ G.spinMass (fun _ ↦ t) σ := by
  unfold Network.spinMass
  refine (prod_const_one (ι := E) (M := ℝ) (s := univ)).ge.trans
    (prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun e _ ↦ le_add_of_nonneg_left ?_)
  split
  · exact ht
  · exact le_rfl

theorem spinMass_le (G : Network V E) {t : ℝ} (ht : 0 ≤ t) (σ : V → C) :
    G.spinMass (fun _ ↦ t) σ ≤ (t + 1) ^ Fintype.card E := by
  unfold Network.spinMass
  rw [← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun e _ ↦ ?_) fun e _ ↦ ?_ <;> split <;> linarith

theorem spinMass_mono (G : Network V E) {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) (σ : V → C) :
    G.spinMass (fun _ ↦ t) σ ≤ G.spinMass (fun _ ↦ u) σ := by
  unfold Network.spinMass
  refine prod_le_prod₀ (fun e _ ↦ ?_) fun e _ ↦ ?_ <;> split <;> linarith

/-- Dropping interactions only decreases the Potts weight. -/
theorem spinMass_comp_le {G : Network V E} {H : Network V' E'} (f : V → V') (i : E ↪ E')
    (hs : ∀ e, H.src (i e) = f (G.src e)) (hd : ∀ e, H.dst (i e) = f (G.dst e)) {t : ℝ}
    (ht : 0 ≤ t) (σ : V' → C) :
    G.spinMass (fun _ ↦ t) (σ ∘ f) ≤ H.spinMass (fun _ ↦ t) σ := by
  let w (e : E') : ℝ := (if σ (H.src e) = σ (H.dst e) then t else 0) + 1
  have hw (e : E') : 1 ≤ w e := le_add_of_nonneg_left (by split <;> simp [ht])
  calc
    _ = ∏ e ∈ univ.map i, w e := by
      simp only [Network.spinMass, prod_map, w, hs, hd, Function.comp_apply]
    _ = ∏ e, if e ∈ univ.map i then w e else 1 := by
      rw [prod_ite_mem, univ_inter]
    _ ≤ ∏ e, w e := by
      refine prod_le_prod₀ (fun e _ ↦ ?_) fun e _ ↦ ?_ <;> split
      · exact zero_le_one.trans (hw e)
      · exact zero_le_one
      · exact le_rfl
      · exact hw e

/-- Disjoint copies of a network. -/
def copies (I : Type*) (G : Network V E) : Network (I × V) (I × E) :=
  ⟨fun e ↦ (e.1, G.src e.2), fun e ↦ (e.1, G.dst e.2)⟩

variable [Fintype V] [Fintype V'] [Fintype C] [DecidableEq V] [DecidableEq V'] [DecidableEq I]

/-- The partition sum of an embedded network is at most that of the whole network. -/
theorem spinSum_le [Nonempty C] {G : Network V E} {H : Network V' E'} (f : V ↪ V') (i : E ↪ E')
    (hs : ∀ e, H.src (i e) = f (G.src e)) (hd : ∀ e, H.dst (i e) = f (G.dst e)) {t : ℝ}
    (ht : 0 ≤ t) : ∑ σ : V → C, G.spinMass (fun _ ↦ t) σ ≤
      ∑ σ : V' → C, H.spinMass (fun _ ↦ t) σ := by
  let c : C := Classical.arbitrary C
  have hext (σ : V → C) : Function.extend f σ (fun _ ↦ c) ∘ f = σ :=
    funext fun x ↦ f.injective.extend_apply σ _ x
  let j : (V → C) ↪ (V' → C) := ⟨fun σ ↦ Function.extend f σ fun _ ↦ c, fun σ τ h ↦ by
    rw [← hext σ, ← hext τ]
    exact congrArg (· ∘ f) h⟩
  calc
    _ = ∑ σ ∈ univ.map j, G.spinMass (fun _ ↦ t) (σ ∘ f) := by
      rw [sum_map]
      exact sum_congr rfl fun σ _ ↦ congrArg _ (hext σ).symm
    _ ≤ ∑ σ ∈ univ.map j, H.spinMass (fun _ ↦ t) σ :=
      sum_le_sum fun σ _ ↦ spinMass_comp_le f i hs hd ht σ
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ ↦
      zero_le_one.trans (one_le_spinMass H ht σ)

theorem spinSum_copies (G : Network V E) (t : ℝ) :
    ∑ σ : I × V → C, (copies I G).spinMass (fun _ ↦ t) σ =
      (∑ σ : V → C, G.spinMass (fun _ ↦ t) σ) ^ Fintype.card I := by
  have h (σ : I × V → C) : (copies I G).spinMass (fun _ ↦ t) σ =
      ∏ i, G.spinMass (fun _ ↦ t) (Equiv.curry I V C σ i) := by
    unfold Network.spinMass
    rw [Fintype.prod_prod_type]
    rfl
  rw [sum_congr rfl fun σ _ ↦ h σ,
    (Equiv.curry I V C).sum_comp fun τ ↦ ∏ i, G.spinMass (fun _ ↦ t) (τ i), ← card_univ,
    ← prod_const, prod_univ_sum, Fintype.piFinset_univ]

end Spins

section Tiling
variable {d l m : ℕ}

theorem card_box (d l : ℕ) : #(box d l) = (2 * l + 1) ^ d := by
  rw [box, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

theorem box_pos (d l : ℕ) : (0 : ℝ) < #(box d l) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨0, zero_mem_box d l⟩)

theorem inner_eq (hl : 0 < l) : inner d l = box d (l - 1) := by
  ext x
  rw [mem_inner, mem_box]
  exact forall_congr' fun i ↦ by omega

theorem card_bonds_le (d l : ℕ) : #(bonds d l) ≤ d * #(box d l) :=
  (card_filter_le _ _).trans_eq (by simp)

/-- Number of translates of the box of radius `l` along one side of the box of radius `m`. -/
def tiles (l m : ℕ) : ℕ := (2 * m + 1) / (2 * l + 1)

/-- Position of a site of one of the translates. -/
def tile (l m : ℕ) (p : (Fin d → Fin (tiles l m)) × Site d) : Site d :=
  fun i ↦ -m + (2 * l + 1) * (p.1 i : ℕ) + l + p.2 i

theorem tile_mem (j : Fin d → Fin (tiles l m)) {x : Site d} (hx : x ∈ box d l) :
    tile l m (j, x) ∈ box d m := mem_box.mpr fun i ↦ by
  have h := mem_box.mp hx i
  have hj : (2 * l + 1) * ((j i : ℕ) + 1) ≤ 2 * m + 1 :=
    (Nat.mul_le_mul_left _ (j i).2).trans (Nat.mul_div_le _ _)
  have hj' : (2 * l + 1 : ℤ) * ((j i : ℕ) + 1) ≤ 2 * m + 1 := by exact_mod_cast hj
  have hj0 : (0 : ℤ) ≤ (2 * l + 1) * (j i : ℕ) := by positivity
  rw [mul_add, mul_one] at hj'
  change (-(m : ℤ) + (2 * l + 1) * (j i : ℕ) + l + x i).natAbs ≤ m
  omega

theorem tile_injective {j k : Fin d → Fin (tiles l m)} {x y : Site d} (hx : x ∈ box d l)
    (hy : y ∈ box d l) (h : tile l m (j, x) = tile l m (k, y)) : j = k ∧ x = y := by
  have hi (i : Fin d) : (j i : ℕ) = k i ∧ x i = y i := by
    have h₁ : -(m : ℤ) + (2 * l + 1) * (j i : ℕ) + l + x i =
      -m + (2 * l + 1) * (k i : ℕ) + l + y i := congrFun h i
    have h₂ := mem_box.mp hx i
    have h₃ := mem_box.mp hy i
    have h₄ : (2 * l + 1 : ℤ) ∣ y i - x i := ⟨(j i : ℕ) - (k i : ℕ), by rw [mul_sub]; omega⟩
    have h₅ := Int.eq_zero_of_abs_lt_dvd h₄ (by rw [abs_lt]; constructor <;> omega)
    have h₆ : (2 * l + 1 : ℤ) * (j i : ℕ) = (2 * l + 1) * (k i : ℕ) := by omega
    exact ⟨by exact_mod_cast mul_left_cancel₀ (by omega) h₆, by omega⟩
  exact ⟨funext fun i ↦ Fin.ext (hi i).1, funext fun i ↦ (hi i).2⟩

theorem tile_add_dir (j : Fin d → Fin (tiles l m)) (x : Site d) (i : Fin d) :
    tile l m (j, x + dir i) = tile l m (j, x) + dir i :=
  funext fun k ↦ (add_assoc _ (x k) (dir i k)).symm

/-- Disjoint translates bound the partition sum of a large free box from below. -/
theorem spinSum_pow_le {C : Type*} [Fintype C] [Nonempty C] (d l m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ σ : box d l → C, (freeNet d l).spinMass (fun _ ↦ t) σ) ^ tiles l m ^ d ≤
      ∑ σ : box d m → C, (freeNet d m).spinMass (fun _ ↦ t) σ := by
  have hcard : Fintype.card (Fin d → Fin (tiles l m)) = tiles l m ^ d := by simp
  rw [← hcard, ← spinSum_copies]
  let f : (Fin d → Fin (tiles l m)) × box d l ↪ box d m :=
    ⟨fun p ↦ ⟨tile l m (p.1, p.2.1), tile_mem p.1 p.2.2⟩, fun p r h ↦ by
      obtain ⟨h₁, h₂⟩ := tile_injective p.2.2 r.2.2 (congrArg Subtype.val h)
      exact Prod.ext h₁ (Subtype.ext h₂)⟩
  let i : (Fin d → Fin (tiles l m)) × bonds d l ↪ bonds d m :=
    ⟨fun p ↦ ⟨(p.2.1.1, tile l m (p.1, p.2.1.2)), mem_bonds.mpr
      ⟨tile_mem p.1 (mem_bonds.mp p.2.2).1, by
        rw [← tile_add_dir]
        exact tile_mem p.1 (mem_bonds.mp p.2.2).2⟩⟩, fun p r h ↦ by
      obtain ⟨h₀, h⟩ := Prod.mk.inj (congrArg Subtype.val h)
      obtain ⟨h₁, h₂⟩ := tile_injective (mem_bonds.mp p.2.2).1 (mem_bonds.mp r.2.2).1 h
      exact Prod.ext h₁ (Subtype.ext (Prod.ext h₀ h₂))⟩
  exact spinSum_le f i (fun _ ↦ rfl) (fun e ↦ Subtype.ext (tile_add_dir _ _ _).symm) ht

theorem tendsto_side : Tendsto (fun m : ℕ ↦ (2 * m + 1 : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)

/-- The translates fill all but a vanishing fraction of a large box. -/
theorem tiles_ratio (d l : ℕ) : Tendsto (fun m ↦
    (tiles l m ^ d : ℕ) * (#(box d l) : ℝ) / #(box d m)) atTop (𝓝 1) := by
  have h := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
    (tendsto_side.atTop_div_const (show (0 : ℝ) < 2 * l + 1 by positivity))
  have h' := h.pow d
  rw [one_pow] at h'
  refine h'.congr fun m ↦ ?_
  have hf : ⌊(2 * m + 1 : ℝ) / (2 * l + 1)⌋₊ = tiles l m := by
    have := Nat.floor_div_eq_div (K := ℝ) (2 * m + 1) (2 * l + 1)
    push_cast at this
    exact this
  simp only [Function.comp_apply, hf, card_box]
  push_cast
  rw [← mul_pow, ← div_pow]
  congr 1
  field_simp

/-- Boxes whose radii differ by a constant have comparable volumes. -/
theorem box_ratio (d r : ℕ) : Tendsto (fun l ↦ (#(box d (l - r)) : ℝ) / #(box d l)) atTop
    (𝓝 1) := by
  have h : Tendsto (fun l : ℕ ↦ (1 - 2 * r / (2 * l + 1) : ℝ) ^ d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_side.const_div_atTop (2 * r : ℝ))).pow d
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop r] with l hl
  rw [card_box, card_box]
  push_cast [Nat.cast_sub hl]
  rw [← div_pow]
  congr 1
  field_simp
  ring

end Tiling

section FreePressure
variable {d q : ℕ} [NeZero q] {β : ℝ}

theorem spinSum_pos (d q l : ℕ) [NeZero q] (β : ℝ) :
    1 ≤ ∑ σ : box d l → Fin q, (freeNet d l).spinMass (fun _ ↦ act β) σ := by
  let σ : box d l → Fin q := fun _ ↦ 0
  exact (one_le_spinMass _ (act_nonneg β) σ).trans (single_le_sum
    (fun σ _ ↦ zero_le_one.trans (one_le_spinMass _ (act_nonneg β) σ)) (mem_univ σ))

theorem boxPressure_le (d q l : ℕ) [NeZero q] (β : ℝ) :
    boxPressure d q β l ≤ Real.log q + d * Real.log (act β + 1) := by
  have ha := act_nonneg β
  rw [boxPressure, div_le_iff₀ (box_pos d l)]
  have hq : (0 : ℝ) < q := zero_lt_one.trans_le (one_le_cast q)
  have hsum : ∑ σ : box d l → Fin q, (freeNet d l).spinMass (fun _ ↦ act β) σ ≤
      q ^ #(box d l) * (act β + 1) ^ (d * #(box d l)) := by
    calc
      _ ≤ ∑ _σ : box d l → Fin q, (act β + 1) ^ (d * #(box d l)) := by
        refine sum_le_sum fun σ _ ↦ (spinMass_le _ ha σ).trans
          (pow_le_pow_right₀ (by linarith) ?_)
        rw [Fintype.card_coe]
        exact card_bonds_le d l
      _ = _ := by simp
  refine (Real.log_le_log (zero_lt_one.trans_le (spinSum_pos d q l β)) hsum).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Superadditivity of the logarithm of the free partition sum. -/
theorem boxPressure_tile (d q l m : ℕ) [NeZero q] (β : ℝ) :
    (tiles l m ^ d : ℕ) * (#(box d l) : ℝ) / #(box d m) * boxPressure d q β l ≤
      boxPressure d q β m := by
  have h := Real.log_le_log (by have := spinSum_pos d q l β; positivity)
    (spinSum_pow_le (C := Fin q) d l m (act_nonneg β))
  rw [Real.log_pow] at h
  rw [boxPressure, boxPressure, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _
    (box_pos d l).ne']
  exact div_le_div_of_nonneg_right h (box_pos d m).le

/-- The free pressures converge to their supremum, for every coupling. -/
theorem boxPressure_tendsto_iSup (d q : ℕ) [NeZero q] (β : ℝ) :
    Tendsto (fun l ↦ boxPressure d q β l) atTop (𝓝 (⨆ l, boxPressure d q β l)) := by
  have hb : BddAbove (Set.range fun l ↦ boxPressure d q β l) :=
    ⟨_, by rintro _ ⟨l, rfl⟩; exact boxPressure_le d q l β⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦
    Eventually.of_forall fun l ↦ (le_ciSup hb l).trans_lt ha⟩
  obtain ⟨l, hl⟩ := exists_lt_of_lt_ciSup ha
  have h := (tiles_ratio d l).mul_const (boxPressure d q β l)
  rw [one_mul] at h
  exact (h.eventually_const_lt hl).mono fun m hm ↦ hm.trans_le (boxPressure_tile d q l m β)

theorem pressure_tendsto (d q : ℕ) [NeZero q] (β : ℝ) :
    Tendsto (fun l ↦ boxPressure d q β l) atTop (𝓝 (pressure d q β)) :=
  tendsto_nhds_limUnder ⟨_, boxPressure_tendsto_iSup d q β⟩

theorem boxPressure_mono (d q l : ℕ) [NeZero q] : Monotone fun β ↦ boxPressure d q β l :=
  fun β _ h ↦ div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (spinSum_pos d q l β))
      (sum_le_sum fun σ _ ↦ spinMass_mono _ (act_nonneg β) (act_mono h) σ)) (box_pos d l).le

theorem pressure_mono (d q : ℕ) [NeZero q] : Monotone (pressure d q) := fun β β' h ↦
  le_of_tendsto_of_tendsto' (pressure_tendsto d q β) (pressure_tendsto d q β')
    fun l ↦ boxPressure_mono d q l h

end FreePressure

section Clusters
variable {V E : Type*} [Fintype V] [Fintype E] {t u q : ℝ}

/-- Random-cluster partition sum at constant activity. -/
def bondSum (G : Network V E) (q t : ℝ) : ℝ := ∑ A, G.fkMass (fun _ ↦ t) q A

theorem bondSum_pos (G : Network V E) (ht : 0 ≤ t) (hq : 0 < q) : 0 < bondSum G q t :=
  (G.fk (fun _ ↦ t) (fun _ ↦ ht) q hq).pos

/-- The mean number of open edges is a subgradient of the logarithm of the partition sum in
the logarithm of the activity. -/
theorem open_mul_le (G : Network V E) (ht : 0 < t) (hu : 0 < u) (hq : 0 < q) :
    ((G.fk (fun _ ↦ t) (fun _ ↦ ht.le) q hq).expect fun A ↦ (#A : ℝ)) *
      (Real.log u - Real.log t) ≤ Real.log (bondSum G q u) - Real.log (bondSum G q t) := by
  let μ := G.fk (fun _ ↦ t) (fun _ ↦ ht.le) q hq
  let c := Real.log u - Real.log t
  let m := μ.expect fun A ↦ (#A : ℝ)
  have hexp : bondSum G q u = bondSum G q t * μ.expect fun A ↦ Real.exp (c * #A) := by
    have htot : μ.total = bondSum G q t := rfl
    rw [Weight.expect, htot, smul_eq_mul, mul_inv_cancel_left₀ (bondSum_pos G ht.le hq).ne']
    refine sum_congr rfl fun A _ ↦ ?_
    change _ = G.fkMass _ q A * _
    rw [fkMass_const, fkMass_const, mul_comm c, Real.exp_nat_mul,
      show c = Real.log (u / t) from (Real.log_div hu.ne' ht.ne').symm,
      Real.exp_log (by positivity), div_pow]
    field_simp
  have hjensen : Real.exp (c * m) ≤ μ.expect fun A ↦ Real.exp (c * #A) := by
    have hpoint (A : Finset E) :
        Real.exp (c * m) * (1 - c * m) + Real.exp (c * m) * c * #A ≤ Real.exp (c * #A) := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c * #A - c * m))
        (Real.exp_pos (c * m)).le
      rw [← Real.exp_add, add_sub_cancel] at h
      linarith
    refine le_trans (le_of_eq ?_) (μ.expect_mono hpoint)
    rw [Weight.expect_add, Weight.expect_const]
    have := μ.expect_smul (Real.exp (c * m) * c) fun A ↦ (#A : ℝ)
    simp only [smul_eq_mul] at this
    rw [this]
    ring
  rw [le_sub_iff_add_le, hexp,
    Real.log_mul (bondSum_pos G ht.le hq).ne' ((Real.exp_pos _).trans_le hjensen).ne',
    add_comm]
  refine add_le_add_right ?_ _
  rw [Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hjensen), mul_comm]
  exact hjensen

end Clusters

section Wired
variable {d q l : ℕ} [NeZero q] {β t : ℝ}

theorem spinSum_eq (d q l : ℕ) [NeZero q] (t : ℝ) :
    ∑ σ : box d l → Fin q, (freeNet d l).spinMass (fun _ ↦ t) σ = bondSum (freeNet d l) q t := by
  rw [Network.partition]
  simp only [Fintype.card_fin]
  rfl

theorem boxPressure_eq (d q l : ℕ) [NeZero q] (β : ℝ) :
    boxPressure d q β l = Real.log (bondSum (freeNet d l) q (act β)) / #(box d l) := by
  rw [boxPressure, spinSum_eq]

/-- Logarithm of the wired partition sum per site. -/
def wiredPressure (d q : ℕ) [NeZero q] (β : ℝ) (l : ℕ) : ℝ :=
  Real.log (bondSum (wiredNet d l) q (act β)) / #(box d l)

theorem collapse_surjective (hd : 0 < d) (l : ℕ) :
    Function.Surjective fun x : box d l ↦ collapse d l x.1 := by
  intro u
  cases u with
  | none =>
    refine ⟨⟨fun _ ↦ l, mem_box.mpr fun _ ↦ by simp⟩, collapse_none.mpr fun h ↦ ?_⟩
    simpa using mem_inner.mp h ⟨0, hd⟩
  | some z => exact ⟨⟨z.1, (mem_filter.mp z.2).1⟩, collapse_some z.2⟩

theorem wired_count_le (hd : 0 < d) (A : Finset (bonds d l)) :
    (wiredNet d l).count A ≤ (freeNet d l).count A :=
  count_le_of_surjective (fun x : box d l ↦ collapse d l x.1) (collapse_surjective hd l)
    fun _ he ↦ (wiredNet d l).edge_linked A he

theorem free_count_le (A : Finset (bonds d l)) :
    (freeNet d l).count A ≤ (wiredNet d l).count A + (#(box d l) - #(inner d l)) := by
  have h := count_hom (freeNet d l) (wiredNet d l) (fun x ↦ collapse d l x.1) (A := A) (C := ∅)
    (B := ∅) (D := A) (by simp) fun e he ↦ .inr ⟨e, he, rfl, rfl⟩
  rw [Network.count_empty, Network.count_empty, Fintype.card_option, Fintype.card_coe,
    Fintype.card_coe] at h
  have := card_filter_le (box d l) fun x ↦ ∀ i, (x i).natAbs < l
  change #(inner d l) ≤ _ at this
  omega

theorem wired_bondSum_le (hd : 0 < d) (ht : 0 ≤ t) :
    bondSum (wiredNet d l) q t ≤ bondSum (freeNet d l) q t := sum_le_sum fun A _ ↦ by
  rw [fkMass_const, fkMass_const]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_cast q) (wired_count_le hd A))
    (pow_nonneg ht _)

theorem free_bondSum_le (ht : 0 ≤ t) : bondSum (freeNet d l) q t ≤
    q ^ (#(box d l) - #(inner d l)) * bondSum (wiredNet d l) q t := by
  rw [bondSum, bondSum, mul_sum]
  refine sum_le_sum fun A _ ↦ ?_
  rw [fkMass_const, fkMass_const, mul_left_comm, ← pow_add, add_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_cast q) (free_count_le A))
    (pow_nonneg ht _)

/-- The wired pressures have the same limit as the free ones. -/
theorem wiredPressure_tendsto (hd : 0 < d) (q : ℕ) [NeZero q] (β : ℝ) :
    Tendsto (fun l ↦ wiredPressure d q β l) atTop (𝓝 (pressure d q β)) := by
  have hq : (0 : ℝ) < q := zero_lt_one.trans_le (one_le_cast q)
  have ha := act_nonneg β
  have hrim : Tendsto (fun l ↦ boxPressure d q β l -
      (1 - (#(box d (l - 1)) : ℝ) / #(box d l)) * Real.log q) atTop (𝓝 (pressure d q β)) := by
    simpa using (pressure_tendsto d q β).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (box_ratio d 1)).mul_const (Real.log q))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrim (pressure_tendsto d q β) ?_
    (Eventually.of_forall fun l ↦ ?_)
  · filter_upwards [eventually_gt_atTop 0] with l hl
    have h := Real.log_le_log (bondSum_pos (freeNet d l) ha hq)
      (free_bondSum_le (d := d) (l := l) (q := q) ha)
    have hin : #(inner d l) = #(box d (l - 1)) := by rw [inner_eq hl]
    rw [Real.log_mul (by positivity) (bondSum_pos (wiredNet d l) ha hq).ne', Real.log_pow,
      hin, Nat.cast_sub (card_le_card fun x hx ↦ mem_box.mpr fun i ↦
        (mem_box.mp hx i).trans (Nat.sub_le _ _))] at h
    have hb := box_pos d l
    rw [boxPressure_eq, wiredPressure, sub_le_iff_le_add, div_add' _ _ _ hb.ne',
      div_le_div_iff_of_pos_right hb]
    refine h.trans_eq ?_
    field_simp
    ring
  · rw [boxPressure_eq]
    exact div_le_div_of_nonneg_right (Real.log_le_log (bondSum_pos _ ha hq)
      (wired_bondSum_le hd ha)) (box_pos d l).le

end Wired

end StatMech.Cubic.Volume
