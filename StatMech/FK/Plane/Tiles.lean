module

public import StatMech.FK.Continuity.TwoLarge
public import StatMech.FK.Plane.Arm
public import StatMech.FK.Plane.Constants

/-!
# Two large clusters near a point

In a finite set `D` the probability that two different clusters with at least `m` points meet the
box around `z` is of order `1 / √m` on average over `z` (`exists_sum_split_le`). The bound uses the
tile estimate of the library for the disjoint boxes around the points of a residue class.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
open StatMech.Network
namespace StatMech.FKDomain

variable {J : Sym2 Pt → ℝ≥0} {F D : Finset Pt} {q : ℝ} {hq : 1 ≤ q} {m : ℕ}

/-- The cluster of `x` in `D` has at least `m` points. -/
def Wide (m : ℕ) (D : Finset Pt) (x : Pt) (ω : Finset (Sym2 Pt)) : Prop :=
  m ≤ #{y ∈ D | Conn D ω x y}

/-- Two different clusters in `D` with at least `m` points meet `S` and `T`, respectively. -/
def Split (m : ℕ) (D : Finset Pt) (S T : Set Pt) (ω : Finset (Sym2 Pt)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ T, x ∈ D ∧ y ∈ D ∧ Wide m D x ω ∧ Wide m D y ω ∧ ¬ Conn D ω x y

theorem Split.mono {S S' T T' : Set Pt} {ω : Finset (Sym2 Pt)} (hS : S ⊆ S') (hT : T ⊆ T')
    (h : Split m D S T ω) : Split m D S' T' ω := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, hS hx, y, hT hy, h⟩

theorem linked_iff_conn {A : Finset D.sym2} {x y : D} :
    (boxNet D).Linked A x y ↔ Conn D (toPairs A) x y := by
  refine linked_iff (A := A) (S := (D : Set Pt)) fun e ↦ ?_
  exact ⟨fun he ↦ ⟨he, Subtype.property _, Subtype.property _⟩, And.left⟩

theorem large_iff {A : Finset D.sym2} {x : D} :
    (boxNet D).Large (fun _ ↦ 1) m A x ↔ Wide m D x (toPairs A) := by
  rw [Large, Wide, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
  refine iff_of_eq (congrArg _ (card_bij (fun y _ ↦ y.val) (fun y hy ↦ ?_)
    (fun y _ y' _ h ↦ Subtype.ext h) fun y hy ↦ ?_))
  · exact mem_filter.mpr ⟨y.property, linked_iff_conn.mp (mem_filter.mp hy).2⟩
  · obtain ⟨hyD, hy⟩ := mem_filter.mp hy
    exact ⟨⟨y, hyD⟩, mem_filter.mpr ⟨mem_univ _, linked_iff_conn.mpr hy⟩, rfl⟩

theorem pr_split (S T : Set Pt) : pr J hq D (Split m D S T) =
    chance (freeBox J q (zero_lt_one.trans_le hq) D) ((boxNet D).TwoLarge (fun _ ↦ 1) m
      {x | x.val ∈ S} {y | y.val ∈ T}) := by
  change chance _ (fun A ↦ Split m D S T (toPairs A)) = _
  refine congrArg (chance _) (funext fun A ↦ propext ?_)
  constructor
  · rintro ⟨x, hx, y, hy, hxD, hyD, h₁, h₂, h₃⟩
    exact ⟨⟨x, hxD⟩, hx, ⟨y, hyD⟩, hy, large_iff.mpr h₁, large_iff.mpr h₂,
      fun h ↦ h₃ (linked_iff_conn.mp h)⟩
  · rintro ⟨x, hx, y, hy, h₁, h₂, h₃⟩
    exact ⟨x, hx, y, hy, x.property, y.property, large_iff.mp h₁, large_iff.mp h₂,
      fun h ↦ h₃ (linked_iff_conn.mpr h)⟩

/-- A long connection has many points. -/
theorem wide_of_conn {L n : ℕ} {ω : Finset (Sym2 Pt)} (hω : Short L ω) (hL : 1 ≤ L) {x x' : Pt}
    (h : Conn D ω x x') (hx : x ∈ D) {i : Fin 2} (hi : (n * L : ℤ) ≤ |x' i - x i|) :
    Wide n D x ω := by
  obtain ⟨σ, hσ, hi⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (n * L : ℤ) ≤ σ * (x' i - x i) := by
    rcases abs_cases (x' i - x i) with h₁ | h₁
    · exact ⟨1, .inl rfl, by omega⟩
    · exact ⟨-1, .inr rfl, by omega⟩
  let T : Finset Pt := {y ∈ D | Conn D ω x y}
  have hL₀ : (0 : ℤ) < L := by exact_mod_cast hL
  have key : range n ⊆ T.image fun y ↦ (σ * (y i - x i) / L).toNat := by
    intro j hj
    have hj : (j : ℤ) + 1 ≤ n := by exact_mod_cast mem_range.mp hj
    obtain ⟨y, hy, h₁, h₂⟩ : ∃ y, Conn D ω x y ∧ (j * L : ℤ) ≤ σ * (y i - x i) ∧
        σ * (y i - x i) < j * L + L := by
      rcases Nat.eq_zero_or_pos j with rfl | hj₀
      · refine ⟨x, .refl, ?_, ?_⟩ <;> rw [sub_self, mul_zero] <;> push_cast <;> omega
      · have hj₁ : (0 : ℤ) < j * L := by positivity
        have h₃ : (j * L : ℤ) + L ≤ n * L := by nlinarith
        rcases h.exists_exit (S' := {y | σ * (y i - x i) < j * L})
          (by change σ * (x i - x i) < j * L; rw [sub_self, mul_zero]; exact hj₁) with
          h₄ | ⟨a, b, h₄, ha, hb, hb', hab⟩
        · have h₅ : σ * (x' i - x i) < j * L := (h₄.mem ⟨hx, by
            change σ * (x i - x i) < j * L
            rw [sub_self, mul_zero]
            exact hj₁⟩).2
          omega
        · have h₈ := h₄.mem ⟨hx, by
            change σ * (x i - x i) < j * L
            rw [sub_self, mul_zero]
            exact hj₁⟩
          have h₅ : σ * (a i - x i) < j * L := h₈.2
          have h₆ : (j * L : ℤ) ≤ σ * (b i - x i) := not_lt.mp hb'
          have h₇ := abs_le.mp (hω a b hab i)
          refine ⟨b, (h₄.mono Set.inter_subset_left subset_rfl).tail ⟨h₈.1, hb, hab⟩, h₆, ?_⟩
          rcases hσ with rfl | rfl <;> omega
    refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy.mem hx, hy⟩, ?_⟩
    have h₃ : σ * (y i - x i) / L = j := by
      rw [Int.ediv_eq_iff_of_pos hL₀]
      constructor <;> linarith
    rw [h₃, Int.toNat_natCast]
  exact (card_range n).symm.trans_le ((card_le_card key).trans card_image_le)

theorem exists_lower (hF : FiniteRange J F) :
    ∃ j₀ : ℝ≥0, 0 < j₀ ∧ ∀ x y, J s(x, y) ≠ 0 → j₀ ≤ J s(x, y) := by
  rcases (F.filter fun u ↦ J s(0, u) ≠ 0).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x y hxy ↦ ?_⟩
    have h₁ : y - x ∈ F.filter fun u ↦ J s(0, u) ≠ 0 :=
      mem_filter.mpr ⟨hF.mem_of_ne hxy, by rwa [← hF.eq_zero]⟩
    rw [h] at h₁
    exact absurd h₁ (notMem_empty _)
  · obtain ⟨u, hu, hmin⟩ := exists_min_image _ (fun u ↦ J s(0, u)) h
    refine ⟨J s(0, u), pos_iff_ne_zero.mpr (mem_filter.mp hu).2, fun x y hxy ↦ ?_⟩
    rw [hF.eq_zero x y] at hxy ⊢
    exact hmin _ (mem_filter.mpr ⟨hF.supp _ hxy, hxy⟩)

/-- The part of the box around `z` that is connected to `z` inside this box. -/
def tile (J : Sym2 Pt → ℝ≥0) (R : ℕ) (z : Pt) : Finset Pt :=
  (box z R).filter fun y ↦
    Relation.ReflTransGen (fun a b ↦ a ∈ box z R ∧ b ∈ box z R ∧ 0 < J s(a, b)) z y

theorem exists_tile (hF : FiniteRange J F)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (w : ℕ) :
    ∃ R, ∀ z, box z w ⊆ tile J R z := by
  obtain ⟨R, hR⟩ := exists_radius_box hconn w
  refine ⟨R + w, fun z y hy ↦ mem_filter.mpr ⟨box_mono (by omega) hy, ?_⟩⟩
  have hbox {a : Pt} (ha : a ∈ box 0 R) : a + z ∈ box z (R + w) := mem_box.mpr fun i ↦ by
    have h₁ := mem_box.mp ha i
    rw [Pi.zero_apply, sub_zero] at h₁
    rw [Pi.add_apply, add_sub_cancel_right]
    push_cast
    omega
  have h₁ : Relation.ReflTransGen (fun a b ↦ a ∈ box z (R + w) ∧ b ∈ box z (R + w) ∧
      0 < J s(a, b)) (0 + z) (y - z + z) := (hR (y - z) (mem_box.mpr fun i ↦ by
    have h₂ := mem_box.mp hy i
    rwa [Pi.zero_apply, sub_zero, Pi.sub_apply])).lift (p := fun a b ↦ a ∈ box z (R + w) ∧
      b ∈ box z (R + w) ∧ 0 < J s(a, b)) (· + z) fun a b h ↦
        ⟨hbox h.1, hbox h.2.1, by rw [hF.inv]; exact h.2.2⟩
  rwa [zero_add, sub_add_cancel] at h₁

/-- The couplings inside the tile. -/
def tileEdges (J : Sym2 Pt → ℝ≥0) (R : ℕ) (D : Finset Pt) (z : Pt) : Finset D.sym2 :=
  univ.filter fun e ↦ J e ≠ 0 ∧ ((boxNet D).src e).val ∈ tile J R z ∧
    ((boxNet D).dst e).val ∈ tile J R z

theorem tile_linked {R : ℕ} {z : Pt} (hz : box z R ⊆ D) {x y : D} (hx : x.val ∈ tile J R z)
    (hy : y.val ∈ tile J R z) : (boxNet D).Linked (tileEdges J R D z) x y := by
  let A : Finset D.sym2 := univ.filter fun e ↦ J e ≠ 0
  rw [linked_iff (A := A) (S := tile J R z) fun e ↦ by
    rw [tileEdges, mem_filter, mem_filter]
    tauto]
  have key {y : Pt} (hy : y ∈ tile J R z) : Conn (tile J R z) (toPairs A) z y := by
    obtain ⟨-, h⟩ := mem_filter.mp hy
    clear hy
    induction h with
    | refl => exact .refl
    | @tail a b h₁ h₂ ih =>
      refine ih.tail ⟨mem_coe.mpr (mem_filter.mpr ⟨h₂.1, h₁⟩),
        mem_coe.mpr (mem_filter.mpr ⟨h₂.2.1, h₁.tail h₂⟩), mem_toPairs.mpr
          ⟨mk_mem_sym2_iff.mpr ⟨hz h₂.1, hz h₂.2.1⟩, mem_filter.mpr ⟨mem_univ _, h₂.2.2.ne'⟩⟩⟩
  exact (key hx).symm.trans (key hy)

theorem card_tileEdges_le (R : ℕ) (z : Pt) :
    #(tileEdges J R D z) ≤ #((box 0 R).sym2) := by
  rw [card_sym2, card_box, ← card_box z R, ← card_sym2]
  refine card_le_card_of_injOn (fun e ↦ e.val) (fun e he ↦ ?_) fun e _ e' _ h ↦ Subtype.ext h
  obtain ⟨-, -, h₁, h₂⟩ := mem_filter.mp he
  change e.val ∈ (box z R).sym2
  rw [← ends_eq e.val]
  exact (mk_mem_sym2_iff.mpr ⟨(mem_filter.mp h₁).1, (mem_filter.mp h₂).1⟩)

/-- **Two large clusters near a point**, on average over the point. -/
theorem exists_sum_split_le (hF : FiniteRange J F)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q) (w : ℕ) :
    ∃ C : ℕ, ∀ (D Z : Finset Pt), (∀ z ∈ Z, box z C ⊆ D) → ∀ m : ℕ, 0 < m →
      ∑ z ∈ Z, pr J hq D (Split m D (box z w) (box z w)) ≤ C * #D / √m := by
  have hq₀ := zero_lt_one.trans_le hq
  obtain ⟨R, hR⟩ := exists_tile hF hconn w
  obtain ⟨j₀, hj₀, hj⟩ := exists_lower hF
  set a : ℝ := Real.exp j₀ - 1
  have ha : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr hj₀)
  set ρ : ℝ := (a / (a + q)) ^ #((box 0 R).sym2)
  have hρ₀ : 0 < ρ := by positivity
  set P : ℕ := 2 * R + 1
  obtain ⟨C, hC⟩ := exists_nat_ge (P ^ 2 * (2 / ρ))
  refine ⟨R + C, fun D Z hZ m hm ↦ ?_⟩
  have hZ : ∀ z ∈ Z, box z R ⊆ D := fun z hz ↦ (box_mono (by omega)).trans (hZ z hz)
  let cls (z : Pt) : Pt := fun i ↦ z i % P
  have hcls : ∀ z ∈ Z, cls z ∈ rect 0 (P - 1) 0 (P - 1) := fun z _ ↦ by
    have h₁ (i) := Int.emod_nonneg (z i) (by omega : (P : ℤ) ≠ 0)
    have h₂ (i) := Int.emod_lt_of_pos (z i) (by omega : (0 : ℤ) < P)
    exact mem_rect.mpr ⟨h₁ 0, Int.le_sub_one_of_lt (h₂ 0), h₁ 1, Int.le_sub_one_of_lt (h₂ 1)⟩
  have key : ∀ k, ∑ z ∈ Z with cls z = k, pr J hq D (Split m D (box z w) (box z w)) ≤
      2 / ρ * (#D / √m) := by
    intro k
    let ι := {z // z ∈ Z.filter fun z ↦ cls z = k}
    let H (z : ι) : Finset D := univ.filter fun x ↦ x.val ∈ tile J R z.val
    have h₁ := sum_twoLarge_le (G := boxNet D) (v := fun e ↦ Real.exp (J e) - 1)
      (fun e ↦ act_nonneg J e) hq (ι := ι) (H := H) (T := fun z ↦ tileEdges J R D z.val)
      (fun z z' hzz ↦ disjoint_left.mpr fun x hx hx' ↦ hzz ?_) (fun z e he ↦ ?_)
      (fun z x hx y hy ↦ ?_) hm
    · rw [Fintype.card_coe] at h₁
      have h₂ : ∀ z : ι, ρ * pr J hq D (Split m D (box z.val w) (box z.val w)) ≤
          (∏ e ∈ tileEdges J R D z.val, (Real.exp (J e) - 1) / ((Real.exp (J e) - 1) + q)) *
            chance ((boxNet D).fk (fun e ↦ Real.exp (J e) - 1) (fun e ↦ act_nonneg J e) q hq₀)
              ((boxNet D).TwoLarge (fun _ ↦ 1) m (H z) (H z)) := fun z ↦ by
        refine mul_le_mul ?_ ?_ pr_nonneg (prod_nonneg fun e _ ↦
          div_nonneg (act_nonneg J e) (add_nonneg (act_nonneg J e) hq₀.le))
        · have h₃ : a / (a + q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          refine (pow_le_pow_of_le_one (by positivity) h₃
            (card_tileEdges_le (J := J) (D := D) R z.val)).trans ?_
          rw [← prod_const]
          refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun e he ↦ ?_
          have h₄ : a ≤ Real.exp (J e) - 1 := by
            refine sub_le_sub_right (Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr ?_)) 1
            have h₅ := (mem_filter.mp he).2.1
            rw [← ends_eq e.val] at h₅ ⊢
            exact hj _ _ h₅
          rw [div_le_div_iff₀ (by positivity) (by linarith)]
          nlinarith
        · rw [pr_split]
          refine chance_mono _ fun A ⟨x, hx, y, hy, h⟩ ↦ ⟨x, ?_, y, ?_, h⟩
          · exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hR z.val hx⟩)
          · exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hR z.val hy⟩)
      have h₃ := (sum_le_sum fun z _ ↦ h₂ z).trans h₁
      rw [← mul_sum] at h₃
      have h₄ : ∑ z ∈ Z with cls z = k, pr J hq D (Split m D (box z w) (box z w)) =
          ∑ z : ι, pr J hq D (Split m D (box z.val w) (box z.val w)) :=
        (sum_coe_sort _ fun z ↦ pr J hq D (Split m D (box z w) (box z w))).symm
      rw [h₄, div_mul_eq_mul_div, le_div_iff₀' hρ₀]
      refine h₃.trans_eq ?_
      ring
    · obtain ⟨-, h₂⟩ := mem_filter.mp hx
      obtain ⟨-, h₃⟩ := mem_filter.mp hx'
      have h₄ := (mem_filter.mp z.property).2.trans (mem_filter.mp z'.property).2.symm
      refine Subtype.ext (funext fun i ↦ ?_)
      have h₅ := abs_le.mp (mem_box.mp (mem_filter.mp h₂).1 i)
      have h₆ := abs_le.mp (mem_box.mp (mem_filter.mp h₃).1 i)
      have h₇ : z.val i % P = z'.val i % P := congrFun h₄ i
      have h₈ : (P : ℤ) ∣ z.val i - z'.val i := Int.ModEq.dvd h₇.symm
      have h₉ := Int.eq_zero_of_abs_lt_dvd h₈ (by rw [abs_lt]; omega)
      omega
    · obtain ⟨-, -, h₂, h₃⟩ := mem_filter.mp he
      exact ⟨mem_filter.mpr ⟨mem_univ _, h₂⟩, mem_filter.mpr ⟨mem_univ _, h₃⟩⟩
    · exact tile_linked (hZ _ (mem_filter.mp z.property).1) (mem_filter.mp hx).2
        (mem_filter.mp hy).2
  rw [← sum_fiberwise_of_maps_to hcls]
  refine (sum_le_sum fun k _ ↦ key k).trans ?_
  have h₁ : #(rect 0 ((P : ℤ) - 1) 0 (P - 1)) = P ^ 2 := by
    rw [card_rect, sq]
    congr 1 <;> omega
  rw [sum_const, nsmul_eq_mul, h₁, ← mul_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast
  have h₂ : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  linarith

end StatMech.FKDomain
