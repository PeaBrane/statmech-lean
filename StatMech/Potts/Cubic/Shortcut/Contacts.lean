module

public import StatMech.Potts.Cubic.Shortcut.Pattern
public import StatMech.Potts.Cubic.Torus

/-! # Leaves and their contacts with outside sites on the periodic cube -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Shortcut

/-- If the members of `K` are subsets of `T` in which positions differ by exactly two, there are
at most one empty set, `#T` singletons and `#T - 1` pairs. -/
theorem sum_allowed_le {E : Type*} {T : Finset E} (hT : T.Nonempty) {f : E → ℕ}
    (hf : Set.InjOn f T) {K : Finset (Finset E)} (hs : ∀ B ∈ K, B ⊆ T)
    (h2 : ∀ B ∈ K, ∀ x ∈ B, ∀ y ∈ B, f x < f y → f y = f x + 2) {t : ℝ} (ht : 0 ≤ t) :
    ∑ B ∈ K, t ^ #B ≤ 1 + #T * t + (#T - 1) * t ^ 2 := by
  let T' := T.filter fun x ↦ ∃ y ∈ T, f y = f x + 2
  let nxt : E → E := fun x ↦ if h : ∃ y ∈ T, f y = f x + 2 then h.choose else x
  have hn (x) (hx : x ∈ T') : nxt x ∈ T ∧ f (nxt x) = f x + 2 := by
    have h := (mem_filter.mp hx).2
    simp only [nxt, h, dite_true]
    exact h.choose_spec
  have hcard : #T' + 1 ≤ #T := by
    obtain ⟨m, hm, hmax⟩ := T.exists_max_image f hT
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h ↦ ?_⟩)
    obtain ⟨y, hy, hfy⟩ := (mem_filter.mp (h ▸ hm : m ∈ T')).2
    have := hmax y hy
    omega
  have hK : K ⊆ {∅} ∪ (T.image fun x ↦ {x}) ∪ T'.image fun x ↦ {x, nxt x} := by
    intro B hB
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x, hx, hmin⟩ := B.exists_min_image f hne
    have hxT := hs B hB hx
    by_cases h1 : B = {x}
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x, hxT, h1.symm⟩))
    have hz (z) (hz : z ∈ B) (hzx : z ≠ x) : f z = f x + 2 :=
      h2 B hB x hx z hz ((hmin z hz).lt_of_ne fun h ↦ hzx (hf hxT (hs B hB hz) h).symm)
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ B, y ≠ x := by
      by_contra! h
      exact h1 (eq_singleton_iff_unique_mem.mpr ⟨hx, h⟩)
    have hxT' : x ∈ T' := mem_filter.mpr ⟨hxT, y, hs B hB hy, hz y hy hyx⟩
    obtain ⟨hnT, hnf⟩ := hn x hxT'
    have hyn (z) (hzB : z ∈ B) (hzx : z ≠ x) : z = nxt x :=
      hf (hs B hB hzB) hnT ((hz z hzB hzx).trans hnf.symm)
    refine mem_union_right _ (mem_image.mpr ⟨x, hxT', ?_⟩)
    ext z
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact hx
      · exact hyn y hy hyx ▸ hy
    · exact fun hzB ↦ or_iff_not_imp_left.mpr (hyn z hzB)
  have hp (B : Finset E) : 0 ≤ t ^ #B := pow_nonneg ht _
  have hu (X Y : Finset (Finset E)) :
      ∑ B ∈ X ∪ Y, t ^ #B ≤ ∑ B ∈ X, t ^ #B + ∑ B ∈ Y, t ^ #B := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun B _ ↦ hp B)
  have hi (X : Finset E) (g : E → Finset E) (m : ℕ) (hg : ∀ x ∈ X, #(g x) = m) :
      ∑ B ∈ X.image g, t ^ #B ≤ #X * t ^ m := by
    calc ∑ B ∈ X.image g, t ^ #B = #(X.image g) * t ^ m := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun B hB ↦ ?_
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hB
          rw [hg x hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) (pow_nonneg ht _)
  have h3 := hi T (fun x ↦ {x}) 1 fun x _ ↦ card_singleton x
  have h4 := hi T' (fun x ↦ {x, nxt x}) 2 fun x hx ↦ card_pair fun h ↦ by
    have := (hn x hx).2
    rw [← h] at this
    omega
  have h5 : (#T' : ℝ) + 1 ≤ #T := by exact_mod_cast hcard
  calc _ ≤ _ := sum_le_sum_of_subset_of_nonneg hK fun B _ _ ↦ hp B
    _ ≤ (1 + #T * t ^ 1) + #T' * t ^ 2 := by
        refine (hu _ _).trans (add_le_add ((hu _ _).trans (add_le_add ?_ h3)) h4)
        simp
    _ ≤ _ := by nlinarith [sq_nonneg t]

variable {d N : ℕ}

section Geometry

theorem one_ne_zero_mod (h4 : 4 ≤ N) : (1 : ZMod N) ≠ 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  exact one_ne_zero

theorem shift_ne_zero (h4 : 4 ≤ N) (i : Fin d) : shift N i ≠ 0 := fun h ↦
  one_ne_zero_mod h4 (by simpa [shift] using congrFun h i)

theorem shift_injective (h4 : 4 ≤ N) : Function.Injective (shift N : Fin d → Torus d N) := by
  intro i j h
  by_contra hij
  exact one_ne_zero_mod h4 (by simpa [shift, hij] using congrFun h i)

theorem shift_add_ne_zero (h4 : 4 ≤ N) (i j : Fin d) : shift N i + shift N j ≠ 0 := by
  intro h
  have h1 := congrFun h i
  by_cases hij : i = j
  · subst hij
    have h2 : ((2 : ℕ) : ZMod N) = 0 := by
      simpa [shift, one_add_one_eq_two] using h1
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 N).mp h2)
    omega
  · exact one_ne_zero_mod h4 (by simpa [shift, hij] using h1)

/-- The edge `e` has ends `x` and `y`. -/
def Joins (e : Fin d × Torus d N) (x y : Torus d N) : Prop :=
  (torusNet d N).src e = x ∧ (torusNet d N).dst e = y ∨
    (torusNet d N).src e = y ∧ (torusNet d N).dst e = x

theorem openAdj_iff {A : Finset (Fin d × Torus d N)} {x y : Torus d N} :
    OpenAdj A x y ↔ ∃ e ∈ A, Joins e x y := by
  constructor
  · rintro ⟨i, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨i, z⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, .inl ⟨h, rfl⟩⟩
    · exact ⟨i, .inr ⟨h, rfl⟩⟩

theorem Joins.symm {e : Fin d × Torus d N} {x y : Torus d N} (h : Joins e x y) : Joins e y x :=
  Or.symm h

theorem Joins.unique (h4 : 4 ≤ N) {e f : Fin d × Torus d N} {x y : Torus d N} (he : Joins e x y)
    (hf : Joins f x y) : e = f := by
  obtain ⟨i, u⟩ := e
  obtain ⟨j, v⟩ := f
  have key (i j : Fin d) (x : Torus d N) : x + shift N i + shift N j ≠ x := fun h ↦
    shift_add_ne_zero h4 i j (by rwa [add_assoc, add_eq_left] at h)
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [torusNet] at h1 h2 <;> subst h1
  · rw [shift_injective h4 (add_left_cancel h2)]
  · exact absurd h2 (key i j u)
  · exact absurd h2 (key i j u)
  · rw [shift_injective h4 (add_left_cancel h2)]

theorem torus_loopless (h4 : 4 ≤ N) (e : Fin d × Torus d N) :
    (torusNet d N).src e ≠ (torusNet d N).dst e := fun h ↦
  shift_ne_zero h4 e.1 (left_eq_add.mp h)

theorem torusDist_comm (x y : Torus d N) : torusDist x y = torusDist y x := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

theorem torusDist_triangle (x y z : Torus d N) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  rw [torusDist, torusDist, torusDist, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sub_add_sub_cancel (x i) (y i) (z i)]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem torusDist_shift [NeZero N] (x : Torus d N) (i : Fin d) :
    torusDist (x + shift N i) x ≤ 1 := by
  have h (j : Fin d) : ((x + shift N i) j - x j).valMinAbs.natAbs ≤ if j = i then 1 else 0 := by
    rw [Pi.add_apply, add_sub_cancel_left, shift]
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, ZMod.valMinAbs_natAbs_eq_min, ite_eq_left rfl]
      refine (min_le_left _ _).trans ?_
      rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
    · simp [hj]
  exact (sum_le_sum fun j _ ↦ h j).trans (by simp)

theorem Joins.dist_le [NeZero N] {e : Fin d × Torus d N} {x y : Torus d N} (h : Joins e x y) :
    torusDist x y ≤ 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [torusDist_comm]; exact torusDist_shift _ _
  · exact torusDist_shift _ _

end Geometry

variable [NeZero N] {n k : ℕ} (Γ : Leaves d N n k)

section Leaf

/-- Different leaves are at distance at least the leaf length. -/
theorem le_dist {a b : Fin (2 ^ k)} (h : a ≠ b) (i j : Fin n) :
    n ≤ torusDist (Γ.site a i) (Γ.site b j) := by
  have hex : ∃ m, a.val / 2 ^ (m + 1) = b.val / 2 ^ (m + 1) := ⟨k, by
    have (c : Fin (2 ^ k)) : c.val / 2 ^ (k + 1) = 0 :=
      Nat.div_eq_of_lt (c.isLt.trans (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self))
    rw [this, this]⟩
  have hne : a.val / 2 ^ Nat.find hex ≠ b.val / 2 ^ Nat.find hex := by
    rcases hm : Nat.find hex with _ | m
    · simpa [Fin.ext_iff] using h
    · exact Nat.find_min hex (m := m) (by omega)
  have hfar := Γ.far a b _ (Nat.find_spec hex) hne i j
  have h1 : (1 : ℝ) ≤ (3 / 2) ^ Nat.find hex := one_le_pow₀ (by norm_num)
  have : (n : ℝ) ≤ torusDist (Γ.site a i) (Γ.site b j) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg n) h1).trans hfar
  exact_mod_cast this

variable {Γ} (hn : 3 ≤ n)
include hn

theorem leaf_eq {a b : Fin (2 ^ k)} {i j : Fin n}
    (h : torusDist (Γ.site a i) (Γ.site b j) ≤ 2) : a = b :=
  by_contra fun hab ↦ by have := le_dist Γ hab i j; omega

theorem site_inj {a b : Fin (2 ^ k)} {i j : Fin n} (h : Γ.site a i = Γ.site b j) :
    a = b ∧ i = j := by
  have hab : a = b := leaf_eq hn (i := i) (j := j) (by rw [h]; simp [torusDist])
  subst hab
  exact ⟨rfl, Γ.inj a h⟩

theorem card_sites : #Γ.sites = n * 2 ^ k := by
  rw [Leaves.sites, card_image_of_injective _ fun p r h ↦ Prod.ext_iff.mpr (site_inj hn h),
    card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Position of a site within its leaf. -/
def pos (Γ : Leaves d N n k) (x : Torus d N) : ℕ :=
  if h : ∃ p : Fin (2 ^ k) × Fin n, Γ.site p.1 p.2 = x then h.choose.2 else 0

theorem pos_site (a : Fin (2 ^ k)) (i : Fin n) : pos Γ (Γ.site a i) = i := by
  have h : ∃ p : Fin (2 ^ k) × Fin n, Γ.site p.1 p.2 = Γ.site a i := ⟨(a, i), rfl⟩
  rw [pos, dite_eq_left h, (site_inj hn h.choose_spec).2]

end Leaf

section Star

/-- The end of an edge other than `w`. -/
def other (w : Torus d N) (e : Fin d × Torus d N) : Torus d N :=
  if (torusNet d N).src e = w then (torusNet d N).dst e else (torusNet d N).src e

theorem joins_other {w : Torus d N} {e : Fin d × Torus d N}
    (he : e ∈ star (torusNet d N) Γ.sites w) : Joins e w (other w e) ∧ other w e ∈ Γ.sites := by
  obtain ⟨-, hw, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := mem_filter.mp he
  · rw [other, ite_eq_left h1]
    exact ⟨.inl ⟨h1, rfl⟩, h2⟩
  · rw [other, ite_eq_right (ne_of_mem_of_not_mem h2 hw)]
    exact ⟨.inr ⟨rfl, h1⟩, h2⟩

theorem mem_star_of_joins {w x : Torus d N} {e : Fin d × Torus d N} (hw : w ∉ Γ.sites)
    (hx : x ∈ Γ.sites) (h : Joins e w x) : e ∈ star (torusNet d N) Γ.sites w := by
  refine mem_filter.mpr ⟨mem_univ _, hw, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2 ▸ hx⟩
  · exact .inr ⟨h2, h1 ▸ hx⟩

theorem star_eq_empty {w : Torus d N} (hw : w ∈ Γ.sites) :
    star (torusNet d N) Γ.sites w = ∅ :=
  filter_eq_empty_iff.mpr fun _ _ h ↦ h.1 hw

omit [NeZero N] in
theorem Joins.right_eq {e : Fin d × Torus d N} {w x y : Torus d N} (h4 : 4 ≤ N)
    (h : Joins e w x) (h' : Joins e w y) : x = y := by
  have hl := torus_loopless h4 e
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h5⟩ | ⟨h3, h5⟩
  · exact h2.symm.trans h5
  · exact absurd (h1.trans h5.symm) hl
  · exact absurd (h3.trans h2.symm) hl
  · exact h1.symm.trans h3

theorem contacts_eq (h4 : 4 ≤ N) (w : Torus d N) :
    Γ.contacts w = #(star (torusNet d N) Γ.sites w) := by
  unfold Leaves.contacts
  split_ifs with hw
  · rw [star_eq_empty Γ hw, card_empty]
  have : {x ∈ Γ.sites | OpenAdj univ w x} = (star (torusNet d N) Γ.sites w).image (other w) := by
    ext x
    simp only [mem_filter, mem_image, openAdj_iff, mem_univ, true_and]
    constructor
    · rintro ⟨hx, e, he⟩
      have hs := mem_star_of_joins Γ hw hx he
      exact ⟨e, hs, Joins.right_eq h4 (joins_other Γ hs).1 he⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨(joins_other Γ he).2, e, (joins_other Γ he).1⟩
  rw [this, card_image_of_injOn]
  intro e he f hf hef
  have h := (joins_other Γ he).1
  rw [show other w e = other w f from hef] at h
  exact h.unique h4 (joins_other Γ hf).1

/-- The number of contacts in terms of the walk operator. -/
theorem card_star (h4 : 4 ≤ N) {w : Torus d N} (hw : w ∉ Γ.sites) :
    (#(star (torusNet d N) Γ.sites w) : ℝ) =
      ∑ i : Fin d, ((if w + shift N i ∈ Γ.sites then (1 : ℝ) else 0) +
        if w - shift N i ∈ Γ.sites then 1 else 0) := by
  have h (e : Fin d × Torus d N) : (if e ∈ star (torusNet d N) Γ.sites w then (1 : ℝ) else 0) =
      (if e.2 = w then if w + shift N e.1 ∈ Γ.sites then 1 else 0 else 0) +
        if e.2 = w - shift N e.1 then if w - shift N e.1 ∈ Γ.sites then 1 else 0 else 0 := by
    obtain ⟨i, x⟩ := e
    have hne : w ≠ w - shift N i := fun h ↦ shift_ne_zero h4 i (sub_eq_self.mp h.symm)
    have hx : x + shift N i = w ↔ x = w - shift N i := eq_sub_iff_add_eq.symm
    simp only [star, torusNet, mem_filter, mem_univ, true_and, hw, not_false_eq_true, hx]
    by_cases h1 : x = w
    · subst h1
      simp [hne]
    · by_cases h2 : x = w - shift N i
      · subst h2
        simp [h1]
      · simp [h1, h2]
  calc (#(star (torusNet d N) Γ.sites w) : ℝ)
      = ∑ e, if e ∈ star (torusNet d N) Γ.sites w then (1 : ℝ) else 0 := by simp
    _ = _ := by
      simp_rw [h, Fintype.sum_prod_type, sum_add_distrib]
      congr 1 <;> refine sum_congr rfl fun i _ ↦ ?_ <;> rw [sum_ite_eq'] <;> simp

/-- Sets of contacts that occur when the leaves are followed. -/
def allowed (w : Torus d N) : Finset (Finset (Fin d × Torus d N)) :=
  (univ.filter fun A ↦ Γ.Follows A).image fun A ↦
    A.filter fun e ↦ e ∈ star (torusNet d N) Γ.sites w

/-- The weight of the possible sets of open contacts at a site is at most `exp charge`. -/
theorem sum_star_le (h4 : 4 ≤ N) (hn : 3 ≤ n) (β : ℝ) (w : Torus d N) :
    ∑ B ∈ allowed Γ w, act β ^ #B ≤ Real.exp (Γ.charge β w) := by
  set T := star (torusNet d N) Γ.sites w with hTdef
  have hsub : ∀ B ∈ allowed Γ w, B ⊆ T := by
    intro B hB
    obtain ⟨A, -, rfl⟩ := mem_image.mp hB
    exact fun e he ↦ (mem_filter.mp he).2
  have ht := act_nonneg β
  unfold Leaves.charge
  rw [contacts_eq Γ h4 w, ← hTdef]
  split_ifs with h0
  · rw [Real.exp_zero]
    have : allowed Γ w ⊆ {∅} := fun B hB ↦
      mem_singleton.mpr (subset_empty.mp (card_eq_zero.mp h0 ▸ hsub B hB))
    exact (sum_le_sum_of_subset_of_nonneg this fun _ _ _ ↦ pow_nonneg ht _).trans (by simp)
  have hT : T.Nonempty := card_pos.mp (Nat.pos_of_ne_zero h0)
  have h1 : (1 : ℝ) ≤ #T := by exact_mod_cast card_pos.mpr hT
  have hleaf (e) (he : e ∈ T) : ∃ a i, Joins e w (Γ.site a i) ∧ pos Γ (other w e) = i := by
    obtain ⟨hj, hs⟩ := joins_other Γ he
    obtain ⟨⟨a, i⟩, -, hai⟩ := mem_image.mp hs
    simp only at hai
    refine ⟨a, i, hai ▸ hj, ?_⟩
    rw [← hai, pos_site hn]
  have hsame {e f a b i j} (he : Joins e w (Γ.site a i)) (hf : Joins f w (Γ.site b j)) : a = b := by
    refine leaf_eq hn (Γ := Γ) (i := i) (j := j) ((torusDist_triangle _ w _).trans ?_)
    have := he.symm.dist_le
    have := hf.dist_le
    omega
  rw [Real.exp_log (by nlinarith [mul_nonneg (zero_le_one.trans h1) ht, sq_nonneg (act β)])]
  refine sum_allowed_le hT (f := fun e ↦ pos Γ (other w e)) ?_ hsub ?_ ht
  · intro e he f hf hef
    obtain ⟨a, i, hj, hi⟩ := hleaf e he
    obtain ⟨b, j, hj', hi'⟩ := hleaf f hf
    obtain rfl := hsame hj hj'
    obtain rfl : i = j := Fin.ext (hi.symm.trans (hef.trans hi'))
    exact hj.unique h4 hj'
  · intro B hB x hx y hy hxy
    obtain ⟨a, i, hj, hi⟩ := hleaf x (hsub B hB hx)
    obtain ⟨b, j, hj', hi'⟩ := hleaf y (hsub B hB hy)
    obtain rfl := hsame hj hj'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    have hw : w ∉ Γ.sites := (mem_filter.mp (mem_filter.mp hx).2).2.1
    simp only [hi, hi'] at hxy ⊢
    exact (mem_filter.mp hA).2.2.2.1 w hw a i j hxy
      (openAdj_iff.mpr ⟨x, (mem_filter.mp hx).1, hj⟩)
      (openAdj_iff.mpr ⟨y, (mem_filter.mp hy).1, hj'⟩)

end Star

end StatMech.Cubic.Shortcut
