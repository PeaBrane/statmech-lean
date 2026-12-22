module

public import StatMech.SpinGlass.Deviation

/-!
# Cubes and the rate of concentration

A translate of the cube of side `L` misses it in at most `C L ^ (d - 1)` sites. So the pins cost
`C L ^ (d - 1)` in the logarithm, against a volume of order `L ^ d`, and the mean deviation of a
spatial average under the worst boundary is of order `L ^ (-1 / 2)`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
open StatMech.LogConcave
namespace StatMech.SpinGlass

variable {d : ℕ}

theorem mem_cube {L : ℕ} {x : Fin d → ℤ} : x ∈ cube d L ↔ ∀ i, 0 ≤ x i ∧ x i < L := by
  simp [cube, Fintype.mem_piFinset]

theorem card_cube (d L : ℕ) : #(cube d L) = L ^ d := by
  simp [cube, Fintype.card_piFinset]

/-- The sum of the absolute values of the coordinates. -/
def size (s : Fin d → ℤ) : ℕ := ∑ i, (s i).natAbs

theorem size_neg (s : Fin d → ℤ) : size (-s) = size s := by simp [size]

private theorem card_line (L : ℕ) (k : ℤ) :
    #{z ∈ Ico (0 : ℤ) L | z + k ∉ Ico (0 : ℤ) L} ≤ k.natAbs := by
  rcases le_total 0 k with hk | hk
  · refine (card_le_card (t := Ico (L - k) L) fun z hz ↦ ?_).trans (by rw [Int.card_Ico]; omega)
    simp only [mem_filter, mem_Ico] at hz ⊢
    omega
  · refine (card_le_card (t := Ico 0 (-k)) fun z hz ↦ ?_).trans (by rw [Int.card_Ico]; omega)
    simp only [mem_filter, mem_Ico] at hz ⊢
    omega

/-- Few sites of the cube leave it under a translation. -/
theorem card_missing_le (L : ℕ) (s : Fin d → ℤ) :
    #{x ∈ cube d L | x + s ∉ cube d L} ≤ size s * L ^ (d - 1) := by
  let A (i : Fin d) : Finset (Fin d → ℤ) := Fintype.piFinset
    (update (fun _ ↦ Ico (0 : ℤ) L) i {z ∈ Ico (0 : ℤ) L | z + s i ∉ Ico (0 : ℤ) L})
  have hA (i : Fin d) : #(A i) ≤ (s i).natAbs * L ^ (d - 1) := by
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i), update_self]
    refine Nat.mul_le_mul (card_line L (s i)) (le_of_eq ?_)
    rw [prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)], prod_const,
      card_erase_of_mem (mem_univ i)]
    simp
  refine (card_le_card (t := univ.biUnion A) fun x hx ↦ ?_).trans
    (card_biUnion_le.trans ((sum_le_sum fun i _ ↦ hA i).trans_eq (by rw [size, sum_mul])))
  obtain ⟨hx, hs⟩ := mem_filter.mp hx
  rw [mem_cube, not_forall] at hs
  obtain ⟨i, hi⟩ := hs
  refine mem_biUnion.mpr ⟨i, mem_univ i, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [update_self, mem_filter]
    exact ⟨mem_Ico.mpr (mem_cube.mp hx j), fun h ↦ hi (mem_Ico.mp h)⟩
  · rw [update_of_ne hj]
    exact mem_Ico.mpr (mem_cube.mp hx j)

/-- The cube has at most `C L ^ (d - 1)` outer neighbors. -/
theorem card_outer_cube_le (D : Finset (Fin d → ℤ)) (L : ℕ) :
    #(outer D (cube d L)) ≤ (∑ a ∈ D, 2 * size a) * L ^ (d - 1) := by
  let U (s : Fin d → ℤ) := {x ∈ cube d L | x + s ∉ cube d L}.image (· + s)
  have hU (s : Fin d → ℤ) : #(U s) ≤ size s * L ^ (d - 1) :=
    card_image_le.trans (card_missing_le L s)
  have hsub : outer D (cube d L) ⊆ D.biUnion fun a ↦ U a ∪ U (-a) := by
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    obtain ⟨a, ha, hy⟩ := mem_biUnion.mp hy
    refine mem_biUnion.mpr ⟨a, ha, ?_⟩
    rcases mem_union.mp hy with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx, hn⟩))
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      refine mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ?_⟩, ?_⟩)
      · rwa [← sub_eq_add_neg]
      · exact (sub_eq_add_neg x a).symm
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_mul]
  refine sum_le_sum fun a _ ↦ (card_union_le _ _).trans ?_
  have h1 := hU a
  have h2 := hU (-a)
  rw [size_neg] at h2
  linarith

/-- The anchors in the cube whose translate of `S` stays inside. -/
def anchors (S : Finset (Fin d → ℤ)) (L : ℕ) : Finset (Fin d → ℤ) :=
  {x ∈ cube d L | ∀ y ∈ S, y + x ∈ cube d L}

theorem card_sdiff_anchors_le (S : Finset (Fin d → ℤ)) (L : ℕ) :
    #(cube d L \ anchors S L) ≤ (∑ y ∈ S, size y) * L ^ (d - 1) := by
  have hsub : cube d L \ anchors S L ⊆
      S.biUnion fun y ↦ {x ∈ cube d L | x + y ∉ cube d L} := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    simp only [anchors, mem_filter, hx, true_and, not_forall] at hn
    obtain ⟨y, hy, hn⟩ := hn
    exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hx, by rwa [add_comm x y]⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_mul]
  exact sum_le_sum fun y _ ↦ card_missing_le L y

variable {ι : Type*} [AddCommGroup ι] {D : Finset ι}

/-- Dropping a few translates changes the average by little. -/
theorem abs_average_sub_le [DecidableEq ι] {f : Config D → ℝ} {M : ℝ} (hM : ∀ ω, |f ω| ≤ M)
    {I Λ : Finset ι} (hI : I ⊆ Λ) (h0 : I.Nonempty) (ω : Config D) :
    |average f Λ ω - average f I ω| ≤ 2 * M * (#(Λ \ I) / #Λ) := by
  have hi : (0 : ℝ) < #I := Nat.cast_pos.mpr h0.card_pos
  have hl : (0 : ℝ) < #Λ := Nat.cast_pos.mpr (h0.mono hI).card_pos
  have hc : (#(Λ \ I) : ℝ) = #Λ - #I := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_sdiff_add_card_eq_card hI
  have h1 (T : Finset ι) : |∑ x ∈ T, f (shift x ω)| ≤ #T * M :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦ hM _).trans_eq (by simp))
  have e : average f Λ ω - average f I ω =
      (#Λ : ℝ)⁻¹ * (∑ x ∈ Λ \ I, f (shift x ω) - #(Λ \ I) / #I * ∑ x ∈ I, f (shift x ω)) := by
    unfold average
    rw [← sum_sdiff hI, hc]
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr hl)]
  have h2 : |#(Λ \ I) / #I * ∑ x ∈ I, f (shift x ω)| ≤ #(Λ \ I) * M := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (h1 I) (by positivity)).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h1 _) h2))
    (inv_pos.mpr hl).le).trans_eq ?_
  field_simp
  ring

variable {D : Finset (Fin d → ℤ)} {γ : Measure ℝ} [IsProbabilityMeasure γ] {p : ℝ → ℝ} {ρ : ℝ}
  {f : Config D → ℝ} {B : Finset ((Fin d → ℤ) × ↥D)} {S : Finset (Fin d → ℤ)} {M K : ℝ}

theorem IsTest.anchors_mem (S : Finset (Fin d → ℤ)) (L : ℕ) :
    ∀ x ∈ anchors S L, ∀ y ∈ S, y + x ∈ cube d L := fun _ hx ↦ (mem_filter.mp hx).2

/-- In a large cube at least half of the translates fit. -/
theorem half_le_card_anchors (hd : 0 < d) {S : Finset (Fin d → ℤ)} {L : ℕ}
    (hS : 2 * ∑ y ∈ S, size y ≤ L) : (L : ℝ) ^ d / 2 ≤ #(anchors S L) := by
  set c := ∑ y ∈ S, size y
  have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have h1 := card_sdiff_anchors_le S L
  have h2 : #(cube d L \ anchors S L) + #(anchors S L) = L ^ d := by
    rw [card_sdiff_add_card_eq_card (show anchors S L ⊆ cube d L from filter_subset _ _),
      card_cube]
  have h3 : ((#(cube d L \ anchors S L) : ℕ) : ℝ) + #(anchors S L) = (L : ℝ) ^ d := by
    exact_mod_cast h2
  have h4 : (#(cube d L \ anchors S L) : ℝ) ≤ c * (L : ℝ) ^ (d - 1) := by exact_mod_cast h1
  have h5 : 2 * (c : ℝ) ≤ L := by exact_mod_cast hS
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ (d - 1))
  rw [hpow] at h3 ⊢
  linarith

theorem anchors_nonempty (hd : 0 < d) {S : Finset (Fin d → ℤ)} {L : ℕ} (hL : 0 < L)
    (hS : 2 * ∑ y ∈ S, size y ≤ L) : (anchors S L).Nonempty := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  exact card_pos.mp (Nat.cast_pos.mp ((by positivity : (0 : ℝ) < (L : ℝ) ^ d / 2).trans_le
    (half_le_card_anchors hd hS)))

private theorem sq_sqrt_nat (L : ℕ) : (√(L : ℝ)) * √(L : ℝ) = L :=
  Real.mul_self_sqrt (Nat.cast_nonneg L)

/-- For large cubes, most translates fit and the mean deviation is of order `L ^ (-1 / 2)`. -/
theorem IsTest.cube_dev_le (h : IsTest f B S M K) (hd : 0 < d) (hp : IsLaw γ p ρ) (hρ : 0 < ρ)
    (hγ : γ.map (fun x ↦ -x) = γ) (β : ℝ) {L : ℕ} (hL : 0 < L) (hS : 2 * ∑ y ∈ S, size y ≤ L) :
    ∫ J, ⨆ τ, pinned β (cube d L) (fun ω ↦ |average f (anchors S L) ω -
        center γ β (cube d L) (average f (anchors S L))|) J τ ∂(disorder D γ) ≤
      (∑ a ∈ D, 2 * size a + 1 + (#B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2)) / √L := by
  set I := anchors S L
  set c := ∑ y ∈ S, size y
  set v := #B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2
  have hv : 0 ≤ v := by positivity
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsq : 0 < √(L : ℝ) := Real.sqrt_pos.mpr hLr
  have hP : (0 : ℝ) < (L : ℝ) ^ (d - 1) := by positivity
  have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have hcard : (L : ℝ) ^ d / 2 ≤ #I := half_le_card_anchors hd hS
  have hI0 : I.Nonempty := anchors_nonempty hd hL hS
  have hIpos : (0 : ℝ) < #I := Nat.cast_pos.mpr hI0.card_pos
  have ht : 0 < (L : ℝ) ^ (d - 1) * √L := by positivity
  refine (h.integral_iSup_dev_le hp hρ hγ (anchors_mem S L) hI0 β ht).trans ?_
  rw [add_div]
  refine add_le_add ?_ ?_
  · have h1 : (#(outer D (cube d L)) : ℝ) ≤ (∑ a ∈ D, 2 * size a : ℕ) * (L : ℝ) ^ (d - 1) := by
      exact_mod_cast card_outer_cube_le D L
    have h2 : (1 : ℝ) ≤ (L : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast hL)
    have hlog : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
    rw [div_le_div_iff₀ ht hsq]
    calc
      _ ≤ (#(outer D (cube d L)) + 1 : ℝ) * 1 * √L := by gcongr
      _ ≤ ((∑ a ∈ D, 2 * size a : ℕ) * (L : ℝ) ^ (d - 1) + (L : ℝ) ^ (d - 1)) * 1 * √L := by
        gcongr
      _ = _ := by ring
  · rw [div_le_div_iff₀ (by positivity) hsq]
    have h2 : (L : ℝ) ^ (d - 1) * √L * √L = L ^ d := by
      rw [mul_assoc, sq_sqrt_nat, hpow]
    calc
      _ = v * ((L : ℝ) ^ (d - 1) * √L * √L) := by ring
      _ = v * (L : ℝ) ^ d := by rw [h2]
      _ ≤ v * (2 * #I) := mul_le_mul_of_nonneg_left (by linarith) hv

end StatMech.SpinGlass
