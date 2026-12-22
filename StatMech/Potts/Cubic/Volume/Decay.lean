module

public import StatMech.Potts.Cubic.Volume.Boxes

/-!
# Decay of connections when each open edge costs a small factor

A law on edge sets is sparse if adding an edge multiplies the mass by at most `t`. Peeling the
edges of an open path one at a time bounds a connection over distance `n` by `(D * t) ^ n`,
where `D` bounds the degrees. Random-cluster laws are sparse at small coupling, and their
sets of closed edges are sparse at large coupling.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Volume

section Peel
variable {V E : Type*} (G : Network V E)

/-- The endpoint of `e` other than `x`, for an edge at `x`. -/
def other (x : V) (e : E) : V := if G.src e = x then G.dst e else G.src e

/-- A connection leaves its first vertex for the last time through some open edge. -/
theorem exists_first_edge [DecidableEq E] {A : Finset E} {x y : V} (h : G.Linked A x y)
    (hxy : x ≠ y) : ∃ e ∈ A, (G.src e = x ∨ G.dst e = x) ∧
      G.Linked (A.erase e) (other G x e) y := by
  by_contra! hn
  let B := A.filter fun e ↦ ¬(G.src e = x ∨ G.dst e = x)
  have hB {e : E} (he : e ∈ A) (hi : G.src e = x ∨ G.dst e = x) : B ⊆ A.erase e :=
    fun a ha ↦ mem_erase.mpr ⟨fun hae ↦ (mem_filter.mp ha).2 (hae ▸ hi), (mem_filter.mp ha).1⟩
  have hout {e : E} (he : e ∈ A) (hi : G.src e = x ∨ G.dst e = x) :
      ¬G.Linked B (other G x e) y := fun hl ↦ hn e he hi (G.linked_mono B (hB he hi) hl)
  have hc : G.Compatible A fun z ↦ z ≠ x ∧ G.Linked B z y := by
    intro e he
    by_cases hi : G.src e = x ∨ G.dst e = x
    · have hl := hout he hi
      unfold other at hl
      apply propext
      by_cases hs : G.src e = x
      · rw [ite_eq_left hs] at hl
        exact ⟨fun h ↦ absurd hs h.1, fun h ↦ absurd h.2 hl⟩
      · rw [ite_eq_right hs] at hl
        exact ⟨fun h ↦ absurd h.2 hl, fun h ↦ absurd (hi.resolve_left hs) h.1⟩
    · have hl := G.edge_linked B (mem_filter.mpr ⟨he, hi⟩)
      obtain ⟨hs, hd⟩ := not_or.mp hi
      have heq : G.Linked B (G.src e) y ↔ G.Linked B (G.dst e) y :=
        ⟨fun h ↦ Eq.trans (Eq.symm hl) h, fun h ↦ Eq.trans hl h⟩
      exact propext (and_congr (by simp [hs, hd]) heq)
  exact ((G.eq_of_compatible A hc h).mpr ⟨hxy.symm, rfl⟩).1 rfl

variable [Fintype E]

/-- Adding an edge multiplies the mass by at most `t`. -/
def Sparse (μ : Weight (Finset E)) (t : ℝ) : Prop :=
  ∀ A e, e ∉ A → μ.mass (insert e A) ≤ t * μ.mass A

theorem Sparse.open_le [DecidableEq E] {μ : Weight (Finset E)} {t : ℝ} (hμ : Sparse μ t)
    (ht : 0 ≤ t) (e : E) {g : Finset E → ℝ} (hg : ∀ A, 0 ≤ g A) :
    μ.expect (fun A : Finset E ↦ if e ∈ A then g (A.erase e) else 0) ≤
      t * μ.expect fun A : Finset E ↦ g (A.erase e) := by
  have hd : ‹DecidableEq E› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hd
  simp only [Weight.expect, smul_eq_mul]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr μ.total_pos.le)
  simp only [mul_ite, mul_zero, mul_sum]
  rw [← sum_filter]
  calc
    _ ≤ ∑ A ∈ univ.filter (fun A : Finset E ↦ e ∈ A), t * (μ.mass (A.erase e) * g (A.erase e)) := by
      refine sum_le_sum fun A hA ↦ ?_
      have h := hμ (A.erase e) e (notMem_erase e A)
      rw [insert_erase (mem_filter.mp hA).2] at h
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (hg _)
    _ = ∑ A ∈ (univ.filter fun A : Finset E ↦ e ∈ A).image fun A ↦ A.erase e,
        t * (μ.mass A * g (A.erase e)) := by
      rw [sum_image]
      · exact sum_congr rfl fun A _ ↦ by rw [erase_idem]
      · intro A hA B hB h
        rw [← insert_erase (mem_filter.mp hA).2, ← insert_erase (mem_filter.mp hB).2]
        exact congrArg (insert e) h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ ↦
      mul_nonneg ht (mul_nonneg (μ.nonneg A) (hg _))

variable {G}

/-- Decay of connections in a sparse law. The function `h` is a lower bound for the distance to
the target, and the edges in `R` are not used. -/
theorem Sparse.linked_le [DecidableEq E] {μ : Weight (Finset E)} {t : ℝ} (hμ : Sparse μ t)
    (ht : 0 ≤ t) {h : V → ℕ} (hs : ∀ e, h (G.src e) ≤ h (G.dst e) + 1)
    (hd : ∀ e, h (G.dst e) ≤ h (G.src e) + 1) {D : ℕ}
    (hD : ∀ x, h x ≠ 0 → ∀ I : Finset E, (∀ e ∈ I, G.src e = x ∨ G.dst e = x) → #I ≤ D)
    (n : ℕ) :
    ∀ (x : V) (R : Finset E), n ≤ h x →
      (μ.expect fun A ↦ if ∃ y, h y = 0 ∧ G.Linked (A \ R) x y then (1 : ℝ) else 0) ≤
        (D * t) ^ n := by
  induction n with
  | zero => exact fun x R _ ↦ (prob_le_one μ _).trans_eq (pow_zero _).symm
  | succ n ih =>
    intro x R hx
    let I : Finset E := univ.filter fun e ↦ G.src e = x ∨ G.dst e = x
    let g (e : E) (A : Finset E) : ℝ :=
      if ∃ y, h y = 0 ∧ G.Linked (A \ R) (other G x e) y then 1 else 0
    have hg (e : E) (A : Finset E) : 0 ≤ g e A := by
      simp only [g]
      split <;> simp
    have hpoint (A : Finset E) :
        (if ∃ y, h y = 0 ∧ G.Linked (A \ R) x y then (1 : ℝ) else 0) ≤
          ∑ e ∈ I, if e ∈ A then g e (A.erase e) else 0 := by
      have hn (e : E) : 0 ≤ if e ∈ A then g e (A.erase e) else 0 := by
        split
        · exact hg _ _
        · exact le_rfl
      split
      · rename_i hy
        obtain ⟨y, hy, hl⟩ := hy
        obtain ⟨e, he, hi, hl⟩ := exists_first_edge G hl fun hxy ↦ by
          rw [hxy, hy] at hx
          omega
        refine le_trans ?_ (single_le_sum (fun e _ ↦ hn e) (mem_filter.mpr ⟨mem_univ e, hi⟩))
        rw [ite_eq_left (mem_sdiff.mp he).1]
        simp only [g]
        rw [ite_eq_left ⟨y, hy, by rwa [erase_sdiff_comm]⟩]
      · exact sum_nonneg fun e _ ↦ hn e
    have hsum (F : E → Finset E → ℝ) :
        (μ.expect fun A ↦ ∑ e ∈ I, F e A) = ∑ e ∈ I, μ.expect (F e) := by
      simp only [Weight.expect_prob, mul_sum]
      exact sum_comm
    refine (μ.expect_mono hpoint).trans ?_
    rw [hsum]
    calc
      _ ≤ ∑ e ∈ I, t * (D * t) ^ n := by
        refine sum_le_sum fun e he ↦ (hμ.open_le ht e (hg e)).trans
          (mul_le_mul_of_nonneg_left ?_ ht)
        have hz : n ≤ h (other G x e) := by
          have h₁ := hs e
          have h₂ := hd e
          unfold other
          split
          · rename_i hsx
            rw [hsx] at h₁
            omega
          · rename_i hsx
            rw [(mem_filter.mp he).2.resolve_left hsx] at h₂
            omega
        refine le_trans (le_of_eq ?_) (ih (other G x e) (insert e R) hz)
        congr 1
        funext A
        simp only [g]
        rw [show A.erase e \ R = A \ insert e R by ext; simp; tauto]
      _ ≤ (D * t) ^ (n + 1) := by
        rw [sum_const, nsmul_eq_mul, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD x (by omega) I
          fun e he ↦ (mem_filter.mp he).2)) (by positivity)

theorem Sparse.prob_le {μ : Weight (Finset E)} {t : ℝ} (hμ : Sparse μ t)
    (ht : 0 ≤ t) {h : V → ℕ} (hs : ∀ e, h (G.src e) ≤ h (G.dst e) + 1)
    (hd : ∀ e, h (G.dst e) ≤ h (G.src e) + 1) {D : ℕ}
    (hD : ∀ x, h x ≠ 0 → ∀ I : Finset E, (∀ e ∈ I, G.src e = x ∨ G.dst e = x) → #I ≤ D)
    {x : V} {P : Finset E → Prop} [DecidablePred P]
    (hP : ∀ A, P A → ∃ y, h y = 0 ∧ G.Linked A x y) :
    (μ.expect fun A ↦ if P A then (1 : ℝ) else 0) ≤ (D * t) ^ h x :=
  (prob_mono μ fun A hA ↦ by simpa only [sdiff_empty] using hP A hA).trans
    (hμ.linked_le ht hs hd hD (h x) x ∅ le_rfl)

end Peel

section FK
variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E) {t q : ℝ}

theorem fk_sparse (ht : 0 ≤ t) (hq : 1 ≤ q) :
    Sparse (G.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)) t := by
  intro A e he
  change G.fkMass _ q _ ≤ t * G.fkMass _ q A
  simp only [fkMass_const, card_insert_of_notMem he, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hq (G.count_anti A (subset_insert e A))) (pow_nonneg ht _)) ht

/-- The set of closed edges. -/
def closedLaw (ht : 0 ≤ t) (hq : 1 ≤ q) : Weight (Finset E) :=
  push ⟨compl, compl_injective⟩ (G.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq))

theorem closedLaw_mass (ht : 0 ≤ t) (hq : 1 ≤ q) (A : Finset E) :
    (closedLaw G ht hq).mass A = G.fkMass (fun _ ↦ t) q Aᶜ := by
  have h := push_mass ⟨compl, compl_injective⟩
    (G.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)) Aᶜ
  rw [Function.Embedding.coeFn_mk, compl_compl] at h
  exact h

theorem closedLaw_expect (ht : 0 ≤ t) (hq : 1 ≤ q) (f : Finset E → ℝ) :
    (closedLaw G ht hq).expect f =
      (G.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)).expect fun A ↦ f Aᶜ :=
  expect_push _ _ f

theorem closedLaw_sparse (ht : 0 < t) (hq : 1 ≤ q) : Sparse (closedLaw G ht.le hq) (q / t) := by
  intro A e he
  rw [closedLaw_mass, closedLaw_mass, compl_insert]
  have hc : e ∈ Aᶜ := mem_compl.mpr he
  have hn := G.count_insert (Aᶜ.erase e) e
  rw [insert_erase hc] at hn
  have hk : #Aᶜ = #(Aᶜ.erase e) + 1 := (card_erase_add_one hc).symm
  simp only [fkMass_const, hk, pow_succ']
  rw [show q / t * (t * t ^ #(Aᶜ.erase e) * q ^ G.count Aᶜ) =
    t ^ #(Aᶜ.erase e) * q ^ (G.count Aᶜ + 1) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by split at hn <;> omega))
    (pow_nonneg ht.le _)

end FK

section Subcritical
variable {d q l : ℕ} [NeZero q] {β : ℝ}

/-- Edges of the box at a given site. -/
theorem degree_le {A : Finset (bonds d l)} {x : Site d}
    (h : ∀ e ∈ A, e.1.2 = x ∨ e.1.2 + dir e.1.1 = x) : #A ≤ 2 * d := by
  let f : Fin d × Bool → Fin d × Site d := fun s ↦ (s.1, if s.2 then x else x - dir s.1)
  calc
    #A = #(A.map ⟨Subtype.val, Subtype.val_injective⟩) := (card_map _).symm
    _ ≤ #((univ : Finset (Fin d × Bool)).image f) := by
      refine card_le_card fun e he ↦ ?_
      obtain ⟨a, ha, rfl⟩ := mem_map.mp he
      rcases h a ha with h | h
      · exact mem_image.mpr ⟨(a.1.1, true), mem_univ _, Prod.ext rfl h.symm⟩
      · refine mem_image.mpr ⟨(a.1.1, false), mem_univ _, Prod.ext rfl ?_⟩
        exact sub_eq_of_eq_add h.symm
    _ ≤ _ := card_image_le.trans_eq (by simp [mul_comm])

/-- Largest coordinate of a site. -/
def sup (x : Site d) : ℕ := univ.sup fun i ↦ (x i).natAbs

theorem sup_add_dir_le (x : Site d) (i : Fin d) : sup (x + dir i) ≤ sup x + 1 :=
  Finset.sup_le fun j _ ↦ by
    have h : (x j).natAbs ≤ sup x := le_sup (f := fun i ↦ (x i).natAbs) (mem_univ j)
    have := natAbs_dir i j
    simp only [Pi.add_apply]
    omega

theorem sup_le_add_dir (x : Site d) (i : Fin d) : sup x ≤ sup (x + dir i) + 1 :=
  Finset.sup_le fun j _ ↦ by
    have h : ((x + dir i) j).natAbs ≤ sup (x + dir i) :=
      le_sup (f := fun k ↦ ((x + dir i) k).natAbs) (mem_univ j)
    have := natAbs_dir i j
    simp only [Pi.add_apply] at h
    omega

/-- A crude bound for the wired arm at small coupling. -/
theorem wiredArm_le_pow (d q l : ℕ) [NeZero q] (β : ℝ) :
    wiredArm d q β l ≤ (2 * d * act β) ^ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simpa using wiredArm_le_one d q 0 β
  let h : Option (inner d l) → ℕ := fun u ↦ u.elim 0 fun z ↦ l - sup z.1
  have hsup {z : Site d} : z ∈ inner d l ↔ sup z < l := by
    rw [mem_inner, sup, Finset.sup_lt_iff hl]
    simp
  have hc (z : Site d) : h (collapse d l z) = l - sup z := by
    by_cases hz : z ∈ inner d l
    · rw [collapse_some hz]
      rfl
    · rw [collapse_none.mpr hz]
      have := hsup.not.mp hz
      change 0 = _
      omega
  have hstart : h (collapse d l 0) = l := by
    rw [hc, show sup (0 : Site d) = 0 from Nat.le_zero.mp (Finset.sup_le fun _ _ ↦ by simp)]
    exact Nat.sub_zero l
  have key := (fk_sparse (wiredNet d l) (act_nonneg β) (one_le_cast q)).prob_le (act_nonneg β)
    (G := wiredNet d l) (h := h) (D := 2 * d) (x := collapse d l 0)
    (P := fun A ↦ (wiredNet d l).Linked A (collapse d l 0) none)
    (fun e ↦ ?_) (fun e ↦ ?_) (fun u hu I hI ↦ ?_) fun A hA ↦ ⟨none, rfl, hA⟩
  · rw [hstart] at key
    exact key.trans_eq (by push_cast; rfl)
  · change h (collapse d l _) ≤ h (collapse d l _) + 1
    rw [hc, hc]
    have := sup_add_dir_le e.1.2 e.1.1
    omega
  · change h (collapse d l _) ≤ h (collapse d l _) + 1
    rw [hc, hc]
    have := sup_le_add_dir e.1.2 e.1.1
    omega
  · cases u with
    | none => exact absurd rfl hu
    | some z =>
      refine degree_le (x := z.1) fun e he ↦ ?_
      have hz {w : Site d} (hw : collapse d l w = some z) : w = z.1 := by
        unfold collapse at hw
        split at hw
        · exact congrArg Subtype.val (Option.some.inj hw)
        · cases hw
      exact (hI e he).imp hz hz

/-- There is no wired order at small coupling. -/
theorem order_eq_zero_of_small (h : 2 * d * act β < 1) : order d q β = 0 := by
  refine le_antisymm ?_ (Real.iInf_nonneg fun l ↦ wiredArm_nonneg d q l β)
  have hp : 0 ≤ 2 * d * act β := mul_nonneg (by positivity) (act_nonneg β)
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hp h) fun l ↦
    (order_le d q l β).trans (wiredArm_le_pow d q l β)

end Subcritical

end StatMech.Cubic.Volume
