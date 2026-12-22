module

public import StatMech.Potts.Cubic.Shortcut.Network
public import StatMech.Finite.Probability

/-!
# Inserting uniform colors on a finite set

Let `S` be a set of vertices of a network without loops. `pin_le_tilt` bounds the Potts
probability that all of `S` has the first color by an exponential moment of the first-color
indicator, tilted by the number of edges to `S` outside `S` and by an arbitrary field on `S`.
The proof replaces the spins on `S` by independent uniform colors and applies Jensen's inequality.
`linked_le_pin` passes from connections to colors.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Sparse

open Shortcut

variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E) (S : Finset V)
variable {q : ℕ} [NeZero q]

/-- When a vertex of `S` is recolored, it has the first color with probability `1 / q`. -/
theorem color_redraw {S : Finset V} (σ : V → Fin q) {a : V} (ha : a ∈ S) :
    (q : ℝ) * (∑ τ ∈ redraw S σ, if τ a = 0 then (1 : ℝ) else 0) = #(redraw S σ) := by
  have h : ∑ x ∈ redraw S σ ×ˢ (univ : Finset (Fin q)),
        (if Function.update x.1 a x.2 a = 0 then (1 : ℝ) else 0) =
      ∑ x ∈ redraw S σ ×ˢ (univ : Finset (Fin q)), if x.1 a = 0 then (1 : ℝ) else 0 := by
    refine sum_equiv (spareSwap (Fin q) a) (fun x ↦ ?_) (fun x _ ↦ rfl)
    change _ ↔ (Function.update x.1 a x.2, x.1 a) ∈ _
    simp only [mem_product, mem_univ, and_true, mem_redraw]
    refine forall₂_congr fun y hy ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hy).symm]
  simp only [sum_product, Function.update_self] at h
  calc _ = ∑ x ∈ redraw S σ, ∑ _y : Fin q, if x a = 0 then (1 : ℝ) else 0 := by
        simp_rw [mul_sum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    _ = _ := h.symm
    _ = _ := by simp

/-- Indicator of the first color. -/
def hit (σ : V → Fin q) (x : V) : ℝ := if σ x = 0 then 1 else 0

/-- Jensen's inequality for the spins on `S` in a field `b`, given those outside. -/
theorem jensen_field {β : ℝ} (hloop : ∀ e, G.src e ≠ G.dst e) (b : V → ℝ) (σ : V → Fin q) :
    (q : ℝ) ^ #S * Real.exp ((β * (#(inside G S) + ∑ w, (#(star G S w) : ℝ)) + ∑ x ∈ S, b x) / q) *
        (far G S (Real.exp β - 1) σ * Real.exp (∑ x ∈ univ \ S, b x * hit σ x)) ≤
      ∑ τ ∈ redraw S σ, G.spinMass (fun _ ↦ Real.exp β - 1) τ *
        Real.exp (∑ x, b x * hit τ x) := by
  set T := univ.filter fun e ↦ e ∉ outside G S with hT
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let X : (V → Fin q) → ℝ := fun τ ↦ ∑ e ∈ T, if τ (G.src e) = τ (G.dst e) then (1 : ℝ) else 0
  let Y : (V → Fin q) → ℝ := fun τ ↦ ∑ x ∈ S, b x * hit τ x
  let B : ℝ := Real.exp (∑ x ∈ univ \ S, b x * hit σ x)
  have hmass (τ : V → Fin q) (hτ : τ ∈ redraw S σ) :
      G.spinMass (fun _ ↦ Real.exp β - 1) τ * Real.exp (∑ x, b x * hit τ x) =
        far G S (Real.exp β - 1) σ * B * Real.exp (β * X τ + Y τ) := by
    have hsplit : G.spinMass (fun _ ↦ Real.exp β - 1) τ =
        far G S (Real.exp β - 1) τ * ∏ e ∈ T, (rate G (Real.exp β - 1) τ e + 1) := by
      have := prod_filter_mul_prod_filter_not (univ : Finset E) (fun e ↦ e ∈ outside G S)
        (fun e ↦ rate G (Real.exp β - 1) τ e + 1)
      rw [filter_mem_eq_inter, univ_inter] at this
      exact this.symm
    have hX : ∏ e ∈ T, (rate G (Real.exp β - 1) τ e + 1) = Real.exp (β * X τ) := by
      simp only [X]
      rw [mul_sum, Real.exp_sum]
      refine prod_congr rfl fun e _ ↦ ?_
      unfold rate
      split <;> simp
    have hY : ∑ x, b x * hit τ x = ∑ x ∈ univ \ S, b x * hit σ x + Y τ := by
      rw [← sum_sdiff (subset_univ S)]
      congr 1
      refine sum_congr rfl fun x hx ↦ ?_
      rw [hit, hit, mem_redraw.mp hτ x (mem_sdiff.mp hx).2]
    rw [hsplit, far_redraw G S hτ, hX, hY, Real.exp_add, Real.exp_add]
    ring
  have hmeanX : q * ∑ τ ∈ redraw S σ, X τ = #T * #(redraw S σ) := by
    simp only [X]
    rw [sum_comm, mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he ↦ ?_
    have he : ¬(G.src e ∉ S ∧ G.dst e ∉ S) := by simpa [hT, outside] using he
    by_cases h1 : G.src e ∈ S
    · have h := match_redraw σ h1 (hloop e)
      rw [Fintype.card_fin] at h
      convert h
    · have h2 : G.dst e ∈ S := by_contra fun h2 ↦ he ⟨h1, h2⟩
      have h := match_redraw σ h2 (hloop e).symm
      rw [Fintype.card_fin] at h
      simp only [eq_comm (a := (_ : Fin q)) (b := _)] at h ⊢
      convert h
  have hmeanY : q * ∑ τ ∈ redraw S σ, Y τ = (∑ x ∈ S, b x) * #(redraw S σ) := by
    simp only [Y]
    rw [sum_comm, mul_sum, sum_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [← mul_sum, mul_left_comm]
    congr 1
    exact color_redraw σ hx
  have hcard : (#T : ℝ) = #(inside G S) + ∑ w, (#(star G S w) : ℝ) := by
    rw [hT, card_touching]; push_cast; rfl
  have hfar : 0 ≤ far G S (Real.exp β - 1) σ := prod_nonneg fun e _ ↦ by
    unfold rate
    split
    · simpa using (Real.exp_pos β).le
    · simp
  rw [← hcard, sum_congr rfl hmass, ← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hfar (Real.exp_pos _).le)
  set m := (β * #T + ∑ x ∈ S, b x) / q with hm
  calc (q : ℝ) ^ #S * Real.exp m
      = ∑ τ ∈ redraw S σ, Real.exp m * (β * X τ + Y τ - m + 1) := by
        have hc := card_redraw S σ
        rw [Fintype.card_fin] at hc
        rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
          sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← hc, mul_comm]
        congr 1
        have h1 : β * ∑ τ ∈ redraw S σ, X τ + ∑ τ ∈ redraw S σ, Y τ = #(redraw S σ) * m := by
          rw [hm, eq_div_of_mul_eq hq0 ((mul_comm _ _).trans hmeanX),
            eq_div_of_mul_eq hq0 ((mul_comm _ _).trans hmeanY)]
          field_simp
        rw [h1]; ring
    _ ≤ _ := by
        refine sum_le_sum fun τ _ ↦ ?_
        calc _ ≤ Real.exp m * Real.exp (β * X τ + Y τ - m) :=
              mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The spin weight of a configuration with the first color on `S`. -/
theorem spinMass_pinned {β : ℝ} {σ : V → Fin q} (hσ : ∀ x ∈ S, σ x = 0) :
    G.spinMass (fun _ ↦ Real.exp β - 1) σ = far G S (Real.exp β - 1) σ *
      Real.exp (β * #(inside G S) + ∑ w, β * #(star G S w) * hit σ w) := by
  let g : V ⊕ E → ℝ := Sum.elim (fun w ↦ Real.exp (β * #(star G S w) * hit σ w))
    (fun e ↦ (if e ∈ inside G S then Real.exp β else 1) *
      if e ∈ outside G S then rate G (Real.exp β - 1) σ e + 1 else 1)
  have hfib : ∏ e, (rate G (Real.exp β - 1) σ e + 1) = ∏ i, g i := by
    rw [← prod_fiberwise univ (label G S)]
    refine prod_congr rfl fun i _ ↦ ?_
    rcases i with w | e
    · have hs : (univ.filter fun e ↦ label G S e = .inl w) = star G S w := by
        ext e; simp [label_eq_inl]
      rw [hs]
      have hr (e) (he : e ∈ star G S w) :
          rate G (Real.exp β - 1) σ e + 1 = Real.exp (β * hit σ w) := by
        obtain ⟨-, -, h | h⟩ := mem_filter.mp he
        · unfold rate hit
          rw [h.1, hσ _ h.2]
          split_ifs <;> simp
        · unfold rate hit
          rw [h.1, hσ _ h.2]
          simp only [eq_comm (a := (0 : Fin q))]
          split_ifs <;> simp
      rw [prod_congr rfl hr, prod_const, ← Real.exp_nat_mul]
      simp only [g, Sum.elim_inl]
      congr 1
      ring
    · simp only [g, Sum.elim_inr]
      by_cases hc : e ∈ inside G S ∨ e ∈ outside G S
      · have : (univ.filter fun f ↦ label G S f = .inr e) = {e} := by
          ext f
          simp only [mem_filter, mem_univ, true_and, label_eq_inr, mem_singleton]
          exact ⟨fun hf ↦ hf.1, fun hf ↦ ⟨hf, hf ▸ hc⟩⟩
        rw [this, prod_singleton]
        by_cases h1 : e ∈ inside G S
        · have h2 : e ∉ outside G S := fun h2 ↦
            (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
          obtain ⟨-, h3, h4⟩ := mem_filter.mp h1
          simp [h1, h2, rate, hσ _ h3, hσ _ h4]
        · simp [h1, hc.resolve_left h1]
      · have : (univ.filter fun f ↦ label G S f = .inr e) = ∅ := by
          refine filter_eq_empty_iff.mpr fun f _ hf ↦ hc ?_
          obtain ⟨rfl, hf'⟩ := (label_eq_inr G S).mp hf
          exact hf'
        rw [this]
        rw [not_or] at hc
        simp [hc.1, hc.2]
  change ∏ e, (rate G (Real.exp β - 1) σ e + 1) = _
  rw [hfib, Fintype.prod_sum_type]
  simp only [g, Sum.elim_inl, Sum.elim_inr]
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, prod_const,
    ← Real.exp_nat_mul, ← Real.exp_sum, Real.exp_add, far, mul_comm (β : ℝ)]
  ring

/-- **Insertion of uniform colors.** The probability that `S` has the first color, against an
exponential moment with field `β` per edge to `S` outside `S` and an arbitrary field on `S`. -/
theorem pin_le_tilt {β : ℝ} (hloop : ∀ e, G.src e ≠ G.dst e) (hv : ∀ _ : E, 0 ≤ Real.exp β - 1)
    (b : V → ℝ) (hb : ∀ w ∉ S, b w = β * #(star G S w)) :
    (G.potts (fun _ ↦ Real.exp β - 1) hv (Fin q)).expect
        (fun σ ↦ if ∀ x ∈ S, σ x = 0 then (1 : ℝ) else 0) *
      ((q : ℝ) ^ #S * Real.exp ((β * (#(inside G S) + ∑ w, (#(star G S w) : ℝ)) +
        ∑ x ∈ S, b x) / q - β * #(inside G S))) ≤
      (G.potts (fun _ ↦ Real.exp β - 1) hv (Fin q)).expect
        (fun σ ↦ Real.exp (∑ x, b x * hit σ x)) := by
  set μ := G.potts (fun _ ↦ Real.exp β - 1) hv (Fin q) with hμ
  set m := (β * (#(inside G S) + ∑ w, (#(star G S w) : ℝ)) + ∑ x ∈ S, b x) / q
  let Φ : (V → Fin q) → ℝ := fun τ ↦ μ.mass τ * Real.exp (∑ x, b x * hit τ x)
  have hΦ (τ) : 0 ≤ Φ τ := mul_nonneg (μ.nonneg τ) (Real.exp_pos _).le
  have hpoint (σ : V → Fin q) (hσ : ∀ x ∈ S, σ x = 0) :
      μ.mass σ * ((q : ℝ) ^ #S * Real.exp (m - β * #(inside G S))) ≤ ∑ τ ∈ redraw S σ, Φ τ := by
    refine le_trans (le_of_eq ?_) (jensen_field G S (β := β) hloop b σ)
    have h1 : μ.mass σ = _ := spinMass_pinned G S hσ
    have h2 : ∑ w, β * #(star G S w) * hit σ w = ∑ x ∈ univ \ S, b x * hit σ x := by
      rw [← sum_sdiff (subset_univ S), sum_eq_zero (s := S), add_zero]
      · exact sum_congr rfl fun x hx ↦ by rw [hb x (mem_sdiff.mp hx).2]
      · intro x hx
        have : star G S x = ∅ := filter_eq_empty_iff.mpr fun e _ he ↦ he.1 hx
        simp [this]
    have h3 : Real.exp (m - β * #(inside G S)) =
        Real.exp m * (Real.exp (β * #(inside G S)))⁻¹ := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    rw [h1, h2, h3, Real.exp_add]
    change _ = (q : ℝ) ^ #S * Real.exp m * _
    field_simp
  have hsum : ∑ σ : V → Fin q, (if ∀ x ∈ S, σ x = 0 then
      μ.mass σ * ((q : ℝ) ^ #S * Real.exp (m - β * #(inside G S))) else 0) ≤ ∑ τ, Φ τ := by
    calc _ ≤ ∑ σ : V → Fin q, ∑ τ, if (∀ x ∈ S, σ x = 0) ∧ τ ∈ redraw S σ then Φ τ else 0 := by
          refine sum_le_sum fun σ _ ↦ ?_
          split_ifs with h0
          · simp only [and_iff_right h0]
            rw [← sum_filter, filter_mem_eq_inter, univ_inter]
            exact hpoint σ h0
          · simp [h0]
      _ = ∑ τ : V → Fin q, ∑ σ, if (∀ x ∈ S, σ x = 0) ∧ τ ∈ redraw S σ then Φ τ else 0 :=
          sum_comm
      _ ≤ _ := by
          refine sum_le_sum fun τ _ ↦ ?_
          calc _ ≤ ∑ σ : V → Fin q, if σ = (fun x ↦ if x ∈ S then 0 else τ x) then Φ τ else 0 := by
                refine sum_le_sum fun σ _ ↦ ?_
                split_ifs with h1 h2 h2
                · exact le_rfl
                · refine absurd (funext fun x ↦ ?_) h2
                  split_ifs with hx
                  · exact h1.1 x hx
                  · exact (mem_redraw.mp h1.2 x hx).symm
                · exact hΦ τ
                · exact le_rfl
            _ = _ := by rw [sum_ite_eq' univ]; simp
  unfold Weight.expect
  simp only [smul_eq_mul]
  rw [mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hsum)
    (inv_nonneg.mpr μ.total_pos.le)
  refine sum_congr rfl fun σ _ ↦ ?_
  split_ifs <;> simp

/-- If an event links all of `S` to a root, its probability is at most `q` times the probability
that all of `S` has the first color. -/
theorem linked_le_pin {t : ℝ} (hv : ∀ _ : E, 0 ≤ t) (hq : (0 : ℝ) < q) (o : V)
    (F : Finset E → Prop) (hF : ∀ A, F A → ∀ x ∈ S, G.Linked A o x) :
    (G.fk (fun _ ↦ t) hv q hq).expect (fun A ↦ if F A then (1 : ℝ) else 0) ≤
      q * (G.potts (fun _ ↦ t) hv (Fin q)).expect
        (fun σ ↦ if ∀ x ∈ S, σ x = 0 then (1 : ℝ) else 0) := by
  have hq' : ((Fintype.card (Fin q) : ℕ) : ℝ) = q := by rw [Fintype.card_fin]
  have hES := G.edwards_sokal (C := Fin q) (fun _ ↦ t) hv
    (fun σ ↦ if ∀ x ∈ S, σ x = 0 then (1 : ℝ) else 0)
  simp only [hq'] at hES
  rw [hES, ← smul_eq_mul, ← Weight.expect_smul]
  refine Weight.expect_mono _ fun A ↦ ?_
  have hpos : (0 : ℝ) < (q : ℝ) ^ G.count A := by positivity
  have hnn : 0 ≤ ∑ c : G.Cluster A → Fin q,
      if ∀ x ∈ S, (c ∘ G.block A) x = 0 then (1 : ℝ) else 0 :=
    sum_nonneg fun c _ ↦ by split_ifs <;> norm_num
  unfold Network.colorMean
  rw [hq', smul_eq_mul, smul_eq_mul]
  split_ifs with hA
  · have hc := uniform_color_count (C := Fin q) (G.block A o) 0
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hc
    rw [mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ hpos, one_mul]
    refine hc.symm.le.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ ?_) hq.le)
    by_cases h0 : c (G.block A o) = 0
    · have : ∀ x ∈ S, (c ∘ G.block A) x = 0 := fun x hx ↦ by
        have h : G.block A o = G.block A x := hF A hA x hx
        simp only [Function.comp_apply]
        rw [← h, h0]
      beta_reduce
      rw [ite_eq_left h0, ite_eq_left this]
    · beta_reduce
      rw [ite_eq_right h0]
      split_ifs <;> norm_num
  · positivity

end StatMech.Cubic.Sparse
