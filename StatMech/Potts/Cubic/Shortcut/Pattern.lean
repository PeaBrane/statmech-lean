module

public import StatMech.Potts.Cubic.Shortcut.Network

/-! # The probability of a rigid open pattern -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Shortcut

variable {V E : Type*} [Fintype E] (G : Network V E) (S : Finset V)

/-- An event that forces `P` open, the other edges inside `S` closed, `S` joined to the root `o`,
and the open edges from each outside vertex `w` to `S` to form a member of `K w`. -/
structure Rigid (o : V) (P : Finset E) (K : V → Finset (Finset E))
    (F : Finset E → Prop) : Prop where
  open_mem : ∀ A, F A → P ⊆ A
  closed : ∀ A, F A → ∀ e ∈ A, e ∈ inside G S → e ∈ P
  star_mem : ∀ A, F A → ∀ w, (A.filter fun e ↦ e ∈ star G S w) ∈ K w
  linked : ∀ A, F A → ∀ x ∈ S, G.Linked A o x

variable {G S} {o : V} {P : Finset E} {K : V → Finset (Finset E)} {F : Finset E → Prop}
variable [Fintype V] {q : ℕ} [NeZero q] {t : ℝ}

/-- Given spins that take the first color on `S`, sum the edge weights of the event. -/
theorem sum_joint_le (h : Rigid G S o P K F) (hP : P ⊆ inside G S) (ht : 0 ≤ t) {b : V → ℝ}
    (hK : ∀ w, ∑ B ∈ K w, t ^ #B ≤ Real.exp (b w)) {σ : V → Fin q} (hσ : ∀ x ∈ S, σ x = 0) :
    ∑ A, (if F A then G.joint (fun _ ↦ t) σ A else 0) ≤
      t ^ #P * far G S t σ * Real.exp (∑ w, b w * if σ w = 0 then 1 else 0) := by
  let g : V ⊕ E → Finset E → ℝ := Sum.elim
    (fun w B ↦ if B ∈ K w then ∏ e ∈ B, rate G t σ e else 0)
    (fun e B ↦ if e ∈ P then (if e ∈ B then t else 0) else
      if e ∈ inside G S then (if e ∈ B then 0 else 1) else ∏ f ∈ B, rate G t σ f)
  have hp (B : Finset E) : 0 ≤ ∏ e ∈ B, rate G t σ e := prod_nonneg fun e _ ↦ rate_nonneg G ht e
  have hg (i B) : 0 ≤ g i B := by
    rcases i with w | e <;> simp only [g, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      first | exact hp B | simp [ht]
  refine (sum_finset_le_prod (label G S) _ g hg fun A ↦ ?_).trans ?_
  · split_ifs with hA
    swap
    · exact prod_nonneg fun i _ ↦ hg i _
    rw [joint_eq, ← prod_fiberwise A (label G S)]
    refine prod_le_prod₀ (fun i _ ↦ hp _) fun i _ ↦ ?_
    rcases i with w | e
    · simp only [g, Sum.elim_inl, label_eq_inl, h.star_mem A hA w, ite_true]
      exact le_rfl
    · simp only [g, Sum.elim_inr]
      split_ifs with h1 h2 h3 h4
      · have : (A.filter fun f ↦ label G S f = .inr e) = {e} := by
          ext f
          simp only [mem_filter, label_eq_inr, mem_singleton]
          refine ⟨fun hf ↦ hf.2.1, fun hf ↦ ?_⟩
          rw [hf]
          exact ⟨h.open_mem A hA h1, rfl, .inl (hP h1)⟩
        rw [this, prod_singleton]
        exact rate_le G ht e
      · exact absurd (mem_filter.mpr ⟨h.open_mem A hA h1,
          (label_eq_inr G S).mpr ⟨rfl, .inl (hP h1)⟩⟩) h2
      · exact absurd (h.closed A hA e (mem_filter.mp h4).1 h3) h1
      · rw [prod_eq_one]
        intro f hf
        obtain ⟨hf', hl⟩ := mem_filter.mp hf
        obtain ⟨rfl, -⟩ := (label_eq_inr G S).mp hl
        exact absurd (h.closed A hA f hf' h3) h1
      · exact le_rfl
  rw [Fintype.prod_sum_type, mul_comm, Real.exp_sum]
  have hstar (w : V) : (univ.filter fun e ↦ label G S e = .inl w) = star G S w := by
    ext e; simp [label_eq_inl]
  refine mul_le_mul (le_of_eq ?_) (prod_le_prod₀ (fun w _ ↦ sum_nonneg fun B _ ↦ hg _ B) ?_)
    (prod_nonneg fun w _ ↦ sum_nonneg fun B _ ↦ hg _ B)
    (mul_nonneg (pow_nonneg ht _) (far_nonneg G S ht))
  · have hfactor (e : E) : ∑ B ∈ (univ.filter fun f ↦ label G S f = .inr e).powerset, g (.inr e) B =
        (if e ∈ P then t else 1) * if e ∈ outside G S then rate G t σ e + 1 else 1 := by
      by_cases hc : e ∈ inside G S ∨ e ∈ outside G S
      · have : (univ.filter fun f ↦ label G S f = .inr e) = {e} := by
          ext f
          simp only [mem_filter, mem_univ, true_and, label_eq_inr, mem_singleton]
          exact ⟨fun hf ↦ hf.1, fun hf ↦ ⟨hf, hf ▸ hc⟩⟩
        rw [this, show ({e} : Finset E).powerset = {∅, {e}} from by
          ext B; simp [subset_singleton_iff], sum_pair (by simp)]
        by_cases h1 : e ∈ inside G S
        · have h2 : e ∉ outside G S := fun h2 ↦
            (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
          by_cases h3 : e ∈ P <;> simp [g, h1, h2, h3]
        · have h3 : e ∉ P := fun h3 ↦ h1 (hP h3)
          simp [g, h1, h3, hc.resolve_left h1, add_comm]
      · have : (univ.filter fun f ↦ label G S f = .inr e) = ∅ := by
          refine filter_eq_empty_iff.mpr fun f _ hf ↦ hc ?_
          obtain ⟨rfl, hf'⟩ := (label_eq_inr G S).mp hf
          exact hf'
        rw [this]
        rw [not_or] at hc
        have h3 : e ∉ P := fun h3 ↦ hc.1 (hP h3)
        simp [g, hc.1, hc.2, h3]
    rw [prod_congr rfl fun e _ ↦ hfactor e, prod_mul_distrib, prod_ite_mem, prod_ite_mem,
      univ_inter, univ_inter, prod_const, far]
  · intro w _
    rw [hstar]
    simp only [g, Sum.elim_inl]
    rw [← sum_filter]
    by_cases hw : σ w = 0
    · simp only [hw, ite_true, mul_one]
      refine (sum_le_sum fun B _ ↦ ?_).trans
        ((sum_le_sum_of_subset_of_nonneg (fun B hB ↦ (mem_filter.mp hB).2)
          fun B _ _ ↦ pow_nonneg ht _).trans (hK w))
      rw [← prod_const]
      exact prod_le_prod₀ (fun e _ ↦ rate_nonneg G ht e) fun e _ ↦ rate_le G ht e
    · simp only [hw, ite_false, mul_zero, Real.exp_zero]
      calc _ ≤ ∑ B ∈ (star G S w).powerset.filter (· ∈ K w), if B = ∅ then (1 : ℝ) else 0 := by
            refine sum_le_sum fun B hB ↦ ?_
            split_ifs with h0
            · simp [h0]
            obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr h0
            refine (prod_eq_zero he ?_).le
            obtain ⟨-, -, hs⟩ := mem_filter.mp (mem_powerset.mp (mem_filter.mp hB).1 he)
            unfold rate
            rcases hs with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
            · rw [hσ _ hs]; simp [hw]
            · rw [hσ _ hs]; simp [Ne.symm hw]
        _ ≤ 1 := by
            rw [sum_ite_eq']
            split_ifs <;> simp

/-- Fixing the color of the root costs a factor `q`, which the colors on `S` then share. -/
theorem fkMass_le (h : Rigid G S o P K F) (ht : 0 ≤ t) {A : Finset E} (hA : F A) :
    G.fkMass (fun _ ↦ t) q A ≤
      q * ∑ σ : V → Fin q, if ∀ x ∈ S, σ x = 0 then G.joint (fun _ ↦ t) σ A else 0 := by
  have hm : 0 ≤ Network.bondMass (fun _ ↦ t) A := prod_nonneg fun _ _ ↦ ht
  have hc := uniform_color_count (C := Fin q) (G.block A o) 0
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hc
  calc G.fkMass (fun _ ↦ t) q A
      = q * ∑ c : G.Cluster A → Fin q,
          Network.bondMass (fun _ ↦ t) A * if c (G.block A o) = 0 then 1 else 0 := by
        rw [← mul_sum, mul_left_comm, hc]; rfl
    _ = q * ∑ σ : V → Fin q, if G.Compatible A σ then
          Network.bondMass (fun _ ↦ t) A * (if σ o = 0 then 1 else 0) else 0 := by
        rw [G.sum_compatible A fun σ : V → Fin q ↦
          Network.bondMass (fun _ ↦ t) A * if σ o = 0 then (1 : ℝ) else 0]
        rfl
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦ ?_) (Nat.cast_nonneg q)
        unfold Network.joint
        by_cases hσ : G.Compatible A σ
        · simp only [hσ, ite_true]
          by_cases h0 : σ o = 0
          · have : ∀ x ∈ S, σ x = 0 := fun x hx ↦
              (G.eq_of_compatible A hσ (h.linked A hA x hx)).symm.trans h0
            simp only [h0, ite_true, mul_one]
            rw [ite_eq_left this]
          · simp only [h0, ite_false, mul_zero]
            split_ifs <;> simp [hm]
        · simp [hσ]

/-- The probability of a rigid pattern is at most a Potts exponential moment. -/
theorem pattern_le (h : Rigid G S o P K F) (hP : P ⊆ inside G S)
    (hloop : ∀ e, G.src e ≠ G.dst e) {β : ℝ} (hβ : 0 ≤ β) (htdef : t = Real.exp β - 1)
    {b : V → ℝ} (hb : ∀ w ∈ S, b w = 0) (hK : ∀ w, ∑ B ∈ K w, t ^ #B ≤ Real.exp (b w))
    (hv : ∀ _ : E, 0 ≤ t) (hq : (0 : ℝ) < q) :
    (G.fk (fun _ ↦ t) hv q hq).expect (fun A ↦ if F A then (1 : ℝ) else 0) ≤
      q * ((1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β)) ^ #P * ((q : ℝ) ^ #S)⁻¹ *
        Real.exp (-(β / q) * ∑ w, (#(star G S w) : ℝ)) *
        (G.potts (fun _ ↦ t) hv (Fin q)).expect
          (fun σ ↦ Real.exp (∑ w, b w * if σ w = 0 then 1 else 0)) := by
  have ht : 0 ≤ t := htdef ▸ sub_nonneg.mpr (Real.one_le_exp hβ)
  let Φ : (V → Fin q) → ℝ := fun σ ↦ Real.exp (∑ w, b w * if σ w = 0 then 1 else 0)
  let Z : ℝ := ∑ A, G.fkMass (fun _ ↦ t) q A
  have hZ : 0 < Z := (G.fk (fun _ ↦ t) hv q hq).pos
  have hZ' : ∑ σ : V → Fin q, G.spinMass (fun _ ↦ t) σ = Z := by
    have := G.partition (fun _ ↦ t) (Fin q)
    rwa [Fintype.card_fin] at this
  let D : ℝ := (q : ℝ) ^ #S * Real.exp (β / q * (#(inside G S) + ∑ w, (#(star G S w) : ℝ)))
  have hD : 0 < D := by positivity
  have hmass : 0 ≤ ∑ σ, Φ σ * G.spinMass (fun _ ↦ t) σ :=
    sum_nonneg fun σ _ ↦ mul_nonneg (Real.exp_pos _).le ((G.potts (fun _ ↦ t) hv (Fin q)).nonneg σ)
  have hspin : D * ∑ σ : V → Fin q, (if ∀ x ∈ S, σ x = 0 then far G S t σ * Φ σ else 0) ≤
      ∑ σ, Φ σ * G.spinMass (fun _ ↦ t) σ := by
    calc _ ≤ ∑ σ : V → Fin q, ∑ τ, if (∀ x ∈ S, σ x = 0) ∧ τ ∈ redraw S σ then
            Φ τ * G.spinMass (fun _ ↦ t) τ else 0 := by
          rw [mul_sum]
          refine sum_le_sum fun σ _ ↦ ?_
          split_ifs with h0
          swap
          · simp [h0]
          have hj := jensen_redraw G S (β := β) hloop σ
          rw [Fintype.card_fin, ← htdef] at hj
          simp only [and_iff_right h0]
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
          calc D * (far G S t σ * Φ σ) = Φ σ * (D * far G S t σ) := by ring
            _ ≤ Φ σ * ∑ τ ∈ redraw S σ, G.spinMass (fun _ ↦ t) τ :=
              mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le
            _ = _ := by
              rw [mul_sum]
              refine sum_congr rfl fun τ hτ ↦ ?_
              have hΦ : Φ σ = Φ τ := by
                refine congrArg Real.exp (sum_congr rfl fun w _ ↦ ?_)
                by_cases hw : w ∈ S
                · simp [hb w hw]
                · rw [mem_redraw.mp hτ w hw]
              rw [hΦ]
      _ = ∑ τ : V → Fin q, ∑ σ, if (∀ x ∈ S, σ x = 0) ∧ τ ∈ redraw S σ then
            Φ τ * G.spinMass (fun _ ↦ t) τ else 0 := sum_comm
      _ ≤ _ := by
          refine sum_le_sum fun τ _ ↦ ?_
          have hn : 0 ≤ Φ τ * G.spinMass (fun _ ↦ t) τ :=
            mul_nonneg (Real.exp_pos _).le ((G.potts (fun _ ↦ t) hv (Fin q)).nonneg τ)
          calc _ ≤ ∑ σ : V → Fin q, if σ = (fun x ↦ if x ∈ S then 0 else τ x) then
                Φ τ * G.spinMass (fun _ ↦ t) τ else 0 := by
                refine sum_le_sum fun σ _ ↦ ?_
                split_ifs with h1 h2 h2
                · exact le_rfl
                · refine absurd (funext fun x ↦ ?_) h2
                  split_ifs with hx
                  · exact h1.1 x hx
                  · exact (mem_redraw.mp h1.2 x hx).symm
                · exact hn
                · exact le_rfl
            _ = _ := by rw [sum_ite_eq' univ]; simp
  have hbond : ∑ A, G.fkMass (fun _ ↦ t) q A * (if F A then (1 : ℝ) else 0) ≤
      q * t ^ #P * ∑ σ : V → Fin q, (if ∀ x ∈ S, σ x = 0 then far G S t σ * Φ σ else 0) := by
    calc _ ≤ ∑ A, q * ∑ σ : V → Fin q, if ∀ x ∈ S, σ x = 0 then
            (if F A then G.joint (fun _ ↦ t) σ A else 0) else 0 := by
          refine sum_le_sum fun A _ ↦ ?_
          split_ifs with hA
          · rw [mul_one]
            exact fkMass_le h ht hA
          · simp
      _ = q * ∑ σ : V → Fin q, if ∀ x ∈ S, σ x = 0 then
            ∑ A, (if F A then G.joint (fun _ ↦ t) σ A else 0) else 0 := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun σ _ ↦ ?_
          split_ifs <;> simp
      _ ≤ q * ∑ σ : V → Fin q, t ^ #P * if ∀ x ∈ S, σ x = 0 then far G S t σ * Φ σ else 0 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦ ?_) hq.le
          split_ifs with h0
          · rw [← mul_assoc]
            exact sum_joint_le h hP ht hK h0
          · simp
      _ = _ := by rw [← mul_sum, mul_assoc]
  have hcost : t ^ #P * D⁻¹ ≤ ((1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β)) ^ #P *
      ((q : ℝ) ^ #S)⁻¹ * Real.exp (-(β / q) * ∑ w, (#(star G S w) : ℝ)) := by
    have h1 : (1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β) = t * Real.exp (-(β / q)) := by
      have e1 : Real.exp ((1 - 1 / q) * β) = Real.exp β * Real.exp (-(β / q)) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (-β) * Real.exp β = 1 := by rw [← Real.exp_add]; simp
      rw [htdef, e1]
      linear_combination -Real.exp (-(β / q)) * e2
    have h2 : Real.exp (-(β / q) * #(inside G S)) ≤ Real.exp (-(β / q)) ^ #P := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_comm (#P : ℝ)]
      have : (#P : ℝ) ≤ #(inside G S) := by exact_mod_cast card_le_card hP
      have : 0 ≤ β / q := div_nonneg hβ hq.le
      nlinarith
    have h3 : D⁻¹ = Real.exp (-(β / q) * #(inside G S)) * ((q : ℝ) ^ #S)⁻¹ *
        Real.exp (-(β / q) * ∑ w, (#(star G S w) : ℝ)) := by
      simp only [D]
      rw [mul_inv, ← Real.exp_neg, mul_add, neg_add, Real.exp_add, neg_mul, neg_mul]
      ring
    rw [h1, h3, mul_pow, ← mul_assoc, ← mul_assoc]
    gcongr
  unfold Weight.expect
  change Z⁻¹ • ∑ A, G.fkMass (fun _ ↦ t) q A • (if F A then (1 : ℝ) else 0) ≤ _ *
    ((∑ σ : V → Fin q, G.spinMass (fun _ ↦ t) σ)⁻¹ • ∑ σ, G.spinMass (fun _ ↦ t) σ • Φ σ)
  rw [hZ']
  simp only [smul_eq_mul]
  calc _ ≤ Z⁻¹ * (q * t ^ #P * (D⁻¹ * ∑ σ, Φ σ * G.spinMass (fun _ ↦ t) σ)) := by
        refine mul_le_mul_of_nonneg_left (hbond.trans ?_) (inv_nonneg.mpr hZ.le)
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq.le (pow_nonneg ht _))
        rwa [← div_eq_inv_mul, le_div_iff₀' hD]
    _ = q * (t ^ #P * D⁻¹) * (Z⁻¹ * ∑ σ, G.spinMass (fun _ ↦ t) σ * Φ σ) := by
        simp_rw [mul_comm (Φ _)]; ring
    _ ≤ q * (_) * _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hq.le) ?_
        refine mul_nonneg (inv_nonneg.mpr hZ.le) ?_
        simpa only [mul_comm] using hmass
    _ = _ := by ring

end StatMech.Cubic.Shortcut
