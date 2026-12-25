module

public import StatMech.Percolation.Irregular.Hidden
public import StatMech.Percolation.Irregular.Weighted
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# How independent edges join the vertices of a network

Three estimates for a finite network with independent edges, whose vertices have weights. The
vertices will be the clusters that exist before the last edges are revealed.

* `prob_dust_le`: many light vertices with few edges remain isolated.
* `prob_cut_le`: if every division of a set of vertices is crossed by many edges on average, then no
  union of clusters divides this set, up to a small probability.
* `prob_two_le`: two clusters of large weight are unlikely.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Joining
open Hidden (prob mem_openBonds prob_closed prob_le_div prob_mono prob_nonneg rates_nonneg)
open Weighted (mass gap)

variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E) {u : E → ℝ≥0}

/-! ### Isolated vertices -/

/-- The edges between `v` and the other vertices. -/
def star (v : V) : Finset E :=
  {e | (G.src e = v ∧ G.dst e ≠ v) ∨ (G.dst e = v ∧ G.src e ≠ v)}

/-- No open edge joins `v` to another vertex. -/
def Alone (ω : E → Bool) (v : V) : Prop := ∀ e ∈ star G v, ω e = false

variable {G}

omit [Fintype V] in
theorem Alone.eq {ω : E → Bool} {v w : V} (h : Alone G ω v)
    (hl : G.Linked (openBonds ω) v w) : w = v := by
  refine (G.eq_of_compatible _ (σ := fun x ↦ x = v) (fun e he ↦ propext ?_) hl).mp rfl
  have ho := mem_openBonds.mp he
  have hn : e ∉ star G v := fun hs ↦ by
    rw [h e hs] at ho
    exact absurd ho (by simp)
  simp only [star, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at hn
  exact ⟨hn.1, hn.2⟩

variable (G)

/-- The total weight of the isolated vertices of `D`. -/
def dust (D : Finset V) (x : V → ℝ) (ω : E → Bool) : ℝ := ∑ v ∈ D, if Alone G ω v then x v else 0

variable {D : Finset V} {x : V → ℝ} {a κ₀ κ₁ : ℝ}

omit [Fintype V] in
theorem prob_alone_and (v w : V) : prob u (fun ω ↦ Alone G ω v ∧ Alone G ω w) =
    prob u (fun ω ↦ Alone G ω v) * prob u (fun ω ↦ Alone G ω w) *
      Real.exp (∑ e ∈ star G v ∩ star G w, (u e : ℝ)) := by
  have h : (fun ω ↦ Alone G ω v ∧ Alone G ω w) =
      fun ω : E → Bool ↦ ∀ e ∈ star G v ∪ star G w, ω e = false := by
    funext ω
    simp only [Alone, mem_union, or_imp, forall_and]
  simp only [h]
  unfold Alone
  rw [prob_closed, prob_closed, prob_closed, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have := sum_union_inter (s₁ := star G v) (s₂ := star G w) (f := fun e ↦ (u e : ℝ))
  linarith

omit [Fintype V] in
/-- **Light vertices.** If every vertex of `D` has few edges on average, then the isolated vertices
of `D` have at least a fixed share of the weight of `D`. -/
theorem prob_dust_le (hx : ∀ v ∈ D, 0 ≤ x v) (hxa : ∀ v ∈ D, x v ≤ a)
    (h₀ : ∀ v ∈ D, ∑ e ∈ star G v, (u e : ℝ) ≤ κ₀)
    (h₁ : ∀ v ∈ D, ∀ w ∈ D, v ≠ w → ∑ e ∈ star G v ∩ star G w, (u e : ℝ) ≤ κ₁)
    (hξ : 0 < ∑ v ∈ D, x v) :
    prob u (fun ω ↦ dust G D x ω ≤ Real.exp (-κ₀) * (∑ v ∈ D, x v) / 2) ≤
      4 * (a * Real.exp κ₀ / ∑ v ∈ D, x v + (Real.exp κ₁ - 1)) := by
  set ξ := ∑ v ∈ D, x v
  let p (v : V) : ℝ := prob u fun ω ↦ Alone G ω v
  have hp (v : V) (hv : v ∈ D) : Real.exp (-κ₀) ≤ p v := by
    change _ ≤ prob u fun ω ↦ Alone G ω v
    unfold Alone
    rw [prob_closed]
    exact Real.exp_le_exp.mpr (neg_le_neg (h₀ v hv))
  have hp₀ (v : V) : 0 ≤ p v := prob_nonneg _ _
  set m := ∑ v ∈ D, x v * p v
  have hm : Real.exp (-κ₀) * ξ ≤ m := by
    rw [mul_sum]
    exact sum_le_sum fun v hv ↦ (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (hp v hv) (hx v hv))
  have hm₀ : 0 < m := (mul_pos (Real.exp_pos _) hξ).trans_le hm
  have hmean : bitMean (fun e ↦ (u e : ℝ)) (dust G D x) = m := by
    unfold dust
    rw [bitMean_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    change _ = x v * bitMean _ _
    rw [← bitMean_const_mul]
    congr 1
    funext ω
    rw [mul_ite, mul_one, mul_zero]
  have hsq : bitMean (fun e ↦ (u e : ℝ)) (fun ω ↦ dust G D x ω ^ 2) ≤
      a * m + Real.exp κ₁ * m ^ 2 := by
    have h (ω : E → Bool) : dust G D x ω ^ 2 = ∑ v ∈ D, ∑ w ∈ D,
        x v * x w * if Alone G ω v ∧ Alone G ω w then 1 else 0 := by
      rw [dust, sq, sum_mul_sum]
      refine sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ ?_
      by_cases h₁ : Alone G ω v <;> by_cases h₂ : Alone G ω w <;> simp [h₁, h₂]
    simp only [h]
    rw [bitMean_sum]
    calc _ = ∑ v ∈ D, ∑ w ∈ D, x v * x w * prob u (fun ω ↦ Alone G ω v ∧ Alone G ω w) := by
          refine sum_congr rfl fun v _ ↦ ?_
          rw [bitMean_sum]
          refine sum_congr rfl fun w _ ↦ ?_
          rw [bitMean_const_mul, prob]
          congr 3
          funext ω
          congr
      _ ≤ ∑ v ∈ D, ∑ w ∈ D, ((if v = w then a * (x v * p v) else 0) +
            Real.exp κ₁ * (x v * p v * (x w * p w))) := by
          refine sum_le_sum fun v hv ↦ sum_le_sum fun w hw ↦ ?_
          have hv₀ := hx v hv
          have hw₀ := hx w hw
          have hn : 0 ≤ Real.exp κ₁ * (x v * p v * (x w * p w)) :=
            mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (mul_nonneg hv₀ (hp₀ v)) (mul_nonneg hw₀ (hp₀ w)))
          split_ifs with hvw
          · subst hvw
            have h₃ : prob u (fun ω ↦ Alone G ω v ∧ Alone G ω v) = p v := by
              simp only [and_self]
              rfl
            rw [h₃]
            have h₄ : x v * x v * p v ≤ a * (x v * p v) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (hxa v hv) (mul_nonneg hv₀ (hp₀ v))
            linarith
          · rw [prob_alone_and, zero_add]
            have h₃ := Real.exp_le_exp.mpr (h₁ v hv w hw hvw)
            calc _ = x v * p v * (x w * p w) *
                  Real.exp (∑ e ∈ star G v ∩ star G w, (u e : ℝ)) := by ring
              _ ≤ x v * p v * (x w * p w) * Real.exp κ₁ := mul_le_mul_of_nonneg_left h₃
                  (mul_nonneg (mul_nonneg hv₀ (hp₀ v)) (mul_nonneg hw₀ (hp₀ w)))
              _ = _ := mul_comm _ _
      _ = _ := by
          simp only [sum_add_distrib, sum_ite_eq, ← mul_sum]
          rw [sum_congr rfl fun v hv ↦ ite_eq_left hv, ← mul_sum, sq, sum_mul_sum]
          simp only [m, mul_sum]
  have hvar : bitMean (fun e ↦ (u e : ℝ)) (fun ω ↦ (dust G D x ω - m) ^ 2) ≤
      a * m + (Real.exp κ₁ - 1) * m ^ 2 := by
    have h (ω : E → Bool) : (dust G D x ω - m) ^ 2 =
        dust G D x ω ^ 2 + (m ^ 2 - 2 * m * dust G D x ω) := by ring
    simp only [h]
    rw [bitMean_add, bitMean_sub, bitMean_const, bitMean_const_mul, hmean]
    linarith
  have hD : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hξ.ne' (by simp only [ξ, h, sum_empty])
  obtain ⟨v₀, hv₀⟩ := hD
  have ha : 0 ≤ a := (hx v₀ hv₀).trans (hxa v₀ hv₀)
  calc _ ≤ bitMean (fun e ↦ (u e : ℝ)) (fun ω ↦ (dust G D x ω - m) ^ 2) / (m / 2) ^ 2 := by
        refine prob_le_div (fun ω ↦ sq_nonneg _) (by positivity) fun ω hω ↦ ?_
        have : dust G D x ω ≤ m / 2 := hω.trans (div_le_div_of_nonneg_right hm two_pos.le)
        nlinarith
    _ ≤ (a * m + (Real.exp κ₁ - 1) * m ^ 2) / (m / 2) ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = 4 * (a / m + (Real.exp κ₁ - 1)) := by
        field_simp
        norm_num
    _ ≤ _ := by
        have : a / m ≤ a * Real.exp κ₀ / ξ := by
          calc a / m ≤ a / (Real.exp (-κ₀) * ξ) :=
                div_le_div_of_nonneg_left ha (mul_pos (Real.exp_pos _) hξ) hm
            _ = _ := by
                rw [Real.exp_neg]
                field_simp
        linarith

/-! ### Divisions -/

/-- The edges between `X` and `Y`. -/
def between (X Y : Finset V) : Finset E :=
  {e | (G.src e ∈ X ∧ G.dst e ∈ Y) ∨ (G.src e ∈ Y ∧ G.dst e ∈ X)}

omit [Fintype V] in
theorem mem_between {X Y : Finset V} {e : E} : e ∈ between G X Y ↔
    (G.src e ∈ X ∧ G.dst e ∈ Y) ∨ (G.src e ∈ Y ∧ G.dst e ∈ X) := by
  simp [between]

theorem touch_subset (v : V) :
    ({e | G.src e = v ∨ G.dst e = v} : Finset E) ⊆ between G {v} univ := fun e he ↦ by
  rw [mem_between]
  simpa using (mem_filter.mp he).2

theorem star_subset (v : V) : star G v ⊆ between G {v} {v}ᶜ := fun e he ↦ by
  have he := (mem_filter.mp he).2
  rw [mem_between]
  simpa only [mem_singleton, mem_compl, and_comm (a := G.dst e = v)] using he

omit [Fintype V] in
theorem star_inter_subset {v w : V} (h : v ≠ w) :
    star G v ∩ star G w ⊆ between G {v} {w} := fun e he ↦ by
  obtain ⟨h₁, h₂⟩ := mem_inter.mp he
  have h₁ := (mem_filter.mp h₁).2
  have h₂ := (mem_filter.mp h₂).2
  rw [mem_between]
  simp only [mem_singleton]
  rcases h₁ with ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩ <;> rcases h₂ with ⟨h₂, h₄⟩ | ⟨h₂, h₄⟩
  · exact absurd (h₁.symm.trans h₂) h
  · exact .inl ⟨h₁, h₂⟩
  · exact .inr ⟨h₂, h₁⟩
  · exact absurd (h₁.symm.trans h₂) h

omit [Fintype V] in
/-- **Heavy vertices.** Suppose that at least `w` edges on average cross every division of `H` into
`S` and `H \ S` with the property `Q`. Then no union of clusters divides `H` in this way, up to a
probability of at most `2 ^ |H| exp (-w)`. -/
theorem prob_cut_le (H : Finset V) (Q : Finset V → Prop) {w : ℝ}
    (hQ : ∀ S ⊆ H, Q S → w ≤ ∑ e ∈ between G S (H \ S), (u e : ℝ)) :
    prob u (fun ω ↦ ∃ S : Finset V,
      (∀ x y, G.Linked (openBonds ω) x y → (x ∈ S ↔ y ∈ S)) ∧ Q (H ∩ S)) ≤
      2 ^ #H * Real.exp (-w) := by
  calc _ ≤ prob u (fun ω ↦ ∃ S ∈ H.powerset.filter Q, ∀ e ∈ between G S (H \ S), ω e = false) := by
        refine prob_mono fun ω ⟨S, hS, hq⟩ ↦
          ⟨H ∩ S, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, hq⟩, fun e he ↦ ?_⟩
        by_contra ho
        have hl := hS _ _ (G.edge_linked _ (mem_openBonds.mpr (Bool.eq_true_of_not_eq_false ho)))
        simp only [between, mem_filter, mem_univ, true_and, mem_inter, mem_sdiff, not_and] at he
        rcases he with ⟨⟨_, h₁⟩, h₂, h₃⟩ | ⟨⟨h₂, h₃⟩, _, h₁⟩
        · exact h₃ h₂ (hl.mp h₁)
        · exact h₃ h₂ (hl.mpr h₁)
    _ ≤ ∑ S ∈ H.powerset.filter Q, prob u (fun ω ↦ ∀ e ∈ between G S (H \ S), ω e = false) :=
        Hidden.prob_exists_le _ _ _
    _ ≤ ∑ S ∈ H.powerset.filter Q, Real.exp (-w) := by
        refine sum_le_sum fun S hS ↦ ?_
        obtain ⟨hS, hq⟩ := mem_filter.mp hS
        rw [prob_closed]
        exact Real.exp_le_exp.mpr (neg_le_neg (hQ S (mem_powerset.mp hS) hq))
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact_mod_cast (card_filter_le _ _).trans_eq (card_powerset H)

/-! ### Two clusters -/

variable {ν : V → ℝ} {κ t r : ℝ}

/-- **Two clusters of large weight.** Suppose that the edges at `v` have total probability at most
`κ ν v`, and the edges between two sets of weight at least `t` at least `r`. -/
theorem prob_two_le (hν : ∀ v, 0 ≤ ν v) (ht : 0 < t) (hκt : 1 ≤ κ * t)
    (hκ : ∀ v, ∑ e with G.src e = v ∨ G.dst e = v, (openProb (u e) : ℝ) ≤ κ * ν v) (hr : 0 < r)
    (hcut : ∀ S S' : Finset V, Disjoint S S' → t ≤ ∑ v ∈ S, ν v → t ≤ ∑ v ∈ S', ν v →
      r ≤ ∑ e ∈ between G S S', (openProb (u e) : ℝ)) :
    prob u (fun ω ↦ ∃ x y, ¬G.Linked (openBonds ω) x y ∧ t ≤ mass G ν (openBonds ω) x ∧
      t ≤ mass G ν (openBonds ω) y) ≤ (∑ v, ν v) * (9 * √(κ / t)) / r := by
  have hh : 0 < 1 / t := one_div_pos.mpr ht
  have hhκ : 1 / t ≤ κ := (div_le_iff₀ ht).mpr hκt
  have key := Weighted.sum_gap_le G (u := u) (I := univ) hν hh hhκ hκ
  set c := 1 - Real.exp (-1) with hc
  have hc₁ : 3 / 5 ≤ c := by
    have := Real.exp_neg_one_lt_d9
    rw [hc]
    linarith
  have hhit {m : ℝ} (hm : t ≤ m) : c ≤ Weighted.hit (1 / t) m := by
    refine le_trans (le_of_eq ?_) (Weighted.hit_mono hh.le hm)
    rw [Weighted.hit, one_div_mul_cancel ht.ne']
  have hp₀ (e : E) : (0 : ℝ) ≤ openProb (u e) := (openProb (u e)).2.1
  have hlow : prob u (fun ω ↦ ∃ x y, ¬G.Linked (openBonds ω) x y ∧
      t ≤ mass G ν (openBonds ω) x ∧ t ≤ mass G ν (openBonds ω) y) ≤
      (∑ e, (openProb (u e) : ℝ) *
        bitMean (fun e ↦ u e) (fun ω ↦ gap G ν (1 / t) (openBonds ω) e)) / (r * (c * c)) := by
    simp only [← bitMean_const_mul]
    rw [← bitMean_sum]
    refine prob_le_div (fun ω ↦ sum_nonneg fun e _ ↦ mul_nonneg (hp₀ e)
      (Weighted.gap_nonneg G hν hh.le _ e)) (by positivity) fun ω ⟨x, y, hxy, hx, hy⟩ ↦ ?_
    have hd : Disjoint ({z | G.Linked (openBonds ω) x z} : Finset V)
        ({z | G.Linked (openBonds ω) y z} : Finset V) := disjoint_left.mpr fun z hz hz' ↦ by
      have h₁ : G.Linked (openBonds ω) x z := (mem_filter.mp hz).2
      have h₂ : G.Linked (openBonds ω) y z := (mem_filter.mp hz').2
      exact hxy (h₁.trans h₂.symm)
    refine le_trans (mul_le_mul_of_nonneg_right (hcut _ _ hd hx hy) (by positivity)) ?_
    rw [sum_mul]
    refine (sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (?_ :
      c * c ≤ gap G ν (1 / t) (openBonds ω) e) (hp₀ e)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ ↦ mul_nonneg (hp₀ e)
        (Weighted.gap_nonneg G hν hh.le _ e))
    have hc₀ : 0 ≤ c := by linarith
    rcases (mem_between G).mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      replace h₁ := (mem_filter.mp h₁).2 <;> replace h₂ := (mem_filter.mp h₂).2
    · have hn : ¬G.Linked (openBonds ω) (G.src e) (G.dst e) :=
        fun h ↦ hxy ((h₁.trans h).trans h₂.symm)
      rw [gap, ite_eq_right hn,
        ← Weighted.mass_eq_of_linked G h₁, ← Weighted.mass_eq_of_linked G h₂]
      exact mul_le_mul (hhit hx) (hhit hy) hc₀ (hc₀.trans (hhit hx))
    · have hn : ¬G.Linked (openBonds ω) (G.src e) (G.dst e) :=
        fun h ↦ hxy ((h₁.trans h).trans h₂.symm).symm
      rw [gap, ite_eq_right hn,
        ← Weighted.mass_eq_of_linked G h₁, ← Weighted.mass_eq_of_linked G h₂]
      exact mul_le_mul (hhit hy) (hhit hx) hc₀ (hc₀.trans (hhit hy))
  refine hlow.trans ((div_le_div_of_nonneg_right key (by positivity)).trans ?_)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hr]
  have hc₂ : 1 / 3 ≤ c * c := by nlinarith
  have hs : 0 ≤ (∑ v, ν v) * √(κ / t) :=
    mul_nonneg (sum_nonneg fun v _ ↦ hν v) (Real.sqrt_nonneg _)
  calc _ = (∑ v, ν v) * √(κ / t) * r * 3 := by ring
    _ ≤ (∑ v, ν v) * √(κ / t) * r * (9 * (c * c)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hs hr.le)
    _ = _ := by ring

end Joining
end StatMech.Excess
