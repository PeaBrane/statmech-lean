module

public import StatMech.FK.Gluing.Many
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gluing for the random-cluster measure on a finite graph

Let `P` be an event that forces the cluster of `A₀` in `DA` to come close to every connected set in
`DB` that meets `B₁` and `B₂`. If `P` is likely, then it is unlikely that `B₁` and `B₂` are joined
in `DB` while `A₀` and `B₁` are not joined in `D` (`exists_gluing_le`). This is Lemma 2.2 of *The
critical random-cluster model on transitive graphs with cluster weight below two*
(10.5281/zenodo.25620835), here for all cluster weights `q ≥ 1` and with explicit dependence of the
exponent on the graph.

The proof compares two cases. If there are few links between the smallest open path and the cluster
of `A₀`, then closing a few edges destroys `P` (`Few.lean`). If there are many links, then we can
open a few of them in many different ways (`Many.lean`).
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network
universe u w

/-- A sum of two geometric terms, one growing and one decreasing, gives a power. -/
theorem le_rpow_of_forall {X ε Q : ℝ} (hQ : 1 ≤ Q) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (h : ∀ s : ℕ, X ≤ Q ^ s * ε + (1 / 2) ^ s) :
    X ≤ 4 * ε ^ (Real.log 2 / Real.log (2 * Q)) := by
  have hQ₂ : 1 < 2 * Q := by linarith
  have hκ : 0 < Real.log 2 / Real.log (2 * Q) :=
    div_pos (Real.log_pos one_lt_two) (Real.log_pos hQ₂)
  obtain rfl | hε := hε.eq_or_lt
  · rw [Real.zero_rpow hκ.ne', mul_zero]
    refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)) fun s ↦ ?_
    simpa using h s
  obtain ⟨s, h₁, h₂⟩ := exists_nat_pow_near (one_le_one_div hε hε₁) hQ₂
  set κ := Real.log 2 / Real.log (2 * Q) with hκ'
  have h₃ : Q ^ s * ε ≤ (1 / 2) ^ s := by
    rw [le_div_iff₀ hε, mul_pow] at h₁
    rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    linarith
  have h₄ : (2 * Q) ^ κ = 2 := by
    rw [Real.rpow_def_of_pos (by linarith), hκ', mul_div_cancel₀ _ (Real.log_pos hQ₂).ne',
      Real.exp_log two_pos]
  have h₅ : (1 / ε) ^ κ ≤ 2 ^ (s + 1) := by
    refine (Real.rpow_le_rpow (by positivity) h₂.le hκ.le).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm _ κ,
      Real.rpow_mul (by linarith), h₄, Real.rpow_natCast]
  have h₆ : (1 / 2 : ℝ) ^ (s + 1) ≤ ε ^ κ := by
    rw [one_div, Real.inv_rpow hε.le] at h₅
    rw [one_div, inv_pow]
    exact inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hε κ) h₅
  have h₇ := h s
  rw [pow_succ] at h₆
  linarith

variable {V E : Type*} [Fintype V] [Fintype E] {G : Network V E} {v : E → ℝ} {a b q Z : ℝ} {c : ℕ}
variable {B₁ B₂ DA DB D A₀ : Set V} [PseudoMetricSpace V] {r R : ℝ}

/-- The bound for the weights, with `s` links to open and `s m` as the threshold between few and
many links. -/
theorem Gluing.sum_le {P : Finset E → Prop} (h : G.Gluing v a b c r R DA DB D A₀ B₁ B₂)
    (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (ha : 0 < a) (hZ : 1 ≤ Z) (hvZ : ∀ e, v e ≤ Z)
    (haZ : q / a ≤ Z)
    (hP : ∀ A, (∀ e ∈ A, v e ≠ 0) → P A → ∀ Y ⊆ DB,
      G.Joined (B₁ ∩ Y) (B₂ ∩ Y) (G.within Y ∩ ({e | v e ≠ 0} : Finset E)) →
      ∃ x ∈ A₀, ∃ z, G.Linked (A ∩ G.within DA) x z ∧ ∃ y ∈ Y, dist z y ≤ r) (m s : ℕ) :
    (m : ℝ) ^ s * ∑ A with G.Joined B₁ B₂ (A ∩ G.within DB) ∧ ¬ G.Joined A₀ B₁ (A ∩ G.within D),
        (G.fk v hv q (zero_lt_one.trans_le hq)).mass A ≤
      (m : ℝ) ^ s * ((2 * Z) ^ (c * (s * m)) *
        ∑ A with ¬ P A, (G.fk v hv q (zero_lt_one.trans_le hq)).mass A) +
      (2 * (2 * Z) ^ c) ^ s * ∑ A, (G.fk v hv q (zero_lt_one.trans_le hq)).mass A := by
  set μ := G.fk v hv q (zero_lt_one.trans_le hq) with hμ
  set M := G.manyLinks v a r R DA DB D A₀ B₁ B₂ (s * m) with hM
  let F (u : V → Equiv.Perm V) : Finset (Finset E) := {A | (∀ e ∈ A, v e ≠ 0) ∧
    G.IsPath B₁ B₂ DB A u (G.pathOf B₁ B₂ DB A u) ∧
      #(G.linksOf v a r R DA DB D A₀ B₁ B₂ A u) ≤ s * m}
  have hU : 0 < (Fintype.card (V → Equiv.Perm V) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h₁ (u : V → Equiv.Perm V) :
      ∑ A with G.Joined B₁ B₂ (A ∩ G.within DB) ∧ ¬ G.Joined A₀ B₁ (A ∩ G.within D), μ.mass A ≤
        ∑ A ∈ F u, μ.mass A + ∑ A with (A, u) ∈ M, μ.mass A := by
    rw [← sum_filter_ne_zero]
    refine (sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦ μ.nonneg A).trans
      ((le_add_of_nonneg_right (sum_nonneg fun A _ ↦ μ.nonneg A)).trans_eq sum_union_inter)
    obtain ⟨hA, hA₀⟩ := mem_filter.mp hA
    obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hA
    have hA' : ∀ e ∈ A, v e ≠ 0 := fun e he h₀ ↦ hA₀ (by
      change bondMass v A * _ = 0
      rw [bondMass, prod_eq_zero he h₀, zero_mul])
    obtain ⟨l, hl⟩ := exists_isPath (u := u) h.subset_right h₁
    have hl : G.IsPath B₁ B₂ DB A u (G.pathOf B₁ B₂ DB A u) := hl.pathOf_eq ▸ hl
    rcases le_or_gt #(G.linksOf v a r R DA DB D A₀ B₁ B₂ A u) (s * m) with h₃ | h₃
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hA', hl, h₃⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨mem_univ _, hA', hl, h₂, h₃⟩⟩)
  have h₂ (u : V → Equiv.Perm V) : ∑ A ∈ F u, μ.mass A ≤
      (2 * Z) ^ (c * (s * m)) * ∑ A with ¬ P A, μ.mass A := by
    refine (h.sum_few_le hv hq ha hZ hvZ haZ hP u (s * m)).trans_eq ?_
    push_cast
    rw [mul_pow]
    ring
  have h₃ : ∑ u, ∑ A with (A, u) ∈ M, μ.mass A = ∑ p ∈ M, μ.mass p.1 := by
    simp_rw [sum_filter]
    rw [sum_comm, ← Fintype.sum_prod_type' (f := fun A u ↦ if (A, u) ∈ M then μ.mass A else 0),
      ← sum_filter]
    simp
  have h₄ := h.sum_many_le (A₀ := A₀) hv hq ha hZ hvZ haZ m s
  have h₅ := sum_le_sum fun u (_ : u ∈ univ) ↦ (h₁ u).trans (add_le_add_left (h₂ u) _)
  rw [sum_const, sum_add_distrib, sum_const, h₃, card_univ, nsmul_eq_mul, nsmul_eq_mul] at h₅
  refine le_of_mul_le_mul_left ?_ hU
  have h₆ := mul_le_mul_of_nonneg_left h₅ (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ s)
  have h₇ : Z ^ (c * s) * ((2 ^ (c * s) * 2 ^ s : ℕ) : ℝ) = (2 * (2 * Z) ^ c) ^ s := by
    push_cast
    rw [mul_pow, ← pow_mul, mul_pow]
    ring
  rw [h₇] at h₄
  linarith

/-- **Gluing.** Let `P` be an event that forces the cluster of `A₀` in `DA` to come close to every
connected set in `DB` that meets `B₁` and `B₂`. If `P` is likely, then it is unlikely that `B₁` and
`B₂` are joined in `DB` while `A₀` and `B₁` are not joined in `D`. The bound is a power of the
probability that `P` fails. The exponent depends only on `q`, on the bounds `a` and `b` for the
activities, and on the number `c` of edges near a vertex. -/
theorem exists_gluing_le {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 < a) (c : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ {V : Type u} {E : Type w} [Fintype V] [PseudoMetricSpace V]
      [Fintype E] (G : Network V E) {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) {l R : ℝ}
      {DA DB D A₀ B₁ B₂ : Set V}, G.Gluing v a b c l R DA DB D A₀ B₁ B₂ →
      ∀ {P : Finset E → Prop},
      (∀ A, (∀ e ∈ A, v e ≠ 0) → P A → ∀ Y ⊆ DB,
        G.Joined (B₁ ∩ Y) (B₂ ∩ Y) (G.within Y ∩ ({e | v e ≠ 0} : Finset E)) →
        ∃ x ∈ A₀, ∃ z, G.Linked (A ∩ G.within DA) x z ∧ ∃ y ∈ Y, dist z y ≤ l) →
      chance (G.fk v hv q (zero_lt_one.trans_le hq))
          (fun A ↦ G.Joined B₁ B₂ (A ∩ G.within DB) ∧ ¬ G.Joined A₀ B₁ (A ∩ G.within D)) ≤
        4 * chance (G.fk v hv q (zero_lt_one.trans_le hq)) (fun A ↦ ¬ P A) ^ κ := by
  set Z := max 1 (max b (q / a)) with hZ'
  have hZ : 1 ≤ Z := le_max_left _ _
  set C := 2 * (2 * Z) ^ c with hC
  have hC₀ : 0 < C := by positivity
  set m := ⌈2 * C⌉₊ with hm'
  have hm : 2 * C ≤ m := Nat.le_ceil _
  have hm₀ : 0 < (m : ℝ) := by linarith
  set Q := (2 * Z) ^ (c * m) with hQ'
  have hQ : 1 ≤ Q := one_le_pow₀ (by linarith)
  have hlog : 0 < Real.log (2 * Q) := Real.log_pos (by linarith)
  refine ⟨Real.log 2 / Real.log (2 * Q), div_pos (Real.log_pos one_lt_two) hlog,
    (div_le_one hlog).mpr (Real.log_le_log two_pos (by linarith)), ?_⟩
  intro V E _ _ _ G v hv l R DA DB D A₀ B₁ B₂ h P hP
  set μ := G.fk v hv q (zero_lt_one.trans_le hq) with hμ
  refine le_rpow_of_forall hQ (chance_nonneg μ _) (chance_le_one μ _) fun s ↦ ?_
  have h₁ := h.sum_le hv hq ha hZ (fun e ↦ (h.act_le e).trans ((le_max_left _ _).trans
    (le_max_right _ _))) ((le_max_right _ _).trans (le_max_right _ _)) hP m s
  have hW := μ.pos
  rw [chance_eq, chance_eq]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [← mul_div_assoc, div_add' _ _ _ hW.ne', div_le_div_iff_of_pos_right hW]
  have h₂ : C ^ s ≤ (m : ℝ) ^ s * (1 / 2) ^ s := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hC₀.le (by linarith) s
  have h₃ : (2 * Z) ^ (c * (s * m)) = Q ^ s := by
    rw [hQ', ← pow_mul]
    congr 1
    ring
  rw [h₃] at h₁
  refine le_of_mul_le_mul_left (h₁.trans ?_) (pow_pos hm₀ s)
  have h₄ := mul_le_mul_of_nonneg_right h₂ hW.le
  linarith

end StatMech.Network
