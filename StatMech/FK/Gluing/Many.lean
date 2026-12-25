module

public import StatMech.FK.Gluing.Rewire
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Many links

If the path has more than `s m` links, then there are at least `m ^ s` ways to choose `s` of them.
For every choice the links are opened. The result determines the choice, and also the old
configuration and the old order up to `2 ^ ((c + 1) s)` cases (`Gluing.fibre_le`). So the total
weight of the configurations with many links is small if `m` is large (`Gluing.sum_many_le`).
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

/-- One element from each of `s` blocks of length `m`. -/
theorem pow_le_choose_mul (m s : ℕ) : m ^ s ≤ (s * m).choose s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [add_mul, one_mul, Nat.add_choose_eq, pow_succ]
    refine le_trans ?_ (single_le_sum (f := fun ij : ℕ × ℕ ↦ (s * m).choose ij.1 * m.choose ij.2)
      (fun _ _ ↦ Nat.zero_le _) (mem_antidiagonal.mpr (show (s, 1).1 + (s, 1).2 = s + 1 from rfl)))
    simpa only [Nat.choose_one_right] using Nat.mul_le_mul_right m ih

variable {V E : Type*} [Fintype V] [Fintype E] {G : Network V E} {v : E → ℝ} {a b q Z : ℝ} {c : ℕ}
variable {B₁ B₂ DA DB D A₀ : Set V} [PseudoMetricSpace V] {r R : ℝ}

variable (G) in
/-- The vertices of the smallest path with a link, for a configuration and an order. -/
def linksOf (v : E → ℝ) (a r R : ℝ) (DA DB D A₀ B₁ B₂ : Set V) (A : Finset E)
    (u : V → Equiv.Perm V) : Finset V :=
  G.links v a R D B₁ (G.core r DA A₀ A (G.pathOf B₁ B₂ DB A u)) (G.pathOf B₁ B₂ DB A u)

variable (G) in
/-- The configurations and orders with an open path from `B₁` to `B₂`, with `A₀` and `B₁` not
joined, and with more than `n` links. -/
def manyLinks (v : E → ℝ) (a r R : ℝ) (DA DB D A₀ B₁ B₂ : Set V) (n : ℕ) :
    Finset (Finset E × (V → Equiv.Perm V)) :=
  {p | (∀ e ∈ p.1, v e ≠ 0) ∧ G.IsPath B₁ B₂ DB p.1 p.2 (G.pathOf B₁ B₂ DB p.1 p.2) ∧
    ¬ G.Joined A₀ B₁ (p.1 ∩ G.within D) ∧ n < #(G.linksOf v a r R DA DB D A₀ B₁ B₂ p.1 p.2)}

variable (G) in
/-- The configurations and orders in `manyLinks`, with a choice of `s` links. -/
def choices (v : E → ℝ) (a r R : ℝ) (DA DB D A₀ B₁ B₂ : Set V) (n s : ℕ) :
    Finset (Σ _ : Finset E × (V → Equiv.Perm V), Finset V) :=
  (G.manyLinks v a r R DA DB D A₀ B₁ B₂ n).sigma fun p ↦
    powersetCard s (G.linksOf v a r R DA DB D A₀ B₁ B₂ p.1 p.2)

variable (G) in
/-- The chosen links are opened. -/
def openLinks (v : E → ℝ) (a r R : ℝ) (DA DB D A₀ B₁ B₂ : Set V)
    (x : Σ _ : Finset E × (V → Equiv.Perm V), Finset V) : Finset E × (V → Equiv.Perm V) :=
  let l := G.pathOf B₁ B₂ DB x.1.1 x.1.2
  let K := G.core r DA A₀ x.1.1 l
  (G.rewire v a R D B₁ K l x.2 x.1.1, G.reorder v a R D B₁ K l x.2 x.1.2)

theorem mem_choices {n s : ℕ} {x : Σ _ : Finset E × (V → Equiv.Perm V), Finset V}
    (hx : x ∈ G.choices v a r R DA DB D A₀ B₁ B₂ n s) : (∀ e ∈ x.1.1, v e ≠ 0) ∧
      G.IsPath B₁ B₂ DB x.1.1 x.1.2 (G.pathOf B₁ B₂ DB x.1.1 x.1.2) ∧
      ¬ G.Joined A₀ B₁ (x.1.1 ∩ G.within D) ∧
      x.2 ⊆ G.links v a R D B₁ (G.core r DA A₀ x.1.1 (G.pathOf B₁ B₂ DB x.1.1 x.1.2))
        (G.pathOf B₁ B₂ DB x.1.1 x.1.2) ∧ #x.2 = s := by
  obtain ⟨h₁, h₂⟩ := mem_sigma.mp hx
  obtain ⟨-, h₃, h₄, h₅, -⟩ := mem_filter.mp h₁
  obtain ⟨h₆, h₇⟩ := mem_powersetCard.mp h₂
  exact ⟨h₃, h₄, h₅, h₆, h₇⟩

namespace Gluing
variable (h : G.Gluing v a b c r R DA DB D A₀ B₁ B₂)
include h

omit [Fintype V] in
theorem card_near_le (T : Finset V) : #(T.biUnion (G.near v R)) ≤ c * #T := by
  refine card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun g _ ↦ h.card_le g

/-- **The old data can be found from the new configuration** up to `2 ^ ((c + 1) s)` cases. -/
theorem fibre_le (ha : 0 < a) (n s : ℕ) (y : Finset E × (V → Equiv.Perm V)) :
    #{x ∈ G.choices v a r R DA DB D A₀ B₁ B₂ n s |
      G.openLinks v a r R DA DB D A₀ B₁ B₂ x = y} ≤ 2 ^ (c * s) * 2 ^ s := by
  obtain ⟨A', u'⟩ := y
  set l := G.pathOf B₁ B₂ DB A' u' with hl
  let T : Finset V := {g | g ∈ l ∧ ∃ x ∈ A₀, G.Linked (A' ∩
    G.within ((D \ {w | w ∈ l}) ∪ {g})) g x}
  let N := T.biUnion (G.near v R)
  have key {x} (hx : x ∈ G.choices v a r R DA DB D A₀ B₁ B₂ n s)
      (hxy : G.openLinks v a r R DA DB D A₀ B₁ B₂ x = (A', u')) :
      G.pathOf B₁ B₂ DB x.1.1 x.1.2 = l ∧ x.2 = T := by
    obtain ⟨-, h₁, h₂, h₃, -⟩ := mem_choices hx
    have hA : (G.openLinks v a r R DA DB D A₀ B₁ B₂ x).1 = A' := congrArg Prod.fst hxy
    have hu : (G.openLinks v a r R DA DB D A₀ B₁ B₂ x).2 = u' := congrArg Prod.snd hxy
    have h₄ : G.pathOf B₁ B₂ DB x.1.1 x.1.2 = l := by
      rw [hl, ← hA, ← hu]
      exact (h.isPath_rewire h₁ h₂ h₃).pathOf_eq.symm
    refine ⟨h₄, ?_⟩
    ext g
    rw [h.mem_iff h₁ h₂ h₃]
    simp only [T, mem_filter, mem_univ, true_and]
    rw [← hA, ← h₄]
    rfl
  rcases Finset.eq_empty_or_nonempty _ with hem | ⟨x, hne⟩
  · exact (card_eq_zero.mpr hem).trans_le (Nat.zero_le _)
  have hT : #T = s := by
    obtain ⟨hx, hxy⟩ := mem_filter.mp hne
    rw [← (key hx hxy).2]
    exact (mem_choices hx).2.2.2.2
  refine (card_le_card_of_injOn (t := N.powerset ×ˢ T.powerset)
    (fun x ↦ (x.1.1 ∩ N, G.early v a R D B₁ (G.core r DA A₀ x.1.1 l) l x.1.2 T))
    (fun x _ ↦ mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (filter_subset _ _)⟩) ?_).trans ?_
  · rintro ⟨⟨A₁, u₁⟩, T₁⟩ h₁ ⟨⟨A₂, u₂⟩, T₂⟩ h₂ h₁₂
    obtain ⟨h₁, h₁'⟩ := mem_filter.mp h₁
    obtain ⟨h₂, h₂'⟩ := mem_filter.mp h₂
    obtain ⟨hl₁, hT₁⟩ := key h₁ h₁'
    obtain ⟨hl₂, hT₂⟩ := key h₂ h₂'
    obtain ⟨hv₁, -, -, hs₁, -⟩ := mem_choices h₁
    obtain ⟨hv₂, -, -, hs₂, -⟩ := mem_choices h₂
    obtain ⟨hA₁, hu₁⟩ := Prod.ext_iff.mp h₁'
    obtain ⟨hA₂, hu₂⟩ := Prod.ext_iff.mp h₂'
    obtain ⟨h₃, h₄⟩ := Prod.ext_iff.mp h₁₂
    dsimp only [openLinks] at hl₁ hl₂ hT₁ hT₂ hv₁ hv₂ hs₁ hs₂ hA₁ hA₂ hu₁ hu₂ h₃ h₄
    subst hT₁ hT₂
    rw [hl₁] at hs₁ hA₁ hu₁
    rw [hl₂] at hs₂ hA₂ hu₂
    have h₅ := rewire_sdiff ha hs₁ hv₁
    have h₆ := rewire_sdiff ha hs₂ hv₂
    rw [hA₁] at h₅
    rw [hA₂] at h₆
    have hAA : A₁ = A₂ := by
      rw [← sdiff_union_inter A₁ N, ← sdiff_union_inter A₂ N, h₃]
      exact congrArg (· ∪ A₂ ∩ N) (h₅.symm.trans h₆)
    subst hAA
    rw [reorder_inj (hu₁.trans hu₂.symm) h₄]
  · rw [card_product, card_powerset, card_powerset, hT]
    refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_)
    exact hT ▸ h.card_near_le T

/-- **Many links are unlikely.** -/
theorem sum_many_le (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (ha : 0 < a) (hZ : 1 ≤ Z)
    (hvZ : ∀ e, v e ≤ Z) (haZ : q / a ≤ Z) (m s : ℕ) :
    (m : ℝ) ^ s * ∑ p ∈ G.manyLinks v a r R DA DB D A₀ B₁ B₂ (s * m),
        (G.fk v hv q (zero_lt_one.trans_le hq)).mass p.1 ≤
      Z ^ (c * s) * (2 ^ (c * s) * 2 ^ s : ℕ) * (Fintype.card (V → Equiv.Perm V) *
        ∑ A, (G.fk v hv q (zero_lt_one.trans_le hq)).mass A) := by
  set μ := G.fk v hv q (zero_lt_one.trans_le hq)
  have h₁ : (m : ℝ) ^ s * ∑ p ∈ G.manyLinks v a r R DA DB D A₀ B₁ B₂ (s * m), μ.mass p.1 ≤
      ∑ x ∈ G.choices v a r R DA DB D A₀ B₁ B₂ (s * m) s, μ.mass x.1.1 := by
    rw [choices, sum_sigma, mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    dsimp only
    rw [sum_const, nsmul_eq_mul, card_powersetCard]
    refine mul_le_mul_of_nonneg_right ?_ (μ.nonneg _)
    exact_mod_cast (pow_le_choose_mul m s).trans
      (Nat.choose_le_choose s (mem_filter.mp hp).2.2.2.2.le)
  have h₂ : ∑ y : Finset E × (V → Equiv.Perm V), μ.mass y.1 =
      Fintype.card (V → Equiv.Perm V) * ∑ A, μ.mass A := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    exact (sum_const (μ.mass A)).trans (by rw [nsmul_eq_mul, card_univ])
  rw [← h₂]
  refine h₁.trans (sum_le_of_map (G.openLinks v a r R DA DB D A₀ B₁ B₂) (fun _ _ ↦ mem_univ _)
    (w' := fun y ↦ μ.mass y.1) (fun y ↦ μ.nonneg y.1) (by positivity) (fun x hx ↦ ?_)
    fun y _ ↦ h.fibre_le ha _ s y)
  obtain ⟨hA, -, -, hT, hs⟩ := mem_choices hx
  refine (fk_mass_le hv hq ha hZ hvZ haZ (A' := (G.openLinks v a r R DA DB D A₀ B₁ B₂ x).1)
    fun e he he' ↦ ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ ?_) (μ.nonneg _))
  · obtain he | he := mem_union.mp he
    · exact absurd (mem_filter.mp he).1 he'
    · exact (of_mem_links hT he).1
  · exact (card_le_card (rewire_symmDiff_subset ha hT hA)).trans (hs ▸ h.card_near_le x.2)

end Gluing

end StatMech.Network
