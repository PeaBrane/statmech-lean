module

public import StatMech.RandomCurrent.Switching

/-!
# Change of correlations under a nonnegative external field

Lemma 6.1 (odd clusters), Ising case. If a second parity has no source connected
to the ghost, remove its entire ghost component. The resulting flow witnesses the
switching event in the smaller graph. A second switching on the full graph controls
the complementary event by a sum of products of correlations.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*}

/-- Product of the spins in a finite set, relative to the ghost spin. -/
def sources (δ : V) (A : Finset V) : (V → Bit) → Bit := ∑ x ∈ A, pair x δ

theorem sources_erase [DecidableEq V] (δ : V) {A : Finset V} {x : V} (hx : x ∈ A) :
    sources δ (A.erase x) = sources δ A + pair x δ := by
  have h : sources δ (A.erase x) + pair x δ = sources δ A :=
    sum_erase_add _ (fun y ↦ pair y δ) hx
  rw [← h, add_assoc, pair_add_self, add_zero]

variable [Fintype E] [DecidableEq E] (G : Network V E)

namespace FieldBound

/-- Edges of odd multiplicity in a single current. -/
def oddBonds (r : E → Bit) : Finset E := univ.filter fun e ↦ r e ≠ 0

theorem oddBonds_subset {J : E → ℝ} {I : Finset E} {p r : E → Bit} {b : E → Bool}
    (hm : jointMass J I p r b ≠ 0) : oddBonds r ⊆ bonds univ b := by
  intro e he
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hj := jointMass_ne hm e
  by_contra hh
  rw [Bool.not_eq_true _ |>.mp hh] at hj
  exact (mem_filter.mp he).2 (joint_closed hj).2

/-- Delete the ghost component, preserving the sources if none reached the ghost. -/
theorem remove_ghost {J : E → ℝ} {I : Finset E} {p r : E → Bit} {b : E → Bool}
    {δ : V} {A : Finset V} (hδ : ∀ e, e ∉ I → G.src e = δ ∨ G.dst e = δ)
    (hm : jointMass J I p r b ≠ 0) (hr : flux G r = sources δ A)
    (ha : ∀ x ∈ A, ¬ G.Linked (oddBonds r) x δ) :
    ∃ w, flux G w = sources δ A ∧ ∀ e, e ∉ bonds I b → w e = 0 := by
  let C := fun v ↦ G.Linked (oddBonds r) v δ
  let w : E → Bit := fun e ↦ if C (G.src e) then 0 else r e
  have hedge (e : E) (h : r e ≠ 0) : C (G.src e) ↔ C (G.dst e) := by
    have hl := G.edge_linked (oddBonds r) (mem_filter.mpr ⟨mem_univ e, h⟩)
    unfold C Network.Linked
    rw [show G.block (oddBonds r) (G.src e) = G.block (oddBonds r) (G.dst e) from hl]
  have hc : C δ := rfl
  refine ⟨w, ?_, ?_⟩
  · funext σ
    let τ : V → Bit := fun v ↦ if C v then σ δ else σ v
    calc
      flux G w σ = flux G r τ := by
        refine sum_congr rfl fun e _ ↦ ?_
        by_cases h : r e = 0
        · simp [w, h]
        simp only [w, τ, hedge e h]
        split <;> simp [bit_add_self]
      _ = sources δ A σ := by
        rw [hr]
        rw [sources, Finset.sum_apply, Finset.sum_apply]
        refine sum_congr rfl fun x hx ↦ ?_
        have hx' : ¬ C x := ha x hx
        simp only [pair, τ, ite_eq_right hx', ite_eq_left hc]
  · intro e he
    by_cases h : r e = 0
    · simp [w, h]
    have hb := (mem_filter.mp (oddBonds_subset hm
      (show e ∈ oddBonds r from mem_filter.mpr ⟨mem_univ e, h⟩))).2
    have hi : e ∉ I := fun h' ↦ he (mem_filter.mpr ⟨h', hb⟩)
    apply ite_eq_left
    rcases hδ e hi with hs | hd
    · rwa [hs]
    · rwa [hedge e h, hd]

variable (J : E → ℝ)

/-- Weight with prescribed sources and a connection available on odd bonds alone. -/
def reach (a : (V → Bit) → Bit) (x δ : V) : ℝ :=
  ∑ r : E → Bit, if flux G r = a ∧ G.Linked (oddBonds r) x δ then mass J r else 0

/-- The same test on the second member of a double current at fixed support. -/
def tested (I : Finset E) (a : (V → Bit) → Bit) (b : E → Bool) (x δ : V) : ℝ :=
  ∑ p : E → Bit, ∑ r : E → Bit,
    if flux G p = 0 ∧ flux G r = a ∧ G.Linked (oddBonds r) x δ
    then jointMass J I p r b else 0

theorem sum_tested (I : Finset E) (a : (V → Bit) → Bit) (x δ : V) :
    ∑ b, tested G J I a b x δ = Z G (mask I J) 0 * reach G J a x δ := by
  unfold tested Z reach
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases hp : flux G p = 0 <;> by_cases hr : flux G r = a ∧ G.Linked (oddBonds r) x δ <;>
    simp [hp, hr, sum_jointMass]

variable {J} (hJ : ∀ e, 0 ≤ J e)
include hJ

theorem tested_nonneg (I : Finset E) (a : (V → Bit) → Bit) (b : E → Bool) (x δ : V) :
    0 ≤ tested G J I a b x δ := by
  unfold tested
  refine sum_nonneg fun p _ ↦ sum_nonneg fun r _ ↦ ?_
  split
  · exact jointMass_nonneg hJ I p r b
  · exact le_rfl

/-- Add an independent current on the full graph to bound a one-current connection. -/
theorem reach_le (a : (V → Bit) → Bit) (x δ : V) :
    Z G J 0 * reach G J a x δ ≤ Z G J (pair x δ) * Z G J (a + pair x δ) := by
  have hmask : mask univ J = J := by ext; simp [mask]
  have hpair : a + pair x δ + pair x δ = a := by rw [add_assoc, pair_add_self, add_zero]
  have ht := sum_tested G J univ a x δ
  have hs := sum_sector G J univ (pair x δ) (a + pair x δ)
  rw [hmask] at ht hs
  rw [← ht, ← hs]
  refine sum_le_sum fun b _ ↦ ?_
  rw [sector_pair_eq_ite, hpair]
  split
  · unfold tested sector
    refine sum_le_sum fun p _ ↦ sum_le_sum fun r _ ↦ ?_
    split
    · rename_i h
      rw [ite_eq_left (And.intro h.1 h.2.1)]
    · split
      · exact jointMass_nonneg hJ univ p r b
      · exact le_rfl
  · rename_i hn
    unfold tested
    refine le_of_eq (sum_eq_zero fun p _ ↦ sum_eq_zero fun r _ ↦ ?_)
    split
    · rename_i hh
      by_contra hm
      exact hn (G.linked_mono _ (oddBonds_subset hm) hh.2.2)
    · rfl

theorem sector_gap (I : Finset E) (δ : V) (A : Finset V)
    (hδ : ∀ e, e ∉ I → G.src e = δ ∨ G.dst e = δ) (b : E → Bool) :
    0 ≤ sector G J I 0 (sources δ A) b - sector G J I (sources δ A) 0 b ∧
    sector G J I 0 (sources δ A) b - sector G J I (sources δ A) 0 b ≤
      ∑ x ∈ A, tested G J I (sources δ A) b x δ := by
  rw [sector_eq_ite G J I (sources δ A), zero_add]
  split
  · rw [sub_self]
    exact ⟨le_rfl, sum_nonneg fun x _ ↦ tested_nonneg G hJ _ _ _ _ _⟩
  rename_i hn
  rw [sub_zero]
  refine ⟨sector_nonneg G hJ _ _ _ _, ?_⟩
  unfold sector tested
  rw [sum_comm (s := A)]
  refine sum_le_sum fun p _ ↦ ?_
  rw [sum_comm (s := A)]
  refine sum_le_sum fun r _ ↦ ?_
  have hnn := jointMass_nonneg hJ I p r b
  have htest (x : V) (_ : x ∈ A) :
      0 ≤ if flux G p = 0 ∧ flux G r = sources δ A ∧ G.Linked (oddBonds r) x δ
        then jointMass J I p r b else 0 := by
    split <;> first | exact hnn | exact le_rfl
  split
  · rename_i h
    by_cases hm : jointMass J I p r b = 0
    · exact hm.le.trans (sum_nonneg htest)
    have hex : ∃ x ∈ A, G.Linked (oddBonds r) x δ := by
      by_contra! ha
      exact hn (remove_ghost G hδ hm h.2 ha)
    obtain ⟨x, hx, hl⟩ := hex
    have hh := single_le_sum htest hx
    rw [ite_eq_left (And.intro h.1 (And.intro h.2 hl))] at hh
    exact hh
  · exact sum_nonneg htest

end FieldBound

open FieldBound

/-- Effect of adding edges at a common ghost. The set can have either parity, since
each insertion uses the spin relative to the ghost. No source mass needs to be positive. -/
theorem field_bound [DecidableEq V] {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (I : Finset E) (δ : V) (A : Finset V)
    (hδ : ∀ e, e ∉ I → G.src e = δ ∨ G.dst e = δ) :
    0 ≤ corr G J (sources δ A) - corr G (mask I J) (sources δ A) ∧
    corr G J (sources δ A) - corr G (mask I J) (sources δ A) ≤
      ∑ x ∈ A, corr G J (pair x δ) * corr G J (sources δ (A.erase x)) := by
  have h₀ := Z_zero_pos G hJ
  have hI : 0 < Z G (mask I J) 0 :=
    Z_zero_pos G fun e ↦ by unfold mask; split; exact hJ e; exact le_rfl
  have h := sector_gap G hJ I δ A hδ
  have hlo := sum_nonneg (s := univ) fun b _ ↦ (h b).1
  have hhi := sum_le_sum (s := univ) fun b _ ↦ (h b).2
  rw [sum_sub_distrib, sum_sector, sum_sector] at hlo hhi
  rw [sum_comm (t := A)] at hhi
  simp only [sum_tested, ← mul_sum] at hhi
  unfold corr
  rw [← mul_div_mul_left (Z G J (sources δ A)) _ hI.ne',
      ← mul_div_mul_right (Z G (mask I J) (sources δ A)) _ h₀.ne', ← sub_div]
  have hden := mul_pos hI h₀
  refine ⟨div_nonneg hlo hden.le, (div_le_div_of_nonneg_right hhi hden.le).trans ?_⟩
  rw [mul_div_mul_left _ _ hI.ne', div_eq_mul_inv, sum_mul]
  refine sum_le_sum fun x hx ↦ ?_
  rw [← div_eq_mul_inv, sources_erase δ hx, div_mul_div_comm,
      ← mul_div_mul_left (reach G J (sources δ A) x δ) _ h₀.ne']
  exact div_le_div_of_nonneg_right (reach_le G hJ _ _ _) (mul_pos h₀ h₀).le

end StatMech.RandomCurrent
