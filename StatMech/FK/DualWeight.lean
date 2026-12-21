module

public import StatMech.Potts.WiringTilt
public import StatMech.RandomCurrent.Paths
public import Mathlib.Analysis.Real.Sqrt

/-!
# Complementation of finite random-cluster laws

The geometric input is a local test on the two endpoints of each edge. It gives the
component-count identity by inserting one bond at a time, including loops and bridges.
Activities can vary between edges, provided dual activities have product `q` on each edge.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V F E : Type*} (G : Network V E) (D : Network F E)

/-- With no open edges every vertex is its own cluster. -/
theorem count_empty [Fintype V] : G.count ∅ = Fintype.card V := by
  symm
  refine Fintype.card_congr (Equiv.ofBijective (G.block ∅) ⟨?_, ?_⟩)
  · exact fun _ _ h ↦ G.eq_of_compatible ∅ (σ := id) (by simp [Compatible]) h
  · exact fun c ↦ Quotient.inductionOn c fun x ↦ ⟨x, rfl⟩

variable [DecidableEq E]

/-- Inserting an edge whose endpoints already communicate preserves the component count. -/
theorem count_insert_of_linked [Fintype V] (A : Finset E) (e : E)
    (he : G.Linked A (G.src e) (G.dst e)) : G.count (insert e A) = G.count A := by
  apply le_antisymm (G.count_anti A (subset_insert e A))
  have hc : G.Compatible (insert e A) (G.block A) := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact he
    exact G.edge_linked A hb
  let f : G.Cluster (insert e A) → G.Cluster A :=
    Quotient.lift (G.block A) fun _ _ h ↦ G.eq_of_compatible _ hc (Quotient.sound h)
  exact Fintype.card_le_of_surjective f fun c ↦
    Quotient.inductionOn c fun x ↦ ⟨G.block (insert e A) x, rfl⟩

/-- One open bond merges exactly two clusters if its endpoints were separate. -/
theorem count_insert [Fintype V] (A : Finset E) (e : E) :
    G.count (insert e A) + (if G.Linked A (G.src e) (G.dst e) then 0 else 1) =
      G.count A := by
  -- After wiring the endpoints, inserting this edge only adds a loop.
  let H := G.wire (G.src e) (G.dst e)
  have hloop : H.Linked A (H.src e) (H.dst e) :=
    congrArg (H.block A) ((wireMap_eq _ _ _ _).mpr (.inr (.inl ⟨rfl, rfl⟩)))
  have h := G.count_wire (G.src e) (G.dst e) (insert e A)
  rw [ite_eq_left (G.edge_linked _ (mem_insert_self e A)), add_zero,
    H.count_insert_of_linked A e hloop] at h
  rw [← h]
  exact G.count_wire _ _ A

variable [Fintype E]

/-- Delete the test edge on both sides. Exactly one side connects its endpoints
when the other edges are assigned complementarily. -/
def IsDual : Prop :=
  ∀ (A : Finset E) (e : E), e ∉ A →
    (G.Linked A (G.src e) (G.dst e) ↔ ¬ D.Linked (insert e A)ᶜ (D.src e) (D.dst e))

namespace IsDual

variable {G D}

open RandomCurrent in
/-- Binary cycles in the primal graph being exactly the cuts of the dual graph
suffices for the endpoint criterion. No component formula is required. -/
theorem of_cycles_eq_cuts
    (h : ∀ p, flux G p = 0 ↔ ∃ σ : F → Bit, ∀ e, p e = σ (D.src e) + σ (D.dst e)) :
    G.IsDual D := by
  intro A e he
  let B := (insert e A)ᶜ
  constructor
  · intro hp hd
    -- Close the primal path through e. The resulting cut separates the dual endpoints.
    obtain ⟨p, hp, hs⟩ := exists_flux_of_linked G A hp
    have hc : flux G (p + Pi.single e 1) = 0 := by
      rw [flux_add, hp, flux_single, pair_add_self]
    obtain ⟨σ, hσ⟩ := (h _).mp hc
    have hcomp : D.Compatible B σ := by
      intro b hb
      obtain ⟨hne, hout⟩ := not_or.mp (mt mem_insert.mpr (mem_compl.mp hb))
      have ht : σ (D.src b) + σ (D.dst b) = 0 := by
        simpa [hne, hs b hout] using (hσ b).symm
      exact add_right_cancel (ht.trans (bit_add_self _).symm)
    have heq := D.eq_of_compatible B hcomp hd
    have ht := hσ e
    simp [heq, hs e he, bit_add_self] at ht
  · intro hd
    -- Cut around the source cluster in the dual, then remove e from the primal cycle.
    let σ : F → Bit := fun f ↦ if D.block B (D.src e) = D.block B f then 1 else 0
    let p := fun b ↦ σ (D.src b) + σ (D.dst b)
    have hp : flux G p = 0 := (h p).mpr ⟨σ, fun _ ↦ rfl⟩
    refine linked_of_flux G A (p := p + Pi.single e 1) ?_ ?_
    · rw [flux_add, hp, flux_single, zero_add]
    intro b hb
    by_cases hbe : b = e
    · subst b
      have hne : D.block B (D.src e) ≠ D.block B (D.dst e) := hd
      simp [p, σ, hne, bit_add_self]
    have hb' : b ∈ B := mem_compl.mpr (by simp [hbe, hb])
    have heq : D.block B (D.src b) = D.block B (D.dst b) := D.edge_linked B hb'
    simp [p, σ, hbe, heq, bit_add_self]

variable (h : G.IsDual D)
include h

theorem symm : D.IsDual G := by
  intro A e he
  have h' := h (insert e A)ᶜ e (notMem_compl.mpr (mem_insert_self e A))
  rw [insert_compl_insert he, compl_compl] at h'
  rw [h', not_not]

variable [Fintype V] [Fintype F]

/-- Euler's count in a form valid even for disconnected networks. -/
theorem count_compl (A : Finset E) :
    G.count A + D.count univ + A.card = D.count Aᶜ + Fintype.card V := by
  induction A using Finset.induction_on with
  | empty => simp [count_empty, add_comm]
  | @insert e A he ih =>
    have hp := G.count_insert A e
    have hd := D.count_insert (insert e A)ᶜ e
    rw [insert_compl_insert he] at hd
    rw [h A e he] at hp
    rw [card_insert_of_notMem he]
    by_cases hc : D.Linked (insert e A)ᶜ (D.src e) (D.dst e)
    · rw [ite_eq_right (not_not.mpr hc)] at hp
      rw [ite_eq_left hc] at hd
      omega
    · rw [ite_eq_left hc] at hp
      rw [ite_eq_right hc] at hd
      omega

variable {v w : E → ℝ} {q : ℝ}

/-- The primal and dual masses are proportional with a configuration-independent factor.
The cross-multiplied identity needs no division or positivity assumptions. -/
theorem fkMass_compl (hvw : ∀ e, v e * w e = q) (A : Finset E) :
    G.fkMass v q A * D.fkMass w q univ = D.fkMass w q Aᶜ * G.fkMass v q ∅ := by
  have hb : bondMass v A * bondMass w univ = q ^ A.card * bondMass w Aᶜ := by
    unfold bondMass
    rw [← prod_mul_prod_compl A w, ← mul_assoc, ← prod_mul_distrib]
    simp only [hvw, prod_const]
  unfold fkMass
  rw [mul_mul_mul_comm, hb, show bondMass v ∅ = 1 by simp [bondMass], one_mul,
    mul_comm (q ^ A.card), mul_assoc, mul_comm (q ^ A.card), ← pow_add, ← pow_add,
    h.count_compl, count_empty, pow_add, mul_assoc]

omit h [Fintype V] [Fintype F] in
private theorem sum_compl (f : Finset E → ℝ) : ∑ A, f Aᶜ = ∑ A, f A :=
  (show Finset E ≃ Finset E from ⟨Compl.compl, Compl.compl, compl_compl, compl_compl⟩).sum_comp f

/-- For positive cluster weight and nonnegative dual activities the normalized laws
correspond exactly under bond complementation. -/
theorem prob_compl (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hq : 0 < q)
    (hvw : ∀ e, v e * w e = q) (A : Finset E) :
    (G.fk v hv q hq).prob A = (D.fk w hw q hq).prob Aᶜ := by
  let μ := G.fk v hv q hq
  let ν := D.fk w hw q hq
  have hm (B) : μ.mass B * ν.mass univ = ν.mass Bᶜ * μ.mass ∅ := h.fkMass_compl hvw B
  have ht : μ.total * ν.mass univ = ν.total * μ.mass ∅ := by
    simp only [Weight.total, sum_mul, hm]
    exact sum_compl (fun B ↦ ν.mass B * μ.mass ∅)
  have h0 : μ.mass ∅ ≠ 0 := by simp [μ, fk, fkMass, bondMass, hq.ne']
  change μ.prob A = ν.prob Aᶜ
  rw [Weight.prob, Weight.prob, ← div_eq_inv_mul, ← div_eq_inv_mul,
    div_eq_div_iff μ.total_pos.ne' ν.total_pos.ne']
  apply mul_right_cancel₀ h0
  rw [mul_assoc, ← ht, mul_left_comm, hm]
  ac_rfl

/-- Every event transports, including events that inspect all bonds. -/
theorem event_compl (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hq : 0 < q)
    (hvw : ∀ e, v e * w e = q) (P : Finset E → Prop) :
    Wiring.event (G.fk v hv q hq) P = Wiring.event (D.fk w hw q hq) (fun A ↦ P Aᶜ) := by
  rw [Wiring.event, Wiring.event, Weight.expect_prob, Weight.expect_prob, ← sum_compl]
  simp only [h.prob_compl hv hw hq hvw, compl_compl]

/-- The same activity works on both sides at the self-dual value. -/
theorem event_sqrt (hq : 0 < q) (P : Finset E → Prop) :
    Wiring.event (G.fk (fun _ ↦ Real.sqrt q) (fun _ ↦ Real.sqrt_nonneg _) q hq) P =
      Wiring.event (D.fk (fun _ ↦ Real.sqrt q) (fun _ ↦ Real.sqrt_nonneg _) q hq)
        (fun A ↦ P Aᶜ) :=
  h.event_compl _ _ hq (fun _ ↦ Real.mul_self_sqrt hq.le) P

/-- Complementary primal and dual crossing events have probabilities summing to one. -/
theorem event_add_eq_one (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hq : 0 < q)
    (hvw : ∀ e, v e * w e = q) (P Q : Finset E → Prop) (hc : ∀ A, P A ↔ ¬ Q Aᶜ) :
    Wiring.event (G.fk v hv q hq) P + Wiring.event (D.fk w hw q hq) Q = 1 := by
  rw [h.event_compl hv hw hq hvw, Wiring.event, Wiring.event, ← Weight.expect_add]
  have heq : (fun A ↦ (if P Aᶜ then (1 : ℝ) else 0) + (if Q A then 1 else 0)) =
      fun _ ↦ (1 : ℝ) := by
    funext A
    by_cases ha : Q A <;> simp [hc, ha]
  rw [heq, Weight.expect_const]

/-- Test the connection of two terminals by deleting their distinguished bond
from the sampled configuration. Dual terminal events are automatically complementary. -/
theorem linked_erase_add_eq_one (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hq : 0 < q)
    (hvw : ∀ e, v e * w e = q) (e : E) :
    Wiring.event (G.fk v hv q hq) (fun A ↦ G.Linked (A.erase e) (G.src e) (G.dst e)) +
      Wiring.event (D.fk w hw q hq) (fun A ↦ D.Linked (A.erase e) (D.src e) (D.dst e)) = 1 := by
  refine h.event_add_eq_one hv hw hq hvw _ _ fun A ↦ ?_
  have he := h (A.erase e) e (notMem_erase _ _)
  rw [compl_insert, compl_erase, erase_insert_eq_erase] at he
  exact he

end IsDual
end StatMech.Network
