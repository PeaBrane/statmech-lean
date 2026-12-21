module

public import StatMech.FK.FillHoles
public import StatMech.RandomCurrent.Paths

/-! A cut with connected sides in the dual has a connected primal boundary.
Restrict its binary current to one primal component. Its dual potential is
constant on each side, so a jump anywhere forces a jump everywhere. -/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network
open RandomCurrent

variable {V F E : Type*} [Fintype E] (G : Network V E) (D : Network F E)

def rim (S : Set F) : Finset E :=
  univ.filter fun e ↦ ¬ (D.src e ∈ S ↔ D.dst e ∈ S)

@[simp] theorem mem_rim {S : Set F} {e : E} :
    e ∈ D.rim S ↔ ¬ (D.src e ∈ S ↔ D.dst e ∈ S) := by simp [rim]

theorem rim_nonempty (hd : ∀ x y, D.Linked univ x y) {S : Set F}
    {x y : F} (hx : x ∈ S) (hy : y ∉ S) : (D.rim S).Nonempty := by
  by_contra h
  have hc : D.Compatible univ (fun z ↦ z ∈ S) := by
    intro e _
    exact propext (by by_contra he; exact h ⟨e, (D.mem_rim).mpr he⟩)
  exact hy ((D.eq_of_compatible _ hc (hd x y)).mp hx)

private theorem side_constant {S : Set F} {τ : F → Bit} (hS : D.ConnectedOn S)
    (h : ∀ i, D.src i ∈ S → D.dst i ∈ S → τ (D.src i) + τ (D.dst i) = 0)
    {x y : F} (hx : x ∈ S) (hy : y ∈ S) : τ x = τ y := by
  refine D.eq_of_compatible _ ?_ (hS x hx y hy)
  intro i hi
  obtain ⟨hs, hd⟩ := D.mem_inducedBonds.mp hi
  simpa only [add_assoc, bit_add_self, add_zero, zero_add] using
    congrArg (· + τ (D.dst i)) (h i hs hd)

theorem rim_linked
    (hc : ∀ p, flux G p = 0 ↔ ∃ τ : F → Bit, ∀ i, p i = τ (D.src i) + τ (D.dst i))
    {S : Set F} (hs : D.ConnectedOn S) (ht : D.ConnectedOn Sᶜ)
    {e f : E} (he : e ∈ D.rim S) (hf : f ∈ D.rim S) :
    G.Linked (D.rim S) (G.src e) (G.src f) := by
  let u : F → Bit := fun x ↦ if x ∈ S then 1 else 0
  let p : E → Bit := fun i ↦ u (D.src i) + u (D.dst i)
  have hp : flux G p = 0 := (hc p).mpr ⟨u, fun _ ↦ rfl⟩
  have val (i : E) : p i = if i ∈ D.rim S then 1 else 0 := by
    by_cases ha : D.src i ∈ S <;> by_cases hb : D.dst i ∈ S <;>
      simp [p, u, ha, hb, bit_add_self]
  let seen : V → Bit := fun x ↦ if G.block (D.rim S) (G.src e) = G.block (D.rim S) x then 1 else 0
  let q : E → Bit := fun i ↦ p i * seen (G.src i)
  have hq : flux G q = 0 := by
    funext σ
    change flux G q σ = 0
    suffices flux G q σ = flux G p (fun x ↦ seen x * σ x) by rw [this, hp]; rfl
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ D.rim S
    · have hh : seen (G.src i) = seen (G.dst i) := by
        unfold seen
        rw [show G.block (D.rim S) (G.src i) = G.block (D.rim S) (G.dst i) from G.edge_linked _ hi]
      simp only [q, hh, mul_assoc, mul_add]
    simp only [q, val i, ite_eq_right hi, zero_mul]
  obtain ⟨τ, hτ⟩ := (hc q).mp hq
  have off (i : E) (hi : D.src i ∈ S ↔ D.dst i ∈ S) :
      τ (D.src i) + τ (D.dst i) = 0 := by
    rw [← hτ]
    simp [q, val, hi]
  have same {x y} (hx : x ∈ S) (hy : y ∈ S) : τ x = τ y := D.side_constant (τ := τ) hs (fun i a b ↦ off i (iff_of_true a b)) hx hy
  have other {x y} (hx : x ∉ S) (hy : y ∉ S) : τ x = τ y := D.side_constant (τ := τ) ht (fun i a b ↦ off i (iff_of_false a b)) hx hy
  have eq : q f = q e := by
    rw [hτ, hτ]
    have a := D.mem_rim.mp he
    have b := D.mem_rim.mp hf
    by_cases x : D.src e ∈ S <;> by_cases y : D.src f ∈ S
    · exact congrArg₂ (· + ·) (same y x) (other (fun z ↦ b (iff_of_true y z)) (fun z ↦ a (iff_of_true x z)))
    · rw [add_comm]
      exact congrArg₂ (· + ·) (same (by tauto) x) (other y (by exact fun z ↦ a (iff_of_true x z)))
    · rw [add_comm]
      exact congrArg₂ (· + ·) (other (fun z ↦ b (iff_of_true y z)) x) (same y (by tauto))
    exact congrArg₂ (· + ·) (other y x) (same (by tauto) (by tauto))
  have hf1 : seen (G.src f) = 1 := by
    simpa only [q, val, ite_eq_left hf, ite_eq_left he, one_mul, show seen (G.src e) = 1 by simp [seen]] using eq
  by_contra hn
  exact zero_ne_one (α := Bit) (by simpa only [seen, ite_eq_right (show G.block (D.rim S) (G.src e) ≠
    G.block (D.rim S) (G.src f) from hn)] using hf1)

end StatMech.Network
