module

public import StatMech.Finite.Probability
public import StatMech.Potts.WiringTilt

/-!
# Boosting a pair connection through two flower explorations

The first history records the boost, the second a fixed-ratio extraction.
At each leaf a coupling samples the lower and upper configurations. All
bounds are conditional on the preceding history. Only the final coupling
needs to be increasing for the two observables under comparison.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace StatMech.Wiring

variable {Ω : Type*} [Fintype Ω]

/-- A finite two-stage history followed by paired configurations. The two
conditioned laws can use padding with zero mass for varying branch counts. -/
structure FlowerTree (Ω : Type*) [Fintype Ω] where
  H : Type
  F : Type
  [fh : Fintype H]
  [ff : Fintype F]
  initial : Weight H
  next : H → Weight F
  leaf : H → F → Weight (Ω × Ω)
  boosted : H → Prop
  extracted : H → F → Prop
  attached : H → F → Ω → Prop

attribute [instance] FlowerTree.fh FlowerTree.ff

namespace FlowerTree

variable (t : FlowerTree Ω)

def average (f : t.H → t.F → ℝ) : ℝ :=
  t.initial.expect fun h ↦ (t.next h).expect (f h)

def Projects (μ ν : Weight Ω) : Prop :=
  (∀ P, t.average (fun h f ↦ event (t.leaf h f) (P ∘ Prod.fst)) = event μ P) ∧
  (∀ P, t.average (fun h f ↦ event (t.leaf h f) (P ∘ Prod.snd)) = event ν P)

end FlowerTree

/-- A boosting coupling with uniform success bounds at each stage.
The attachment test is applied only to the lower configuration. -/
structure Boosting (μ ν : Weight Ω) (A A' : Ω → Prop) (boost fixed attach : ℝ) where
  tree : FlowerTree Ω
  marginals : tree.Projects μ ν
  fixed_nonneg : 0 ≤ fixed
  attach_nonneg : 0 ≤ attach
  boost_prob : boost ≤ event tree.initial tree.boosted
  fixed_prob : ∀ h, tree.boosted h → fixed ≤ event (tree.next h) (tree.extracted h)
  attach_prob : ∀ h f, tree.boosted h → tree.extracted h f →
    attach ≤ event (tree.leaf h f) (tree.attached h f ∘ Prod.fst)
  mono : ∀ h f a b, 0 < (tree.leaf h f).prob (a, b) → A a → A' b
  gain : ∀ h f a b, tree.boosted h → tree.extracted h f → 0 < (tree.leaf h f).prob (a, b) →
    tree.attached h f a → ¬ A a ∧ A' b

namespace Boosting

variable {μ ν : Weight Ω} {A A' : Ω → Prop} {boost fixed attach : ℝ}

/-- Integrate the gain on good histories, keeping monotonicity on the other histories. -/
private theorem step {X : Type*} [Fintype X] (w : Weight X) {P : X → Prop}
    {p c : ℝ} (hp : p ≤ event w P) (hc : 0 ≤ c) {L U : X → ℝ}
    (h : ∀ x, 0 < w.prob x → (if P x then c else 0) + L x ≤ U x) :
    p * c + w.expect L ≤ w.expect U := by
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hp hc) _) ?_
  simp only [event, Weight.expect_prob, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rcases (w.prob_nonneg x).eq_or_lt with he | hpos
  · simp [← he]
  simpa only [mul_add, mul_assoc, ite_mul, one_mul, zero_mul] using
    mul_le_mul_of_nonneg_left (h x hpos) hpos.le

private theorem leaf (h : Boosting μ ν A A' boost fixed attach) (i : h.tree.H) (f : h.tree.F) :
    (if h.tree.boosted i ∧ h.tree.extracted i f then attach else 0) +
      event (h.tree.leaf i f) (A ∘ Prod.fst) ≤
    event (h.tree.leaf i f) (A' ∘ Prod.snd) := by
  let w := h.tree.leaf i f
  let P (x : Ω × Ω) := h.tree.boosted i ∧ h.tree.extracted i f ∧ h.tree.attached i f x.1
  have hs : (if h.tree.boosted i ∧ h.tree.extracted i f then attach else 0) ≤ event w P := by
    split
    next he => simpa [w, P, he.1, he.2, Function.comp_def] using h.attach_prob i f he.1 he.2
    exact event_nonneg _ _
  rw [← mul_one (ite _ attach 0)]
  apply step w hs zero_le_one
  rintro ⟨a, b⟩ hw
  by_cases ht : P (a, b)
  · obtain ⟨ha, hb⟩ := h.gain i f a b ht.1 ht.2.1 hw ht.2.2
    simp [ht, ha, hb]
  by_cases ha : A a
  · simp [ht, ha, h.mono i f a b hw ha]
  simp [ht, ha]
  split <;> simp

private theorem flower (h : Boosting μ ν A A' boost fixed attach) (i : h.tree.H) :
    (if h.tree.boosted i then fixed * attach else 0) +
      (h.tree.next i).expect (fun f ↦ event (h.tree.leaf i f) (A ∘ Prod.fst)) ≤
    (h.tree.next i).expect (fun f ↦ event (h.tree.leaf i f) (A' ∘ Prod.snd)) := by
  let P := fun f ↦ h.tree.boosted i ∧ h.tree.extracted i f
  have hs : (if h.tree.boosted i then fixed else 0) ≤ event (h.tree.next i) P := by
    split
    next hi => simpa [P, hi] using h.fixed_prob i hi
    exact event_nonneg _ _
  rw [← zero_mul attach, ← ite_mul]
  refine step _ hs h.attach_nonneg fun f _ ↦ ?_
  by_cases hf : h.tree.boosted i ∧ h.tree.extracted i f <;>
    simpa only [P, hf, ite_true, ite_false] using h.leaf i f

/-- The gain in connection probability is at least the product of the boost,
the fixed-scale extraction probability, and the attachment probability. -/
theorem lower (h : Boosting μ ν A A' boost fixed attach) :
    boost * fixed * attach ≤ event ν A' - event μ A := by
  rw [le_sub_iff_add_le, mul_assoc, ← h.marginals.1 A, ← h.marginals.2 A']
  exact step h.tree.initial h.boost_prob (mul_nonneg h.fixed_nonneg h.attach_nonneg)
    fun i _ ↦ h.flower i

end Boosting

open Network
variable {V E : Type*}

/-- Separate attachments of two points to two marked petals. -/
def Attachment (G : Network V E) (p q x y : V) (a : Finset E) : Prop :=
  G.Linked a x p ∧ G.Linked a y q ∧ ¬ G.Linked a p q

/-- Connectivity including a boundary identification. -/
def Wired (G : Network V E) (u v x y : V) (a : Finset E) : Prop :=
  (G.wire u v).Linked a (wireMap u v x) (wireMap u v y)

variable {G : Network V E} {p q u v x y : V} {a b : Finset E}

theorem Attachment.separate (h : Attachment G p q x y a) : ¬ G.Linked a x y :=
  fun hxy ↦ h.2.2 ((Eq.symm h.1).trans (Eq.trans hxy h.2.1))

theorem Wired.of_subset (hab : a ⊆ b) (h : G.Linked a x y) : Wired G u v x y b :=
  (G.wire_linked u v b x y).mpr (.inl (G.linked_mono a hab h))

/-- The two inner petals need not be the original boundary marks. Their
identification can result from the upper exterior and its boundary wiring. -/
theorem Attachment.gain (h : Attachment G p q x y a) (hab : a ⊆ b)
    (hj : Wired G u v p q b) : ¬ G.Linked a x y ∧ Wired G u v x y b := by
  have hx : Wired G u v x p b := Wired.of_subset hab h.1
  have hy : Wired G u v y q b := Wired.of_subset hab h.2.1
  exact ⟨h.separate, Eq.trans hx (Eq.trans hj (Eq.symm hy))⟩

theorem Attachment.wired (h : Attachment G p q x y a) : Wired G p q x y a :=
  (G.wire_linked p q a x y).mpr (.inr (.inl ⟨h.1, h.2.1⟩))

/-- The extra event caused by changing the observable on *fixed* edges
is precisely the two possible orientations of separate attachment. -/
theorem wired_difference_iff :
    Wired G u v x y a ∧ ¬ G.Linked a x y ↔
      Attachment G u v x y a ∨ Attachment G v u x y a := by
  rw [Wired, G.wire_linked]
  constructor
  · rintro ⟨h, hn⟩
    rcases h.resolve_left hn with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact .inl ⟨hx, hy, fun he ↦ hn (Eq.trans hx (Eq.trans he (Eq.symm hy)))⟩
    · exact .inr ⟨hx, hy, fun he ↦ hn (Eq.trans hx (Eq.trans he (Eq.symm hy)))⟩
  · rintro (h | h)
    · exact ⟨.inr (.inl ⟨h.1, h.2.1⟩), h.separate⟩
    exact ⟨.inr (.inr ⟨h.1, h.2.1⟩), h.separate⟩

variable [Fintype E] [DecidableEq E]

/-- Construct the boosting certificate from an edge-increasing coupling.
The geometric input only concerns the two surviving petals. -/
def Boosting.ofPetals {μ ν : Weight (Finset E)} {boost fixed attach : ℝ}
    (t : FlowerTree (Finset E)) (hm : t.Projects μ ν)
    (hf : 0 ≤ fixed) (ha : 0 ≤ attach) (hb : boost ≤ event t.initial t.boosted)
    (he : ∀ i, t.boosted i → fixed ≤ event (t.next i) (t.extracted i))
    (ht : ∀ i f, t.boosted i → t.extracted i f →
      attach ≤ event (t.leaf i f) (t.attached i f ∘ Prod.fst))
    (hi : ∀ i f a b, 0 < (t.leaf i f).prob (a, b) → a ⊆ b)
    (hw : ∀ i f a b, t.boosted i → t.extracted i f → 0 < (t.leaf i f).prob (a, b) →
      t.attached i f a → ∃ p q, Attachment G p q x y a ∧ Wired G u v p q b) :
    Boosting μ ν (fun a ↦ G.Linked a x y) (Wired G u v x y) boost fixed attach where
  tree := t
  marginals := hm
  fixed_nonneg := hf
  attach_nonneg := ha
  boost_prob := hb
  fixed_prob := he
  attach_prob := ht
  mono i f a b h := Wired.of_subset (hi i f a b h)
  gain i f a b h₁ h₂ h₃ h₄ := by
    obtain ⟨p, q, hp, hj⟩ := hw i f a b h₁ h₂ h₃ h₄
    exact hp.gain (hi i f a b h₃) hj

omit [DecidableEq E] in
/-- A terminal flower may instead be compared without choosing a coupling.
Test the new connection on the very same bonds, then use stochastic
monotonicity of the joined FK law. -/
theorem fk_attachment_le [Fintype V] (G : Network V E) (p q x y : V)
    (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (r : ℝ) (hr : 1 ≤ r) :
    event (G.fk v hv r (zero_lt_one.trans_le hr)) (Attachment G p q x y) ≤
      event ((G.wire p q).fk v hv r (zero_lt_one.trans_le hr)) (Wired G p q x y) -
      event (G.fk v hv r (zero_lt_one.trans_le hr)) (fun a ↦ G.Linked a x y) := by
  have hm : Monotone (Wired G p q x y) :=
    fun a _ hab ↦ (G.wire p q).linked_mono a hab
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (G.fk_wire_mono p q v hv r hr hm)
  unfold event
  rw [← Weight.expect_add]
  apply Weight.expect_mono
  intro a
  by_cases ha : Attachment G p q x y a
  · simp [ha, ha.separate, ha.wired]
  by_cases hl : G.Linked a x y
  · have hw : Wired G p q x y a := Wired.of_subset (Subset.refl _) hl
    simp [ha, hl, hw]
  simp only [ite_eq_right ha, ite_eq_right hl]
  split <;> simp

end StatMech.Wiring
