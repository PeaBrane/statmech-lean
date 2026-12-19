module

public import StatMech.Potts.Correlation
import Mathlib.Tactic.Linarith

/-! Local mixing and one-arm transfer in §§6, 8 of the FK-Ising one-arm paper.
An arbitrary local event can be made increasing by adding the local edge count.
This gives the mixing estimate directly from stochastic domination. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent.Mixing

variable {V E : Type*} [Fintype E]

/-- Probability on bond sets, in particular for a finite marginal of a larger law. -/
def event (μ : Weight (Finset E)) (P : Finset E → Prop) : ℝ :=
  μ.expect fun A ↦ if P A then (1 : ℝ) else 0

def marginal (μ : Weight (Finset E)) (e : E) : ℝ := event μ (fun A ↦ e ∈ A)

def Dominated (μ ν : Weight (Finset E)) : Prop :=
  ∀ f : Finset E → ℝ, Monotone f → μ.expect f ≤ ν.expect f

variable {μ ν : Weight (Finset E)} [DecidableEq E] {W : Finset E} {P : Finset E → Prop}

/-- The observation is determined by the edges in the window. -/
def Local (W : Finset E) (P : Finset E → Prop) : Prop :=
  ∀ A B, W ∩ A = W ∩ B → (P A ↔ P B)

private theorem count_expect (μ : Weight (Finset E)) (W : Finset E) :
    μ.expect (fun A ↦ ((W ∩ A).card : ℝ)) = ∑ e ∈ W, marginal μ e := by
  have h (A : Finset E) : ((W ∩ A).card : ℝ) = ∑ e ∈ W, if e ∈ A then (1 : ℝ) else 0 := by
    rw [← sum_filter, show W.filter (fun e ↦ e ∈ A) = W ∩ A by ext; simp]
    simp
  simp only [h, marginal, event, Weight.expect_prob, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ sum_congr rfl fun A _ ↦ by
    by_cases he : e ∈ A <;> simp [he]

omit [Fintype E] in
private theorem count_add_mono (hl : Local W P) :
    Monotone (fun A ↦ ((W ∩ A).card : ℝ) + if P A then (1 : ℝ) else 0) := by
  intro A B h
  by_cases he : W ∩ A = W ∩ B
  · simp only [he, hl A B he, le_refl]
  have lt : (W ∩ A).card < (W ∩ B).card :=
    card_lt_card (lt_of_le_of_ne (inf_le_inf_left W h) he)
  have hc : ((W ∩ A).card : ℝ) + 1 ≤ ((W ∩ B).card : ℝ) := by exact_mod_cast lt
  dsimp only
  split_ifs <;> linarith

private theorem lower (hd : Dominated μ ν) (hl : Local W P) :
    event μ P - event ν P ≤ ∑ e ∈ W, (marginal ν e - marginal μ e) := by
  have h := hd _ (count_add_mono hl)
  rw [Weight.expect_add, Weight.expect_add, count_expect, count_expect] at h
  rw [sum_sub_distrib]
  unfold event
  linarith only [h]

omit [DecidableEq E] in
private theorem event_not (μ : Weight (Finset E)) (P : Finset E → Prop) :
    event μ (fun A ↦ ¬P A) = 1 - event μ P := by
  rw [eq_sub_iff_add_eq]
  unfold event
  rw [← Weight.expect_add]
  refine Eq.trans ?_ (μ.expect_const (1 : ℝ))
  congr 1
  funext A
  by_cases hp : P A <;> simp [hp]

/-- Total variation on a window is at most the sum of the single-edge gaps.
The event itself need not be increasing. -/
theorem local_mixing (hd : Dominated μ ν) (hl : Local W P) :
    |event ν P - event μ P| ≤ ∑ e ∈ W, (marginal ν e - marginal μ e) := by
  have h := lower hd (P := fun A ↦ ¬P A) (W := W) (fun A B he ↦ not_congr (hl A B he))
  rw [event_not, event_not] at h
  exact abs_le.mpr ⟨by linarith only [lower hd hl], by linarith only [h]⟩

theorem local_mixing_uniform {δ : ℝ} (hd : Dominated μ ν) (hl : Local W P)
    (hδ : ∀ e ∈ W, marginal ν e - marginal μ e ≤ δ) :
    |event ν P - event μ P| ≤ W.card * δ := by
  apply (local_mixing hd hl).trans
  simpa using sum_le_sum hδ

/-- A sandwich by the finite free and wired laws permits the use of finite-volume
edge estimates for a third, intermediate law. -/
theorem local_mixing_sandwich {ρ : Weight (Finset E)} {δ : ℝ}
    (hlo : Dominated ρ μ) (hhi : Dominated μ ν) (hl : Local W P)
    (hδ : ∀ e ∈ W, marginal ν e - marginal ρ e ≤ δ) :
    |event ν P - event μ P| ≤ W.card * δ := by
  apply local_mixing_uniform hhi hl
  intro e he
  have hm : marginal ρ e ≤ marginal μ e :=
    hlo _ (monotone_event (P := fun A ↦ e ∈ A) (fun _ _ h hmem ↦ Finset.mem_of_subset h hmem))
  exact (sub_le_sub_left hm _).trans (hδ e he)

omit [DecidableEq E] in
theorem fk_dominated [Fintype V] (G : Network V E) {v w : E → ℝ} {q : ℝ}
    (hv : ∀ e, 0 ≤ v e) (hvw : v ≤ w) (hq : 1 ≤ q) :
    Dominated (G.fk v hv q (zero_lt_one.trans_le hq))
      (G.fk w (fun e ↦ (hv e).trans (hvw e)) q (zero_lt_one.trans_le hq)) :=
  fun _ hf ↦ G.fk_stochastic_mono hv hvw hq le_rfl hf

variable {G : Network V E} {x y : V} {S T U : Set V}

/-- Connection to a set along genuine edges, before any boundary identifications. -/
def hits (G : Network V E) (x : V) (S : Set V) (A : Finset E) : Prop :=
  ∃ y ∈ S, G.Linked A x y

/-- Edges meeting the interior lie in the window and can only leave via its rim. -/
def Window (G : Network V E) (W : Finset E) (U S : Set V) : Prop :=
  ∀ e, G.src e ∈ U ∨ G.dst e ∈ U →
    e ∈ W ∧ (G.src e ∈ U ∨ G.src e ∈ S) ∧ (G.dst e ∈ U ∨ G.dst e ∈ S)

omit [Fintype E] [DecidableEq E] in
theorem hits_mono : Monotone (hits G x S) := by
  rintro A B h ⟨y, hy, hl⟩
  exact ⟨y, hy, G.linked_mono A h hl⟩

omit [Fintype E] in
/-- First exit from the interior. A compatible coloring witnesses the contrapositive. -/
theorem shrink {A : Finset E} (hW : Window G W U S) (hx : x ∈ U)
    (hout : Disjoint U T) (h : hits G x T A) : hits G x S (W ∩ A) := by
  obtain ⟨y, hy, hxy⟩ := h
  by_contra hS
  let C := fun z ↦ z ∈ U ∧ G.Linked (W ∩ A) x z
  have comp : G.Compatible A C := by
    intro e he
    apply propext
    constructor
    · rintro ⟨hi, hl⟩
      obtain ⟨hw, _, hd⟩ := hW e (.inl hi)
      have h' : G.Linked (W ∩ A) x (G.dst e) :=
        Eq.trans hl (G.edge_linked _ (mem_inter.mpr ⟨hw, he⟩))
      exact ⟨hd.resolve_right (fun hs ↦ hS ⟨_, hs, h'⟩), h'⟩
    · rintro ⟨hi, hl⟩
      obtain ⟨hw, hs, _⟩ := hW e (.inr hi)
      have h' : G.Linked (W ∩ A) x (G.src e) :=
        Eq.trans hl (Eq.symm (G.edge_linked _ (mem_inter.mpr ⟨hw, he⟩)))
      exact ⟨hs.resolve_right (fun ht ↦ hS ⟨_, ht, h'⟩), h'⟩
  have hCy : C y := (G.eq_of_compatible A comp hxy).mp ⟨hx, rfl⟩
  exact Set.disjoint_left.mp hout hCy.1 hy

omit [DecidableEq E] in
private theorem event_mono {Q : Finset E → Prop} (h : ∀ A, P A → Q A) :
    event μ P ≤ event μ Q := by
  apply Weight.expect_mono
  intro A
  by_cases hp : P A
  · simp [hp, h A hp]
  simp [hp]
  split <;> simp

/-- A direct one-arm transfer, using a free one-arm estimate at the smaller
radius. The mixing penalty occurs once, with no loss from taking a square root. -/
theorem one_arm_transfer {δ : ℝ} (hd : Dominated μ ν)
    (hδ : ∀ e ∈ W, marginal ν e - marginal μ e ≤ δ)
    (hW : Window G W U S) (hx : x ∈ U) (hout : Disjoint U T) :
    event ν (hits G x T) ≤ event μ (fun A ↦ hits G x S (W ∩ A)) + W.card * δ := by
  have hl : Local W (fun A ↦ hits G x S (W ∩ A)) := fun _ _ he ↦ by simp only [he]
  refine (event_mono (μ := ν) (fun _ ↦ shrink hW hx hout)).trans ?_
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (local_mixing_uniform hd hl hδ))

/-- Event of two distinct boundary clusters in the observation window. -/
def separate (G : Network V E) (W : Finset E) (x y : V) (S : Set V) (A : Finset E) : Prop :=
  hits G x S (W ∩ A) ∧ hits G y S (W ∩ A) ∧ ¬G.Linked (W ∩ A) x y

/-- The pair bound from the proof of Theorem B. The FK law can live on a
boundary quotient H while connections are tested on the uncontracted network G.
Mixing the intersection before splitting the two cases incurs a single error. -/
theorem fk_pair_transfer {V' : Type*} [Fintype V'] (H : Network V' E) {v : E → ℝ}
    (hv : ∀ e, 0 ≤ v e) {q : ℝ} (hq : 1 ≤ q) {δ : ℝ} {T' : Set V}
    (hd : Dominated μ (H.fk v hv q (zero_lt_one.trans_le hq)))
    (hδ : ∀ e ∈ W, marginal (H.fk v hv q (zero_lt_one.trans_le hq)) e - marginal μ e ≤ δ)
    (hW : Window G W U S) (hx : x ∈ U) (hy : y ∈ U)
    (hout : Disjoint U T) (hout' : Disjoint U T') :
    let ρ := H.fk v hv q (zero_lt_one.trans_le hq)
    event ρ (hits G x T) * event ρ (hits G y T') ≤
      event μ (fun A ↦ G.Linked (W ∩ A) x y) + event μ (separate G W x y S) +
        W.card * δ := by
  let R := fun A ↦ hits G x S (W ∩ A) ∧ hits G y S (W ∩ A)
  have hl : Local W R := by
    intro A B he
    simp only [R, he]
  have split : event μ R ≤
      event μ (fun A ↦ G.Linked (W ∩ A) x y) + event μ (separate G W x y S) := by
    unfold event
    rw [← Weight.expect_add]
    apply Weight.expect_mono
    intro A
    dsimp only
    by_cases h : R A
    · by_cases hc : G.Linked (W ∩ A) x y
      · simp [h, hc, separate]
      have hs : separate G W x y S A := ⟨h.1, h.2, hc⟩
      simp [h, hc, hs]
    simp [h]
    split_ifs <;> norm_num
  have hfk := H.fk_event_product hv hq (P := hits G x T) (Q := hits G y T')
    (R := R) hits_mono hits_mono
    (fun _ h h' ↦ ⟨shrink hW hx hout h, shrink hW hy hout' h'⟩)
  exact hfk.trans ((sub_le_iff_le_add'.mp
    (le_trans (le_abs_self _) (local_mixing_uniform hd hl hδ))).trans
      (add_le_add_left split _))

end StatMech.RandomCurrent.Mixing
