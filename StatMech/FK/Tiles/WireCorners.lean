module

public import StatMech.FK.Tiles.Occupation
public import StatMech.Potts.WiringTilt

/-!
# Occupation bounds after restoring through wires

A deterministic list of vertex identifications contracts a split network without changing
its bond labels. Each identification removes at most one cluster. A four-entry comparison
therefore costs at most two factors of the cluster weight per identification.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Occupation

/-- A contracted network with the current representative of each original vertex. -/
structure WireState (V E : Type) where
  vertex : Type
  [fin : Fintype vertex]
  net : Network vertex E
  rep : V → vertex

attribute [instance] WireState.fin

variable {V E : Type}

/-- Contract the current images of the two endpoints, even if they already agree. -/
def WireState.join (s : WireState V E) (p : V × V) : WireState V E where
  vertex := {z : s.vertex // z ≠ s.rep p.2 ∨ s.rep p.1 = s.rep p.2}
  net := s.net.wire (s.rep p.1) (s.rep p.2)
  rep := Network.wireMap (s.rep p.1) (s.rep p.2) ∘ s.rep

variable [Fintype V] {G : Network V E} {ps : List (V × V)} {k : ℕ}

/-- Apply the pairs from left to right. Endpoints always refer to the original graph. -/
def wireList (G : Network V E) (ps : List (V × V)) : WireState V E :=
  ps.foldl WireState.join { vertex := V, net := G, rep := id }

theorem wireList_snoc (G : Network V E) (ps : List (V × V)) (p : V × V) :
    wireList G (ps ++ [p]) = (wireList G ps).join p := by
  rw [wireList, List.foldl_append]
  rfl

/-- The cluster deficit is bounded pointwise, with isolated vertices included. -/
theorem count_wireList (G : Network V E) (hk : ps.length ≤ k) (A : Finset E) :
    (wireList G ps).net.count A ≤ G.count A ∧
    G.count A ≤ (wireList G ps).net.count A + k := by
  induction ps using List.reverseRecOn generalizing k with
  | nil => exact ⟨le_rfl, Nat.le_add_right _ k⟩
  | append_singleton ps p ih =>
    have prev := ih (le_refl ps.length)
    rw [wireList_snoc]
    set s := wireList G ps
    have step : (s.join p).net.count A + (if s.net.Linked A (s.rep p.1) (s.rep p.2)
        then 0 else 1) = s.net.count A := s.net.count_wire _ _ A
    rw [List.length_append, List.length_singleton] at hk
    split at step <;> omega

variable {v : E → ℝ} {q C : ℝ}

/-- For a list fixed independently of the open bonds, the same two bounds hold on
every configuration, including configurations of zero mass. -/
theorem fkMass_wireList (G : Network V E) (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q)
    (hk : ps.length ≤ k) (A : Finset E) :
    (wireList G ps).net.fkMass v q A ≤ G.fkMass v q A ∧
    G.fkMass v q A ≤ q ^ k * (wireList G ps).net.fkMass v q A := by
  obtain ⟨lo, hi⟩ := count_wireList G hk A
  have hb : 0 ≤ Network.bondMass v A := prod_nonneg fun e _ ↦ hv e
  unfold Network.fkMass
  refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq lo) hb, ?_⟩
  rw [mul_left_comm, ← pow_add, add_comm k]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hi) hb

variable [Fintype E] [DecidableEq E] {I O : Finset E}

private theorem wire_minor (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (hC : 0 ≤ C)
    (hk : ps.length ≤ k) (a b u w : Finset E)
    (h : let P := table (G.fkMass v q) I O
         P a b * P u w ≤ C * (P a w * P u b)) :
    let T := table ((wireList G ps).net.fkMass v q) I O
    T a b * T u w ≤ q ^ (2 * k) * C * (T a w * T u b) := by
  let P := table (G.fkMass v q) I O
  let T := table ((wireList G ps).net.fkMass v q) I O
  have nn (x y) : 0 ≤ T x y :=
    sum_nonneg fun A _ ↦ (wireList G ps).net.fkMass_nonneg v hv (zero_le_one.trans hq) A
  have lo (x y) : T x y ≤ P x y := sum_le_sum fun A _ ↦ (fkMass_wireList G hv hq hk A).1
  have hi (x y) : P x y ≤ q ^ k * T x y := by
    unfold T table
    rw [mul_sum]
    exact sum_le_sum fun A _ ↦ (fkMass_wireList G hv hq hk A).2
  calc
    T a b * T u w ≤ P a b * P u w :=
      mul_le_mul (lo a b) (lo u w) (nn u w) ((nn a b).trans (lo a b))
    _ ≤ C * (P a w * P u b) := h
    _ ≤ C * (q ^ k * T a w * (q ^ k * T u b)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (hi a w) (hi u b) ((nn u b).trans (lo u b))
        ((nn a w).trans ((lo a w).trans (hi a w)))) hC
    _ = q ^ (2 * k) * C * (T a w * T u b) := by rw [two_mul, pow_add]; ac_rfl

/-- The four-corner test on the split network survives at most `k` identifications,
uniformly in both the graph and the two sets of observed bonds. -/
theorem Corners.wired (h : Corners (table (G.fkMass v q) I O) C)
    (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (hC : 0 ≤ C) (hk : ps.length ≤ k) :
    Corners (table ((wireList G ps).net.fkMass v q) I O) (q ^ (2 * k) * C) :=
  wire_minor hv hq hC hk ∅ ∅ univ univ h

/-- The same loss applies to the full odds bound, without ordering the patterns. -/
theorem Odds.wired (h : Odds (table (G.fkMass v q) I O) C)
    (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (hC : 0 ≤ C) (hk : ps.length ≤ k) :
    Odds (table ((wireList G ps).net.fkMass v q) I O) (q ^ (2 * k) * C) :=
  fun a b u w ↦ wire_minor hv hq hC hk a b u w (h a b u w)

/-- A fixed change in cluster count, for instance from retaining isolated copies of
contracted vertices, contributes a common power of `q` that cancels from the test. -/
theorem Corners.of_count_shift {W : Type} [Fintype W] {H : Network W E} {r s : ℕ}
    (h : Corners (table (G.fkMass v q) I O) C) (hq : 0 < q)
    (count : ∀ A, H.count A + r = G.count A + s) :
    Corners (table (H.fkMass v q) I O) C := by
  let P := table (G.fkMass v q) I O
  let T := table (H.fkMass v q) I O
  have entry (a b) : q ^ r * T a b = q ^ s * P a b := by
    unfold T P table
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    unfold Network.fkMass
    rw [mul_left_comm, mul_left_comm (q ^ s), ← pow_add, ← pow_add,
      add_comm r, count, add_comm s]
  have pair (a b u w) : q ^ r * q ^ r * (T a b * T u w) = q ^ s * q ^ s * (P a b * P u w) := by
    rw [mul_mul_mul_comm, entry, entry, mul_mul_mul_comm]
  apply (mul_le_mul_iff_right₀ (mul_pos (pow_pos hq r) (pow_pos hq r))).mp
  change q ^ r * q ^ r * (T ∅ ∅ * T univ univ) ≤ q ^ r * q ^ r * (C * (T ∅ univ * T univ ∅))
  rw [pair, mul_left_comm (q ^ r * q ^ r), pair, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left h (mul_pos (pow_pos hq s) (pow_pos hq s)).le

end StatMech.Tiles.Occupation
