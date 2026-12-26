module

public import StatMech.FK.Tiles.PlacedSchedule
public import StatMech.FK.Tiles.PlaneTransfer
import StatMech.FK.Tiles.PlaneDomination

/-!
# Angular extraction for a finite family of norm diagrams

At fixed mesh, index the combinations by nodes of a graph. Axis paths lead from the
stencil to initial projected configurations. The median rule generates the remaining
configurations, independently of the numerical rate and of the torus size. We use
the same active labels for the projected rule and for the angular bound.

Only a nonzero plane numerator needs this construction. Convergence at the nodes,
the plane angular inequality and the physical realization of the graph remain inputs.
-/

@[expose] public section
noncomputable section
open Filter Real Topology
namespace StatMech.Tiles
open Diagram Diagram.Inventory

/-- Axis edges, starting inventories, and the two norm children of each potential
extraction. Use distinct nodes for distinct histories if necessary. -/
structure AngularFamily (ν : Type*) where
  root : ν
  axis : ν → ν → ν → Prop
  seed : ν → Option (ℕ × Projected)
  child : ν → Bool → ν
  gap : ℝ
  width : ℝ
  pos : 0 < width
  small : width ≤ gap / 4

namespace AngularFamily

variable {ν : Type*} (F : AngularFamily ν) {M : ℕ} {n : ℕ} {C ρ lam : ℝ}

/-- Reachability through just the preliminary and terminal axis cuts. -/
def AxisReach (p : ν) : Prop :=
  Relation.ReflTransGen (SchemeChild fun q e a b ↦ e = 0 ∧ F.axis q a b) F.root p

/-- The upper median of the projected inventory. -/
def Median (U : Projected) (x : ℝ × Bool) : Prop :=
  ∃ xs ys, U.copies = xs ++ x :: ys ∧ xs.length = U.copies.length / 2

/-- The inventory at a reachable node, generated only down to the chosen depth.
A branch with no copies has no median and stops immediately. -/
inductive Live : ν → ℕ → Projected → Prop
  | start {p d U} (reach : F.AxisReach p) (seed : F.seed p = some (d, U)) : Live p d U
  | step {p d U x} (h : Live p (d + 1) U) (safe : U.Safe F.gap) (mid : Median U x)
      (lo : Bool) : Live (F.child p lo) d
        (U.child lo (if lo then x.1 - F.width else x.1 + F.width))

/-- Every norm step, labeled by its parent and insertion type, before assigning rates. -/
def Active (p : ν) (c : Bool) : Prop :=
  ∃ d U x, F.Live p (d + 1) U ∧ U.Safe F.gap ∧ Median U x ∧ c = x.2

/-- The projected configurations carried by the actual combinations at one volume. -/
def realizes (N : ν → Comb M) (d : ℕ) (S : Comb M) (U : Projected) : Prop :=
  ∃ p, F.Live p d U ∧ S = N p

/-- The finite union of the active extractions, with a factor two for transfer.
Neither coinciding combinations nor different insertion types are discarded. -/
def ext (N : ν → Comb M) (C ρ : ℝ) (n : ℕ) : Comb M → ℝ → Comb M → Comb M → Prop :=
  activeExt (ι := {i : ν × Bool // F.Active i.1 i.2})
    (fun i ↦ N i.val.1) (fun i ↦ N (F.child i.val.1 true)) (fun i ↦ N (F.child i.val.1 false))
    (fun i ↦ C - insertion ρ i.val.2 * log n)

/-- The median children and the two insertion rates for exactly this union. -/
theorem rule (N : ν → Comb M) (C ρ : ℝ) (n : ℕ) :
    Projected.Rule (F.realizes N) F.gap F.width fun c S e L R ↦
      F.ext N C ρ n S e L R ∧ e ≤ C + log 2 - insertion ρ c * log n := by
  rintro d S U xs x ys ⟨p, h, rfl⟩ hs he hm
  have mid : Median U x := ⟨xs, ys, he, hm⟩
  have act : F.Active p x.2 := ⟨d, U, x, h, hs, mid, rfl⟩
  refine ⟨C - insertion ρ x.2 * log n + log 2, N (F.child p true), N (F.child p false),
    ⟨⟨⟨(p, x.2), act⟩, rfl, rfl, rfl, rfl⟩, by linarith⟩,
    ⟨_, .step h hs mid true, rfl⟩, ⟨_, .step h hs mid false, rfl⟩⟩

private def step (C ρ : ℝ) (n : ℕ) (p : ν) (e : ℝ) (a b : ν) : Prop :=
  (e = 0 ∧ F.axis p a b) ∨ ∃ c, F.Active p c ∧ e = C - insertion ρ c * log n ∧
    a = F.child p true ∧ b = F.child p false

private theorem reachable (C ρ : ℝ) (n : ℕ) {p : ν} {d : ℕ} {U : Projected}
    (h : F.Live p d U) : Relation.ReflTransGen (SchemeChild (F.step C ρ n)) F.root p := by
  induction h with
  | start reach _ =>
    refine Relation.ReflTransGen.mono ?_ _ _ reach
    rintro _ _ ⟨e, a, b, h, hq⟩
    exact ⟨e, a, b, .inl h, hq⟩
  | @step p d U x h hs hm lo ih =>
    have ha : F.Active p x.2 := ⟨d, U, x, h, hs, hm, rfl⟩
    exact ih.tail ⟨_, _, _, .inr ⟨x.2, ha, rfl, rfl, rfl⟩, by cases lo <;> simp⟩

/-- Squared plane inequality in the normalization of the empty diagram. -/
def Plane (V : ν → ℝ) (C ρ : ℝ) (n : ℕ) : Prop :=
  ∀ p c, F.Active p c →
    V p ^ 2 ≤ exp (2 * (C - insertion ρ c * log n)) * (V (F.child p true) * V (F.child p false))

/-- The unsquared angular estimate with the two exterior reflection norms gives
the hypothesis on plane values, also when either child vanishes. -/
theorem plane_of_norms {W : ν → ℂ} (hn : 0 < n)
    (h : ∀ p c, F.Active p c →
      ‖W p‖ ≤ exp C * (n : ℝ) ^ (-insertion ρ c) *
        (√‖W (F.child p true)‖ * √‖W (F.child p false)‖)) :
    F.Plane (fun p ↦ ‖W p‖) C ρ n := by
  intro p c hc
  have hs := pow_le_pow_left₀ (norm_nonneg _) (h p c hc) 2
  rw [rpow_def_of_pos (Nat.cast_pos.mpr hn), ← exp_add, mul_neg, mul_comm (log n),
    ← sub_eq_add_neg, mul_pow, mul_pow, sq_sqrt (norm_nonneg _), sq_sqrt (norm_nonneg _),
    sq (exp _), ← exp_add, ← two_mul] at hs
  exact hs

variable {ι : Type*} {l : Filter ι} [l.NeBot] {m : ι → ℕ} [∀ k, NeZero (m k)]
  {N : (k : ι) → ν → Comb (m k)} {V : ν → ℝ}

/-- At one fixed mesh, the axis cuts are realized eventually, with no prescribed
choice of cutting line as the volume changes. -/
def Cuts (N : (k : ι) → ν → Comb (m k)) (l : Filter ι) : Prop :=
  ∀ p a b, F.axis p a b → ∀ᶠ k in l, Even (m k) ∧ ∃ r, Axis r (N k p) (N k a) (N k b)

/-- Transfer all the median inequalities at once. The axis bounds follow by taking
limits of the actual cuts. Nonvanishing of the root suffices for the whole graph. -/
theorem eventually_angular [Finite ν]
    (h₀ : 0 < lam) (h₁ : lam < π / 2)
    (hconv : ∀ p, Tendsto (fun k ↦ ‖Comb.value lam (N k p)‖ / ‖(empty (m k)).value lam‖)
      l (𝓝 (V p)))
    (hroot : V F.root ≠ 0) (hcuts : F.Cuts N l) (hp : F.Plane V C ρ n) :
    ∀ᶠ k in l, Design.Angular lam (F.ext (N k) C ρ n) := by
  have hZ : ∀ᶠ k in l, 0 < ‖(empty (m k)).value lam‖ :=
    Eventually.of_forall fun _ ↦ norm_value_empty_pos h₀ (by linarith [pi_pos])
  have bound : ∀ p e a b, F.step C ρ n p e a b →
      V p ^ 2 ≤ exp (2 * e) * (V a * V b) := by
    rintro p e a b (⟨rfl, ha⟩ | ⟨c, hc, rfl, rfl, rfl⟩)
    · rw [mul_zero, exp_zero, one_mul]
      refine plane_cut_le_of_tendsto h₀ h₁ hZ (hconv p) (hconv a) (hconv b) ?_
      filter_upwards [hcuts p a b ha] with k hk
      obtain ⟨he, r, h⟩ := hk
      generalize N k a = L, N k b = R at h ⊢
      cases h with
      | cut ax t hN hclear _ _ =>
        refine ⟨r, ax, t, _, _, he, hN, rfl, rfl, ?_, ?_⟩
        · exact fun q hq ↦ (hclear q (List.mem_append_left _ (List.mem_append_right _ hq))).1
        · exact fun q hq ↦ (hclear q (List.mem_append_right _ hq)).1
    · exact hp p c hc
  refine eventually_extract_of_reachable
    (ι := {i : ν × Bool // F.Active i.1 i.2}) (P := fun i ↦ i.val.1)
    (L := fun i ↦ F.child i.val.1 true) (R := fun i ↦ F.child i.val.1 false)
    (e := fun i ↦ C - insertion ρ i.val.2 * log n) hZ hconv hroot bound ?_ ?_
  · exact fun i ↦ .inr ⟨i.val.2, i.property, rfl, rfl, rfl⟩
  · intro i
    obtain ⟨_, _, _, h, _⟩ := i.property
    exact F.reachable C ρ n h

variable {α : Type*} {f g : α → Bool} {word : List α} {c₀ A δ K η : ℝ} {cells : Bool → SlabCell}
  {plan : SlabPlan f g word (lam / π) c₀ η cells} {J : ℕ}

/-- Geometric and FK data at one volume, indexed by the same nodes as the plane bounds.
The band and support conditions refer to the two actual child combinations. -/
structure Frame (plan : SlabPlan f g word (lam / π) c₀ η cells) (t : TorusStencil)
    (D : ν → Comb t.M) (A δ K : ℝ) (J n : ℕ) where
  root : D F.root = t.D.stencilTerms lam t.v t.l t.m t.a t.b
  r : ℕ
  x : Flag t.M
  y : Flag t.M
  geometry : Geometry lam J r t.D t.v t.l t.m t.a t.b x y
  placed : plan.Placed r (D F.root) (Projected.live (F.realizes D) F.gap)
  P : ℝ
  Q : ℝ
  G : ℝ → ℝ
  features : t.D.FeatureBounds lam c₀ A δ K n P Q G
  lower : exp (budget lam t.D) ≤ t.B * exp K
  B : ℕ
  T : ℕ
  radius : 8 ≤ r
  room : T * 2 ^ (plan.fixed.size - 1) * (2 * (B * r) + 1) < t.M
  support : BoxSupported (B * r) T (D F.root)
  growth : ∀ p c, F.Active p c → ∀ j, BoxSupported (B * r) j (D p) →
    ∀ lo, BoxSupported (B * r) (2 * j) (D (F.child p lo))
  stop : ∀ p d U, F.Live p d U → U.Safe F.gap → d = 0 ∨ U.copies = [] →
    AtLeaf lam A δ K n r P Q G B (T * 2 ^ (plan.fixed.size - 1)) (D p)
  band : ∀ p c, F.Active p c →
    PlacedBand r (D p) (D (F.child p true)) (D (F.child p false))

variable {F} {t : TorusStencil} {D : ν → Comb t.M}

/-- Assemble the projected data without any rate-dependent choice of children. -/
def Frame.data (z : F.Frame plan t D A δ K J n)
    (hC : 0 ≤ C) (hK : plan.inventoryBound * (C + log 2) ≤ K) :
    plan.ProjectedData lam A δ K n z.r z.P z.Q z.G (D F.root) (F.ext D C (lam / π) n) where
  gap := F.gap
  width := F.width
  pos := F.pos
  small := F.small
  realizes := F.realizes D
  placed := z.placed
  overhead := C + log 2
  nonneg := add_nonneg hC (log_pos one_lt_two).le
  cost := hK
  B := z.B
  T := z.T
  radius := z.radius
  room := z.room
  support := z.support
  growth := by
    rintro S e L R ⟨i, rfl, rfl, rfl, rfl⟩ j hj
    have h := z.growth _ _ i.property j hj
    exact ⟨h true, h false⟩
  stop := by
    rintro d S U ⟨p, h, rfl⟩
    exact z.stop p d U h
  step := F.rule D C (lam / π) n
  band := by
    intro S e L R h
    refine Classical.choice ?_
    obtain ⟨i, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨z.band _ _ i.property⟩

/-- The projected scheme and the angular estimate supply the finite stencil hypotheses. -/
theorem Frame.supported (z : F.Frame plan t D A δ K J n)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ) (hJ : plan.fixed.size ≤ J)
    (hC : 0 ≤ C) (hK : plan.inventoryBound * (C + log 2) ≤ K)
    (ha : Design.Angular lam (F.ext D C (lam / π) n)) :
    t.Supported lam c₀ A δ K J n := by
  have hr : |lam / π| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ pi_pos]
    linarith [pi_pos]
  have h := (z.data hC hK).rules
  rw [z.root] at h
  exact h.supported h₀ h₁ hδ hr hJ z.geometry ha z.features z.lower

open TorusStencil

/-- **Fixed-mesh transfer for the actual stencil.** Only when the plane mixed numerator
is nonzero do we require a graph. Its size and the volume threshold may depend on the
mesh and probes. The loss in the angular rate is the same `log 2` at every step.
The normalizer `b` of the six probes is separate from the empty arrow partition. -/
theorem approximated {T : ℕ → TorusStencil} {Ξ : Option (Fin 2) → Bool → ℂ} {b : ℝ}
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ)
    (hM : Tendsto (fun k ↦ ((T k).M : ℕ)) atTop atTop) (hb : 0 < b)
    (hB : Tendsto (fun k ↦ (T k).B) atTop (𝓝 b))
    (hΞ : ∀ e u, Tendsto (fun k ↦ (T k).probe lam e u) atTop (𝓝 (Ξ e u)))
    (active : mixed Ξ ≠ 0 → plan.fixed.size ≤ J ∧ 0 ≤ C ∧
      plan.inventoryBound * (C + log 2) ≤ K ∧
      ∃ (ν : Type) (_ : Finite ν) (F : AngularFamily ν)
        (D : (k : ℕ) → ν → Comb (T k).M) (V : ν → ℝ),
        F.Cuts D atTop ∧ F.Plane V C (lam / π) n ∧
        (∀ p, Tendsto (fun k ↦ ‖Comb.value lam (D k p)‖ / ‖(empty (T k).M).value lam‖)
          atTop (𝓝 (V p))) ∧
        ∀ᶠ k in atTop, Nonempty (F.Frame plan (T k) (D k) A δ K J n)) :
    Approximated lam c₀ A δ K J n (mixed fun e u ↦ Ξ e u / (b : ℂ)) := by
  refine ⟨T, IsLimit.of_probes h₀ h₁ hM hb hB hΞ, fun hw ↦ ?_⟩
  have hn : mixed Ξ ≠ 0 := by
    intro h
    apply hw
    rw [mixed_div, h, zero_div]
  obtain ⟨hJ, hC, hK, ν, hν, F, D, V, hcuts, hp, hconv, hf⟩ := active hn
  have hl := IsLimit.of_probes (T := fun k ↦ { T k with B := 1 }) h₀ h₁ hM
    (B := 1) one_pos tendsto_const_nhds hΞ
  have hlim : Tendsto (fun k ↦ ‖(T k).root lam‖ / ‖(empty (T k).M).value lam‖)
      atTop (𝓝 ‖mixed Ξ‖) := by
    simpa only [denominator, TorusStencil.root, mul_one, Complex.ofReal_one, div_one]
      using hl.converges
  have eq : V F.root = ‖mixed Ξ‖ := by
    refine tendsto_nhds_unique (hconv F.root) (hlim.congr' ?_)
    filter_upwards [hf] with k hk
    obtain ⟨z⟩ := hk
    simp only [z.root, TorusStencil.root, stencil_eq]
  have ha := F.eventually_angular h₀ (by linarith [pi_pos]) hconv
    (eq.symm ▸ norm_ne_zero_iff.mpr hn) hcuts hp
  filter_upwards [hf, ha] with k hk hak _
  exact hk.some.supported h₀ h₁ hδ hJ hC hK hak

end AngularFamily
end StatMech.Tiles
