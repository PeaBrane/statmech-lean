module

public import Init

/-!
# Counting placements with frozen labels

After fixing the other entries of a complete record, a placement is a bijection from
child labels to positions. The geometry must check that swapping any two unpinned
labels preserves feasibility. This file derives the full counting law from those
local moves. The last result allows the deleted spin law to carry a nuisance factor
that depends on the placement and cancels at normalization.
-/
@[expose] public section
namespace StatMech.SpinGlass.Placement

universe u v w t z
variable {A : Type u} {B : Type v}

/-- An unbundled bijection in the core library. -/
def IsBijection (p : A → B) : Prop :=
  ∃ r : B → A, Function.LeftInverse r p ∧ Function.LeftInverse p r

private theorem cancel {p : A → B} (hp : IsBijection p) {x y : A} (h : p x = p y) :
    x = y := by
  obtain ⟨r, hr, _⟩ := hp
  exact (hr x).symm.trans ((congrArg r h).trans (hr y))

/-- Exchange two label indices. -/
def exchange [DecidableEq A] (x y z : A) : A :=
  if z = x then y else if z = y then x else z

section Closure
variable [DecidableEq A] {pin : A → Prop} {p : A → B} {records : List (A → B)}

/-- Align a feasible placement with any prescribed bijection by fixing one label at
a time. Every move stays inside the given list of feasible placements. -/
theorem mem_of_exchanges (labels : List A) (all : ∀ a, a ∈ labels)
    (start : p ∈ records) (valid : ∀ q ∈ records, IsBijection q)
    (move : ∀ q ∈ records, ∀ a b, ¬ pin a → ¬ pin b → q ∘ exchange a b ∈ records)
    (target : A → B) (ht : IsBijection target) (fixed : ∀ a, pin a → target a = p a) :
    target ∈ records := by
  suffices ∀ todo : List A, ∀ q ∈ records, (∀ a, pin a → target a = q a) →
      (∀ a, a ∉ todo → target a = q a) → target ∈ records from
    this labels p start fixed (fun a ha => False.elim (ha (all a)))
  intro todo
  induction todo with
  | nil =>
    intro q hq _ done
    have e : target = q := funext fun a => done a (by simp)
    exact e.symm ▸ hq
  | cons x xs ih =>
    intro q hq frozen done
    by_cases hit : target x = q x
    · apply ih q hq frozen
      intro a ha
      by_cases e : a = x
      · exact e.symm ▸ hit
      · exact done a (by simp [ha, e])
    obtain ⟨r, _, hs⟩ := valid q hq
    let y := r (target x)
    have hy : q y = target x := hs _
    have freeX : ¬ pin x := fun hx => hit (frozen x hx)
    have freeY : ¬ pin y := by
      intro h
      exact freeX ((cancel ht ((frozen y h).trans hy)) ▸ h)
    have keeps (a : A) (h : target a = q a) : target a = (q ∘ exchange x y) a := by
      have hx : a ≠ x := by
        intro e
        exact hit (e ▸ h)
      have hxy : a ≠ y := by
        intro e
        exact hx (cancel ht (h.trans ((congrArg q e).trans hy)))
      simpa [exchange, hx, hxy] using h
    apply ih _ (move q hq x y freeX freeY) (fun a ha => keeps a (frozen a ha))
    intro a ha
    by_cases e : a = x
    · subst a
      simp [exchange, hy]
    · exact keeps a (done a (by simp [e, ha]))

end Closure

variable (pin : A → Prop) [DecidablePred pin]

/-- Index the unpinned positions by their labels in one reference placement. -/
def extend (p : A → B) (σ : {a // ¬ pin a} → {a // ¬ pin a}) (a : A) : B :=
  if h : pin a then p a else p (σ ⟨a, h⟩).val

theorem extend_free (p : A → B) (σ : {a // ¬ pin a} → {a // ¬ pin a})
    (a : {a // ¬ pin a}) : extend pin p σ a.val = p (σ a).val := by
  simp [extend, a.property]

theorem extend_injective {p : A → B} (hp : IsBijection p)
    {σ τ : {a // ¬ pin a} → {a // ¬ pin a}} (h : extend pin p σ = extend pin p τ) :
    σ = τ := by
  funext a
  apply Subtype.ext
  apply cancel hp
  rw [← extend_free pin p σ a, ← extend_free pin p τ a, h]

theorem extend_bijection {p : A → B} (hp : IsBijection p)
    {σ : {a // ¬ pin a} → {a // ¬ pin a}} (hs : IsBijection σ) :
    IsBijection (extend pin p σ) := by
  obtain ⟨r, hr, hp'⟩ := hp
  obtain ⟨τ, hτ, hσ⟩ := hs
  refine ⟨extend pin id τ ∘ r, ?_, ?_⟩
  · intro a
    by_cases h : pin a
    · simp [extend, h, hr a]
    let i : {a // ¬ pin a} := ⟨a, h⟩
    change extend pin id τ (r (extend pin p σ i.val)) = i.val
    rw [extend_free, hr, extend_free, hτ]
    rfl
  · intro b
    by_cases h : pin (r b)
    · simp [extend, h, hp' b]
    let i : {a // ¬ pin a} := ⟨r b, h⟩
    change extend pin p σ (extend pin id τ i.val) = b
    rw [extend_free, id_eq, extend_free, hσ]
    exact hp' b

private def restrict (p : A → B) (r : B → A)
    (safe : ∀ a, ¬ pin a → ¬ pin (r (p a))) (a : {a // ¬ pin a}) : {a // ¬ pin a} :=
  ⟨r (p a.val), safe a.val a.property⟩

theorem exists_extension {p q : A → B} (hp : IsBijection p) (hq : IsBijection q)
    (fixed : ∀ a, pin a → q a = p a) :
    ∃ σ : {a // ¬ pin a} → {a // ¬ pin a}, IsBijection σ ∧ extend pin p σ = q := by
  obtain ⟨r, hr, hp'⟩ := hp
  obtain ⟨s, hs, hq'⟩ := hq
  have safe (a : A) (h : ¬ pin a) : ¬ pin (r (q a)) := by
    intro bad
    have eq := congrArg s ((fixed _ bad).trans (hp' (q a)))
    rw [hs, hs] at eq
    exact h (eq ▸ bad)
  have back (a : A) (h : ¬ pin a) : ¬ pin (s (p a)) := by
    intro bad
    have eq := congrArg r ((fixed _ bad).symm.trans (hq' (p a)))
    rw [hr, hr] at eq
    exact h (eq ▸ bad)
  refine ⟨restrict pin q r safe, ⟨restrict pin p s back, ?_, ?_⟩, ?_⟩
  · intro i
    apply Subtype.ext
    change s (p (r (q i.val))) = i.val
    rw [hp', hs]
  · intro i
    apply Subtype.ext
    change r (q (s (p i.val))) = i.val
    rw [hq', hr]
  · funext a
    by_cases h : pin a
    · simp [extend, h, fixed a h]
    · simp [extend, h, restrict, hp' (q a)]

/-- A complete record has equal counting weight. All other data are frozen, so a
record in this fiber is identified by its placement. Swaps only concern free labels. -/
structure Fiber [DecidableEq A] (p : A → B) (records : List (A → B)) : Prop where
  start : p ∈ records
  unique : records.Nodup
  valid : ∀ q ∈ records, IsBijection q
  frozen : ∀ q ∈ records, ∀ a, pin a → q a = p a
  move : ∀ q ∈ records, ∀ a b, ¬ pin a → ¬ pin b → q ∘ exchange a b ∈ records

variable [DecidableEq A] {p : A → B} {records : List (A → B)}
  (labels : List A) (all : ∀ a, a ∈ labels)
  (fiber : Fiber pin p records)
  (perms : List ({a // ¬ pin a} → {a // ¬ pin a}))
  (once : perms.Nodup) (complete : ∀ σ, σ ∈ perms ↔ IsBijection σ)

include all fiber once complete in
/-- The counting law is the image of the uniform permutation of the free labels.
This multiset identity includes the cases of no pins and no free labels. -/
theorem fiber_perm : records.Perm (perms.map (extend pin p)) := by
  have hp := fiber.valid p fiber.start
  have distinct : (perms.map (extend pin p)).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (extend_injective pin hp e)) once
  apply (List.perm_ext_iff_of_nodup fiber.unique distinct).mpr
  intro q
  rw [List.mem_map]
  constructor
  · intro hq
    obtain ⟨σ, hs, he⟩ := exists_extension pin hp (fiber.valid q hq) (fiber.frozen q hq)
    exact ⟨σ, (complete σ).mpr hs, he⟩
  · rintro ⟨σ, hs, rfl⟩
    apply mem_of_exchanges labels all fiber.start fiber.valid fiber.move _
      (extend_bijection pin hp ((complete σ).mp hs))
    intro a ha
    simp [extend, ha]

section Weights

variable {X : Type w} {W : Type t} [Zero W] [Add W] [Mul W] [Div W]

omit [Div W] in
private theorem factor_sum (mzero : ∀ c : W, c * 0 = 0)
    (dist : ∀ c x y : W, c * (x + y) = c * x + c * y)
    (states : List X) (u : X → W) (c : W) :
    (states.map (fun x => c * u x)).sum = c * (states.map u).sum := by
  induction states with
  | nil => simp [mzero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, dist]

include all fiber once complete in
/-- At fixed common disorder, assume the unnormalized weight on each retained
configuration factors into a placement-dependent scalar and a common weight.
For any test, even one choosing sites using the placement, the list of test values
has the same multiplicities as for free permutations with one normalized law. -/
theorem deleted_law_perm {Y : Type z} (states : List X)
    (raw : (A → B) → X → W) (u : X → W) (scale : (A → B) → W)
    (factor : ∀ q ∈ records, ∀ x, raw q x = scale q * u x)
    (nonzero : ∀ q ∈ records, scale q ≠ 0)
    (mzero : ∀ c : W, c * 0 = 0)
    (dist : ∀ c x y : W, c * (x + y) = c * x + c * y)
    (rescale : ∀ c x y : W, c ≠ 0 → c * x / (c * y) = x / y)
    (test : (A → B) → (X → W) → Y) :
    (records.map (fun q => test q (fun x => raw q x / (states.map (raw q)).sum))).Perm
      (perms.map (fun σ => test (extend pin p σ) (fun x => u x / (states.map u).sum))) := by
  have e : (records.map (fun q => test q (fun x => raw q x / (states.map (raw q)).sum))) =
      records.map (fun q => test q (fun x => u x / (states.map u).sum)) := by
    apply List.map_congr_left
    intro q hq
    apply congrArg (test q)
    funext x
    rw [show raw q = (fun a => scale q * u a) from funext (factor q hq)]
    rw [factor_sum mzero dist, rescale _ _ _ (nonzero q hq)]
  rw [e]
  have law := (fiber_perm pin labels all fiber perms once complete).map
    (fun q => test q (fun x => u x / (states.map u).sum))
  rw [List.map_map] at law
  exact law

end Weights

end StatMech.SpinGlass.Placement
