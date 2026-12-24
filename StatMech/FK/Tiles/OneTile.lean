module

public import StatMech.FK.Tiles.Weights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The sum over the arrows on one tile

For given arrows on the outer sides, the arrows on the sides of one tile can be summed first.

* `value_eq_sum_inner`: the value of a diagram, with the sum over one tile inside.
* `inner_none`, `inner_mark`: this sum if no side of the tile, or one side, carries a marked step.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

namespace Diagram

variable (lam : ℝ) (D : Diagram M)

/-! ### The sum over the arrows on one tile -/

theorem opp_fst_ne (hM : 1 < M) (t : Tile M) (d : Fin 4) : (opp (t, d)).1 ≠ t := by
  have : Fact (1 < M) := ⟨hM⟩
  obtain ⟨x, y⟩ := t
  fin_cases d <;> simp [opp, move, dir]

/-- The arrows `x` on the sides of `t`, and `o` elsewhere. -/
def fill (t : Tile M) (o : Flag M → Bool) (x : Fin 4 → Bool) (f : Flag M) : Bool :=
  if f.1 = t then x f.2 else o f

theorem fill_self (t : Tile M) (o : Flag M → Bool) (x : Fin 4 → Bool) (d : Fin 4) :
    fill t o x (t, d) = x d := ite_eq_left rfl

theorem fill_of_ne {t : Tile M} {f : Flag M} (h : f.1 ≠ t) (o : Flag M → Bool) (x : Fin 4 → Bool) :
    fill t o x f = o f := ite_eq_right h

section
variable [NeZero M]

theorem sum_fill (t : Tile M) (F : (Flag M → Bool) → ℂ) :
    ∑ c, F c = ∑ o with ∀ d, o (t, d) = true, ∑ x, F (fill t o x) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p ↦ fill t p.1 p.2) (fun c ↦ (fill t c fun _ ↦ true, fun d ↦ c (t, d)))
    (fun _ _ ↦ mem_univ _) (fun c _ ↦ ?_) (fun p hp ↦ ?_) (fun c _ ↦ ?_) fun _ _ ↦ rfl
  · simp [fill_self]
  · have hp := (mem_filter.1 (mem_product.1 hp).1).2
    refine Prod.ext (funext fun f ↦ ?_) (funext fun d ↦ fill_self ..)
    change fill t (fill t p.1 p.2) (fun _ ↦ true) f = p.1 f
    by_cases h : f.1 = t
    · rw [← h] at hp
      rw [fill, ite_eq_left h]
      exact (hp f.2).symm
    · rw [fill_of_ne h, fill_of_ne h]
  · funext f
    change fill t (fill t c fun _ ↦ true) (fun d ↦ c (t, d)) f = c f
    by_cases h : f.1 = t
    · rw [fill, ite_eq_left h]
      exact congrArg c (Prod.ext h.symm rfl)
    · rw [fill_of_ne h, fill_of_ne h]

/-- The weight of all arrows away from the tile `t`. -/
def outer (t : Tile M) (o : Flag M → Bool) : ℂ :=
  if ∀ f, f.1 ≠ t → (opp f).1 ≠ t → D.FitsAt f (o f) (o (opp f)) then
    (∏ u ∈ univ.erase t, tileWeight 1 lam fun d ↦ o (u, d)) *
      ∏ f with f.1 ≠ t ∧ (opp f).1 ≠ t, D.sideWeight lam f (o f) else 0

/-- The sum over the arrows on the sides of `t`, if `y` are the arrows on the other side. -/
def inner (t : Tile M) (y : Fin 4 → Bool) : ℂ :=
  ∑ x, if ∀ d, D.FitsAt (t, d) (x d) (y d) ∧ D.FitsAt (opp (t, d)) (y d) (x d) then
    tileWeight 1 lam x *
      ∏ d, (D.sideWeight lam (t, d) (x d) * D.sideWeight lam (opp (t, d)) (y d)) else 0

private theorem prod_near (hM : 1 < M) (t : Tile M) (g : Flag M → ℂ) :
    ∏ f with ¬(f.1 ≠ t ∧ (opp f).1 ≠ t), g f = ∏ d, (g (t, d) * g (opp (t, d))) := by
  have h1 : (univ.filter fun f : Flag M ↦ ¬(f.1 ≠ t ∧ (opp f).1 ≠ t)) =
      (univ.filter fun f : Flag M ↦ f.1 = t) ∪ univ.filter fun f : Flag M ↦ (opp f).1 = t := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_union]
    tauto
  have h2 : Disjoint (univ.filter fun f : Flag M ↦ f.1 = t)
      (univ.filter fun f : Flag M ↦ (opp f).1 = t) := by
    refine disjoint_filter.2 fun f _ h h' ↦ opp_fst_ne hM t f.2 ?_
    obtain ⟨_, d⟩ := f
    obtain rfl := h
    exact h'
  rw [h1, prod_union h2, prod_mul_distrib]
  congr 1
  · refine prod_nbij' (fun f ↦ f.2) (fun d ↦ (t, d)) (fun _ _ ↦ mem_univ _) (fun d _ ↦ by simp)
      (fun f hf ↦ Prod.ext (mem_filter.1 hf).2.symm rfl) (fun _ _ ↦ rfl) fun f hf ↦ ?_
    exact congrArg g (Prod.ext (mem_filter.1 hf).2 rfl)
  · have h3 (f : Flag M) (hf : (opp f).1 = t) : opp (t, (opp f).2) = f := by
      rw [← hf]
      exact opp_opp f
    refine prod_nbij' (fun f ↦ (opp f).2) (fun d ↦ opp (t, d)) (fun _ _ ↦ mem_univ _)
      (fun d _ ↦ by simp [opp_opp]) (fun f hf ↦ h3 f (mem_filter.1 hf).2)
      (fun d _ ↦ by simp only [opp_opp]) fun f hf ↦ ?_
    exact congrArg g (h3 f (mem_filter.1 hf).2).symm

/-- The value, with the sum over the arrows on one tile inside. -/
theorem value_eq_sum_inner (hM : 1 < M) (t : Tile M) : D.value lam =
    ∑ o with ∀ d, o (t, d) = true, D.outer lam t o * D.inner lam t fun d ↦ o (opp (t, d)) := by
  rw [value, sum_fill t]
  refine sum_congr rfl fun o _ ↦ ?_
  rw [inner, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have hy (d : Fin 4) : fill t o x (opp (t, d)) = o (opp (t, d)) :=
    fill_of_ne (opp_fst_ne hM t d) ..
  have hT : (∏ u : Tile M, tileWeight 1 lam fun d ↦ fill t o x (u, d)) =
      tileWeight 1 lam x * ∏ u ∈ univ.erase t, tileWeight 1 lam fun d ↦ o (u, d) := by
    rw [← mul_prod_erase univ _ (mem_univ t)]
    simp only [fill_self]
    refine congrArg _ (prod_congr rfl fun u hu ↦ ?_)
    exact congrArg _ (funext fun d ↦ fill_of_ne (f := (u, d)) (ne_of_mem_erase hu) ..)
  have hS : (∏ f, D.sideWeight lam f (fill t o x f)) =
      (∏ f with f.1 ≠ t ∧ (opp f).1 ≠ t, D.sideWeight lam f (o f)) *
        ∏ d, (D.sideWeight lam (t, d) (x d) * D.sideWeight lam (opp (t, d)) (o (opp (t, d)))) := by
    rw [← prod_filter_mul_prod_filter_not univ fun f : Flag M ↦ f.1 ≠ t ∧ (opp f).1 ≠ t,
      prod_near hM]
    simp only [fill_self, hy]
    refine congrArg (· * _) (prod_congr rfl fun f hf ↦ ?_)
    rw [fill_of_ne (mem_filter.1 hf).2.1]
  have hfit : D.Fits (fill t o x) ↔
      (∀ f, f.1 ≠ t → (opp f).1 ≠ t → D.FitsAt f (o f) (o (opp f))) ∧
      ∀ d, D.FitsAt (t, d) (x d) (o (opp (t, d))) ∧
        D.FitsAt (opp (t, d)) (o (opp (t, d))) (x d) := by
    rw [fits_iff]
    constructor
    · refine fun H ↦ ⟨fun f h h' ↦ ?_, fun d ↦ ⟨?_, ?_⟩⟩
      · have := H f
        rwa [fill_of_ne h, fill_of_ne h'] at this
      · have := H (t, d)
        rwa [fill_self, hy] at this
      · have := H (opp (t, d))
        rwa [opp_opp, fill_self, hy] at this
    · rintro ⟨H1, H2⟩ f
      by_cases h : f.1 = t
      · obtain ⟨_, d⟩ := f
        obtain rfl := h
        rw [fill_self, hy]
        exact (H2 d).1
      by_cases h' : (opp f).1 = t
      · obtain ⟨d, hd⟩ : ∃ d, f = opp (t, d) := ⟨(opp f).2, by rw [← h']; exact (opp_opp f).symm⟩
        rw [hd, opp_opp, fill_self, hy]
        exact (H2 d).2
      · rw [fill_of_ne h, fill_of_ne h']
        exact H1 f h h'
  rw [hT, hS, outer]
  simp only [hfit]
  by_cases h1 : ∀ f, f.1 ≠ t → (opp f).1 ≠ t → D.FitsAt f (o f) (o (opp f))
  · rw [ite_eq_left h1]
    by_cases h2 : ∀ d, D.FitsAt (t, d) (x d) (o (opp (t, d))) ∧
        D.FitsAt (opp (t, d)) (o (opp (t, d))) (x d)
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]
      ring
    · rw [ite_eq_right fun h ↦ h2 h.2, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right fun h ↦ h1 h.1, ite_eq_right h1, zero_mul]

end

/-- Two diagrams agree away from the tile `t`. -/
def AgreeOff (t : Tile M) (D' : Diagram M) : Prop := ∀ f, f.1 ≠ t → (opp f).1 ≠ t →
  D.wall f = D'.wall f ∧ D.base f = D'.base f ∧ D.high f = D'.high f ∧
    D.string f = D'.string f ∧ D.source f = D'.source f

variable {lam D}

theorem AgreeOff.outer_eq [NeZero M] {t : Tile M} {D' : Diagram M} (h : D.AgreeOff t D')
    (o : Flag M → Bool) :
    D.outer lam t o = D'.outer lam t o := by
  have h1 : (∀ f, f.1 ≠ t → (opp f).1 ≠ t → D.FitsAt f (o f) (o (opp f))) ↔
      ∀ f, f.1 ≠ t → (opp f).1 ≠ t → D'.FitsAt f (o f) (o (opp f)) :=
    forall_congr' fun f ↦ forall_congr' fun hf ↦ forall_congr' fun hf' ↦
      fitsAt_congr (h f hf hf').1 (h f hf hf').2.2.2.2 _ _
  have h2 : (∏ f with f.1 ≠ t ∧ (opp f).1 ≠ t, D.sideWeight lam f (o f)) =
      ∏ f with f.1 ≠ t ∧ (opp f).1 ≠ t, D'.sideWeight lam f (o f) :=
    prod_congr rfl fun f hf ↦ by
      obtain ⟨hf, hf'⟩ := (mem_filter.1 hf).2
      obtain ⟨a1, a2, a3, a4, a5⟩ := h f hf hf'
      exact sideWeight_congr a1 a2 a3 a4 a5 _
  simp only [outer, h1, h2]

/-! ### The arrows on one tile -/

/-- The factor of a side with the string angle `s`, for the outer arrow `b`. -/
def stringFactor (s : ℝ) (b : Bool) : ℂ := Complex.exp (Complex.I * (sign (!b) * s : ℝ))

theorem stringFactor_zero (b : Bool) : stringFactor 0 b = 1 := by simp [stringFactor]

private theorem side_none {f : Flag M} (hw : D.wall f = false ∧ D.wall (opp f) = false)
    (ho : D.source f = none ∧ D.source (opp f) = none) (hs : D.string (opp f) = -D.string f)
    (a b : Bool) : (D.FitsAt f a b ∧ D.FitsAt (opp f) b a ↔ a = !b) ∧
      D.sideWeight lam f (!b) * D.sideWeight lam (opp f) b = stringFactor (D.string f) b := by
  constructor
  · simp only [FitsAt, hw.1, hw.2, ho.1, ho.2, true_imp_iff]
    cases a <;> cases b <;> simp
  · simp only [sideWeight, hw.1, hw.2, ho.1, ho.2, hs, stringFactor, Bool.false_eq_true, ite_false,
      ← Complex.exp_add]
    congr 1
    cases b <;> simp only [sign, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
      ite_false] <;> push_cast <;> ring

private theorem side_mark {f : Flag M} {z : ℝ} (hw : D.wall f = false ∧ D.wall (opp f) = false)
    (ho : D.source f = some (false, z) ∧ D.source (opp f) = some (false, z)) (a b : Bool) :
    (D.FitsAt f a b ∧ D.FitsAt (opp f) b a ↔ a = false ∧ b = false) ∧
      D.sideWeight lam f a * D.sideWeight lam (opp f) b = Complex.exp (Complex.I * z) := by
  constructor
  · simp only [FitsAt, hw.1, hw.2, ho.1, ho.2, true_imp_iff]
  · simp only [sideWeight, hw.1, hw.2, ho.1, ho.2, Bool.false_eq_true, ite_false, ← Complex.exp_add]
    congr 1
    push_cast
    ring

private theorem prod_shift (g : Fin 4 → ℂ) (d : Fin 4) :
    ∏ e, g e = g d * g (d + 1) * g (d + 2) * g (d + 3) := by
  rw [Fin.prod_univ_four]
  fin_cases d
  · rfl
  · change _ = g 1 * g 2 * g 3 * g 0
    ring
  · change _ = g 2 * g 3 * g 0 * g 1
    ring
  · change _ = g 3 * g 0 * g 1 * g 2
    ring

theorem shift_ne : ∀ d : Fin 4, d + 1 ≠ d ∧ d + 2 ≠ d ∧ d + 3 ≠ d ∧ d + 1 ≠ d + 3 ∧
    d + 2 ≠ d + 3 ∧ d ≠ d + 3 ∧ d ≠ d + 1 ∧ d + 2 ≠ d + 1 ∧ d + 3 ≠ d + 1 ∧ d ≠ d + 2 ∧
    d + 1 ≠ d + 2 ∧ d + 3 ≠ d + 2 := by decide

theorem shift_add : ∀ d : Fin 4, d + 1 + 1 = d + 2 ∧ d + 1 + 2 = d + 3 ∧ d + 1 + 3 = d ∧
    d + 2 + 1 = d + 3 ∧ d + 2 + 2 = d ∧ d + 2 + 3 = d + 1 ∧ d + 3 + 1 = d ∧ d + 3 + 2 = d + 1 ∧
    d + 3 + 3 = d + 2 := by decide

variable {t : Tile M}

/-- A tile without marked steps on its sides. -/
theorem inner_none (hw : ∀ d, D.wall (t, d) = false ∧ D.wall (opp (t, d)) = false)
    (ho : ∀ d, D.source (t, d) = none ∧ D.source (opp (t, d)) = none)
    (hs : ∀ d, D.string (opp (t, d)) = -D.string (t, d)) (y : Fin 4 → Bool) (d : Fin 4) :
    D.inner lam t y = (switchWeight lam *
        pairings lam (!y d) (!y (d + 1)) (!y (d + 2)) (!y (d + 3)) : ℝ) *
      (stringFactor (D.string (t, d)) (y d) * stringFactor (D.string (t, d + 1)) (y (d + 1)) *
        stringFactor (D.string (t, d + 2)) (y (d + 2)) *
        stringFactor (D.string (t, d + 3)) (y (d + 3))) := by
  have h (e : Fin 4) := side_none (lam := lam) (hw e) (ho e) (hs e)
  rw [inner, Fintype.sum_eq_single (fun e ↦ !y e) fun x hx ↦ ite_eq_right fun H ↦
    hx (funext fun e ↦ ((h e _ _).1.1 (H e)))]
  rw [ite_eq_left fun e ↦ (h e _ _).1.2 rfl, tileWeight_shift lam _ d]
  simp only [fun e ↦ (h e false (y e)).2]
  rw [prod_shift _ d]

/-- A tile with one marked step on its sides. -/
theorem inner_mark {d : Fin 4} {z : ℝ}
    (hw : ∀ d, D.wall (t, d) = false ∧ D.wall (opp (t, d)) = false)
    (hd : D.source (t, d) = some (false, z) ∧ D.source (opp (t, d)) = some (false, z))
    (ho : ∀ e, e ≠ d → D.source (t, e) = none ∧ D.source (opp (t, e)) = none)
    (hs : ∀ d, D.string (opp (t, d)) = -D.string (t, d)) (y : Fin 4 → Bool) :
    D.inner lam t y = if y d = false then (switchWeight lam *
        pairings lam false (!y (d + 1)) (!y (d + 2)) (!y (d + 3)) : ℝ) *
      (Complex.exp (Complex.I * z) * stringFactor (D.string (t, d + 1)) (y (d + 1)) *
        stringFactor (D.string (t, d + 2)) (y (d + 2)) *
        stringFactor (D.string (t, d + 3)) (y (d + 3))) else 0 := by
  have h (e : Fin 4) (he : e ≠ d) := side_none (lam := lam) (hw e) (ho e he) (hs e)
  have h' := side_mark (lam := lam) (hw d) hd
  obtain ⟨n1, n2, n3, -⟩ := shift_ne d
  let X (e : Fin 4) : Bool := if e = d then false else !y e
  have hX (e : Fin 4) (he : e ≠ d) : X e = !y e := ite_eq_right he
  have hXd : X d = false := ite_eq_left rfl
  rw [inner, Fintype.sum_eq_single X fun x hx ↦ ite_eq_right fun H ↦ hx (funext fun e ↦ ?_)]
  · by_cases hy : y d = false
    · rw [ite_eq_left hy, ite_eq_left fun e ↦ ?_, tileWeight_shift lam _ d, prod_shift _ d, hXd,
        hX _ n1, hX _ n2, hX _ n3, (h' _ _).2, (h _ n1 false _).2, (h _ n2 false _).2,
        (h _ n3 false _).2]
      by_cases he : e = d
      · subst he
        exact (h' _ _).1.2 ⟨hXd, hy⟩
      · exact (h e he _ _).1.2 (hX e he)
    · rw [ite_eq_right hy, ite_eq_right fun H ↦ hy ((h' _ _).1.1 (H d)).2]
  · by_cases he : e = d
    · subst he
      exact ((h' _ _).1.1 (H e)).1.trans hXd.symm
    · exact ((h e he _ _).1.1 (H e)).trans (hX e he).symm

end Diagram
end StatMech.Tiles
