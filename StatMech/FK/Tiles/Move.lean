module

public import StatMech.FK.Tiles.OneTile
public import StatMech.FK.Tiles.Paths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# A path may be moved across a tile

* `onePath_move`: one step of Lemma 5.1 of the preprint *Square-lattice FK interfaces and nested
  loops for `1 ≤ q < 4`*. The two paths go around the same tile, one on each side. The proof is an
  identity for the weights of this tile, for all sixteen choices of the outer arrows.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

namespace Diagram

variable {lam : ℝ} {D : Diagram M} {t : Tile M}

private theorem sideAt_snd (v : Tile M) (a : Fin 4) : (sideAt v a).2 = a + 1 := by
  fin_cases a <;> rfl

/-- The four sides of a tile, along the two paths around it. -/
private theorem sideAt_turn {w t : Tile M} {α d : Fin 4} (h : sideAt w α = opp (t, d)) :
    sideAt (step w α) (α + 1) = opp (t, d + 1) ∧ sideAt w (α + 1) = (t, d + 3) ∧
      sideAt (step w (α + 1)) α = (t, d + 2) ∧
      step (step w α) (α + 1) = step (step w (α + 1)) α := by
  have hd : d = α + 3 := by
    have key : ∀ α d : Fin 4, α + 1 = d + 2 → d = α + 3 := by decide
    exact key α d ((sideAt_snd w α).symm.trans (congrArg Prod.snd h))
  subst hd
  obtain ⟨x, y⟩ := w
  obtain ⟨p, q⟩ := t
  have hx := congrArg (fun f : Flag M ↦ f.1.1) h
  have hy := congrArg (fun f : Flag M ↦ f.1.2) h
  fin_cases α <;> simp [sideAt, opp, move, dir] at hx hy
  · have hy' : y = q := by linear_combination hy
    subst hx hy'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sideAt, opp, move, dir, step]
  · have hx' : x = p + 1 := by linear_combination hx
    subst hx' hy
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sideAt, opp, move, dir, step]
  · have hx' : x = p + 1 := by linear_combination hx
    have hy' : y = q + 1 := by linear_combination hy
    subst hx' hy'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sideAt, opp, move, dir, step]
    ring
  · have hy' : y = q + 1 := by linear_combination hy
    have hx' : x = p := by linear_combination hx
    subst hx' hy'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sideAt, opp, move, dir, step]
    ring

/-- The two factors of a full string at a side. -/
private theorem stringFactor_string (lam : ℝ) (b : Bool) :
    stringFactor (-(lam + π)) b = (if b then -Complex.exp (Complex.I * lam)
      else -Complex.exp (-(Complex.I * lam))) ∧
    stringFactor (lam + π) b = stringFactor (-(lam + π)) (!b) := by
  have h1 (x : ℂ) : Complex.exp (x + π * Complex.I) = -Complex.exp x := Complex.exp_add_pi_mul_I x
  have h2 (x : ℂ) : Complex.exp (x - π * Complex.I) = -Complex.exp x := Complex.exp_sub_pi_mul_I x
  constructor
  · cases b <;> simp only [stringFactor, sign, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_true, ite_false]
    · rw [← h2]
      congr 1
      push_cast
      ring
    · rw [← h1]
      congr 1
      push_cast
      ring
  · cases b <;> simp [stringFactor, sign]

/-- The identity for the marked steps on the two paths around a tile. The arrows `a`, `b`, `c`, `d`
are those on the outer sides, in turn. -/
private theorem marks_identity {w w' u S : ℂ} (h : w * w' = 1) {K : Bool → Bool → Bool → Bool → ℂ}
    (hK : ∀ a b c d, K a b c d = if a = c ∧ b = d ∧ b = !a then w + w'
      else if (b = !a ∧ d = !c) ∨ (d = !a ∧ c = !b) then 1 else 0)
    {P : Bool → ℂ} (hP : P true = -(w * w)) (hP' : P false = -(w' * w')) (a b c d : Bool) :
    ((if a = false then S * K false (!b) (!c) (!d) * (u * 1 * 1 * 1) else 0) +
      if b = false then S * K false (!c) (!d) (!a) * (u * w * 1 * 1 * P a) else 0) =
    (if d = false then S * K false (!a) (!b) (!c) * (u * w * 1 * 1 * 1) else 0) +
      if c = false then S * K false (!d) (!a) (!b) * (u * P (!d) * 1 * 1) else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [hK, hP, hP', Bool.not_true, Bool.not_false, ite_true, ite_false, reduceCtorEq,
      and_true, and_false, or_false, false_or, or_self, and_self, mul_zero,
      zero_mul, add_zero, zero_add]
  all_goals first
    | linear_combination (S * u * w) * h
    | linear_combination (-S * u) * h
    | linear_combination (-S * u * w') * h
    | linear_combination (-S * u * (1 + w * w' + w' * w')) * h

/-- The identity for the strings along the two paths around a tile. -/
private theorem strings_identity {w w' S : ℂ} {K : Bool → Bool → Bool → Bool → ℂ}
    (hK : ∀ a b c d, K a b c d = if a = c ∧ b = d ∧ b = !a then w + w'
      else if (b = !a ∧ d = !c) ∨ (d = !a ∧ c = !b) then 1 else 0)
    {P : Bool → ℂ} (a b c d : Bool) :
    S * K (!a) (!b) (!c) (!d) * (P a * P b * 1 * 1) =
      S * K (!a) (!b) (!c) (!d) * (1 * 1 * P (!c) * P (!d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [hK, Bool.not_true, Bool.not_false, ite_true, ite_false, reduceCtorEq,
      and_true, and_false, or_false, false_or, or_self, and_self, mul_zero,
      zero_mul]
  all_goals ring

/-- The weight of a tile in terms of `exp (i lam / 2)`. -/
private theorem pairings_eq (lam : ℝ) (a b c d : Bool) : ((pairings lam a b c d : ℝ) : ℂ) =
    if a = c ∧ b = d ∧ b = !a then
      Complex.exp (Complex.I * lam / 2) + Complex.exp (-(Complex.I * lam / 2))
    else if (b = !a ∧ d = !c) ∨ (d = !a ∧ c = !b) then 1 else 0 := by
  have h : ((2 * cos (lam / 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * lam / 2) + Complex.exp (-(Complex.I * lam / 2)) := by
    push_cast
    rw [Complex.two_cos]
    congr 2 <;> ring
  rw [pairings]
  split_ifs
  · exact h
  · exact Complex.ofReal_one
  · exact Complex.ofReal_zero

private theorem off_ne {f : Flag M} (h : f.1 ≠ t) (h' : (opp f).1 ≠ t) (d : Fin 4) :
    f ≠ (t, d) ∧ f ≠ opp (t, d) := by
  refine ⟨fun e ↦ h (congrArg Prod.fst e), fun e ↦ h' ?_⟩
  rw [e, opp_opp]

/-- The string of one step along the tile `t`. -/
private theorem step_string (hM : 1 < M) (θ : ℝ) {w : Tile M} {a : ℤ} {d : Fin 4} (e : Fin 4) :
    (sideAt w (a : ZMod 4) = opp (t, d) → pathString θ w [a] (t, e) = if e = d then -θ else 0) ∧
      (sideAt w (a : ZMod 4) = (t, d) → pathString θ w [a] (t, e) = if e = d then θ else 0) := by
  have h1 : (t, e) ≠ opp (t, d) := fun h ↦ opp_fst_ne hM t d (congrArg Prod.fst h).symm
  have h2 : (t, e) = (t, d) ↔ e = d := by simp
  constructor <;> intro h <;> rw [pathString, pathString, h]
  · rw [ite_eq_right h1, opp_opp]
    simp only [h2]
    split_ifs <;> ring
  · rw [ite_eq_right h1]
    simp only [h2]
    ring

/-- One step gives no string away from the tile `t`. -/
private theorem step_string_off (θ : ℝ) {w : Tile M} {a : ℤ} {d : Fin 4}
    (h : sideAt w (a : ZMod 4) = opp (t, d) ∨ sideAt w (a : ZMod 4) = (t, d)) {f : Flag M}
    (hf : f.1 ≠ t) (hf' : (opp f).1 ≠ t) : pathString θ w [a] f = 0 := by
  obtain ⟨h1, h2⟩ := off_ne hf hf' d
  rcases h with h | h <;> rw [pathString, pathString, h]
  · rw [ite_eq_right h2, opp_opp, ite_eq_right h1]
    ring
  · rw [ite_eq_right h1, ite_eq_right h2]
    ring

/-- The sum over the marked step of one path is a `stepSum`. -/
private theorem onePath_eq [NeZero M] (v : Tile M) (l : List ℤ) :
    D.onePath lam v l = stepSum (fun t c ↦ (D.mark lam v t c).value lam) l := rfl

/-- The sides of the tile `t` carry no data. -/
private def Clean (D : Diagram M) (t : Tile M) : Prop := ∀ d,
  (D.wall (t, d) = false ∧ D.source (t, d) = none ∧ D.string (t, d) = 0) ∧
    D.wall (opp (t, d)) = false ∧ D.source (opp (t, d)) = none ∧ D.string (opp (t, d)) = 0

/-- The sum over one tile with a marked step on its sides. -/
private theorem inner_of_mark (hM : 1 < M) (hD : Clean D t) {v : Tile M} {l : List ℤ} {c : ℤ}
    {d : Fin 4} (hc : sideAt (pathEnd v l) (c : ZMod 4) = opp (t, d) ∨
      sideAt (pathEnd v l) (c : ZMod 4) = (t, d)) {s : Fin 4 → ℝ}
    (hs : ∀ e, pathString (lam + π) v l (t, e) = s e) (y : Fin 4 → Bool) :
    (D.mark lam v l c).inner lam t y = if y d = false then ((switchWeight lam : ℝ) : ℂ) *
        ((pairings lam false (!y (d + 1)) (!y (d + 2)) (!y (d + 3)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * lam * c / 2) * stringFactor (s (d + 1)) (y (d + 1)) *
        stringFactor (s (d + 2)) (y (d + 2)) * stringFactor (s (d + 3)) (y (d + 3))) else 0 := by
  have hstr (e : Fin 4) : (D.mark lam v l c).string (t, e) = s e := by
    change D.string (t, e) + pathString (lam + π) v l (t, e) = _
    rw [(hD e).1.2.2, hs, zero_add]
  have hopp (e : Fin 4) :
      (D.mark lam v l c).string (opp (t, e)) = -(D.mark lam v l c).string (t, e) := by
    change D.string (opp (t, e)) + pathString (lam + π) v l (opp (t, e)) =
      -(D.string (t, e) + pathString (lam + π) v l (t, e))
    rw [(hD e).1.2.2, (hD e).2.2.2, pathString_opp]
    ring
  have hsrc (f : Flag M) : (D.mark lam v l c).source f = if f = (t, d) ∨ f = opp (t, d) then
      some (false, lam * c / 2) else D.source f := by
    change (if f = sideAt (pathEnd v l) (c : ZMod 4) ∨ f = opp (sideAt (pathEnd v l) (c : ZMod 4))
      then _ else _) = _
    rcases hc with hc | hc <;> rw [hc]
    rw [opp_opp]
    simp only [or_comm]
  have hne (e : Fin 4) : (t, e) ≠ opp (t, d) := fun h ↦
    opp_fst_ne hM t d (congrArg Prod.fst h).symm
  rw [inner_mark (D := D.mark lam v l c) (d := d) (z := lam * c / 2)
    (fun e ↦ ⟨(hD e).1.1, (hD e).2.1⟩)
    ⟨by rw [hsrc, ite_eq_left (Or.inl rfl)], by rw [hsrc, ite_eq_left (Or.inr rfl)]⟩
    (fun e he ↦ ⟨?_, ?_⟩) hopp]
  · simp only [hstr]
    push_cast
    rw [show Complex.I * ((lam : ℂ) * c / 2) = Complex.I * lam * c / 2 by ring]
  · rw [hsrc, ite_eq_right, (hD e).1.2.1]
    rintro (h | h)
    exacts [he (congrArg Prod.snd h), hne e h]
  · rw [hsrc, ite_eq_right, (hD e).2.2.1]
    rintro (h | h)
    · exact opp_fst_ne hM t e (congrArg Prod.fst h)
    · have := congrArg opp h
      rw [opp_opp, opp_opp] at this
      exact he (congrArg Prod.snd this)

/-- A marked step on the sides of `t` is not seen from outside. -/
private theorem agreeOff_mark {v : Tile M} {l l' : List ℤ} {c : ℤ} {d : Fin 4}
    (hc : sideAt (pathEnd v l) (c : ZMod 4) = opp (t, d) ∨
      sideAt (pathEnd v l) (c : ZMod 4) = (t, d))
    (hs : ∀ f : Flag M, f.1 ≠ t → (opp f).1 ≠ t →
      pathString (lam + π) v l f = pathString (lam + π) v l' f) :
    (D.mark lam v l c).AgreeOff t
      { D with string := fun f ↦ D.string f + pathString (lam + π) v l' f } := by
  intro f hf hf'
  obtain ⟨h1, h2⟩ := off_ne hf hf' d
  refine ⟨rfl, rfl, rfl, congrArg (D.string f + ·) (hs f hf hf'), ite_eq_right ?_⟩
  rcases hc with hc | hc <;> rw [hc]
  · rw [opp_opp]
    exact not_or.2 ⟨h2, h1⟩
  · exact not_or.2 ⟨h1, h2⟩

variable [NeZero M] (lam D)

/-- **A path may be moved across a tile** (Lemma 5.1). So the value depends on the end of the path
only, and the paths in a difference may be chosen as above. The tile `t` is on the left of the first
of the two steps. Its four sides carry no wall, no string, no marked step and no other part of the
path. -/
theorem onePath_move (_h₀ : 0 < lam) (_h₁ : lam < π / 2) (hM : 1 < M) (v : Tile M) (l m : List ℤ)
    (a : ℤ) {t : Tile M} {d₀ : Fin 4} (ht : sideAt (pathEnd v l) (a : ZMod 4) = opp (t, d₀))
    (hD : ∀ d, ∀ f ∈ ({(t, d), opp (t, d)} : Finset (Flag M)),
      D.wall f = false ∧ D.source f = none ∧ D.string f = 0)
    (hl : ∀ d, ∀ i : Fin l.length,
      sideAt (pathEnd v (l.take i)) (l[i] : ZMod 4) ∉ ({(t, d), opp (t, d)} : Finset (Flag M)))
    (hm : ∀ d, ∀ i : Fin m.length, sideAt (pathEnd v (l ++ [a, a + 1] ++ m.take i))
      (m[i] : ZMod 4) ∉ ({(t, d), opp (t, d)} : Finset (Flag M))) :
    D.onePath lam v (l ++ [a, a + 1] ++ m) = D.onePath lam v (l ++ [a + 1, a] ++ m) := by
  have hD' : Clean D t := fun d ↦ ⟨hD d _ (by simp), hD d _ (by simp)⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin 4, (a : ZMod 4) = α := ⟨_, rfl⟩
  have hα' : ((a + 1 : ℤ) : ZMod 4) = (α + 1 : Fin 4) := by
    rw [Int.cast_add, Int.cast_one, hα]
    rfl
  rw [hα] at ht
  obtain ⟨g1, g2, g3, g4⟩ := sideAt_turn ht
  have e1 : pathEnd v (l ++ [a]) = step (pathEnd v l) α := by
    rw [pathEnd_append, ← hα]
    rfl
  have e2 : pathEnd v (l ++ [a + 1]) = step (pathEnd v l) (α + 1) := by
    rw [pathEnd_append, ← hα']
    rfl
  have e3 : pathEnd v (l ++ [a, a + 1]) = pathEnd v (l ++ [a + 1, a]) := by
    rw [show l ++ [a, a + 1] = l ++ [a] ++ [a + 1] by simp,
      show l ++ [a + 1, a] = l ++ [a + 1] ++ [a] by simp, pathEnd_append _ (l ++ [a]),
      pathEnd_append _ (l ++ [a + 1]), e1, e2]
    refine Eq.trans ?_ (g4.trans ?_)
    · rw [← hα']
      rfl
    · rw [← hα]
      rfl
  have k1 : sideAt (pathEnd v l) (a : ZMod 4) = opp (t, d₀) := by rw [hα, ht]
  have k2 : sideAt (pathEnd v (l ++ [a])) ((a + 1 : ℤ) : ZMod 4) = opp (t, d₀ + 1) := by
    rw [hα', e1, g1]
  have k3 : sideAt (pathEnd v l) ((a + 1 : ℤ) : ZMod 4) = (t, d₀ + 3) := by rw [hα', g2]
  have k4 : sideAt (pathEnd v (l ++ [a + 1])) (a : ZMod 4) = (t, d₀ + 2) := by rw [hα, e2, g3]
  have hl0 (e : Fin 4) : pathString (lam + π) v l (t, e) = 0 := by
    refine pathString_eq_zero _ fun i ↦ ?_
    have := hl e i
    simp only [mem_insert, mem_singleton, not_or] at this
    exact this
  have s2 (e : Fin 4) : pathString (lam + π) v (l ++ [a]) (t, e) =
      if e = d₀ then -(lam + π) else 0 := by
    rw [pathString_append, hl0, zero_add, (step_string hM _ e).1 k1]
  have s4 (e : Fin 4) : pathString (lam + π) v (l ++ [a + 1]) (t, e) =
      if e = d₀ + 3 then lam + π else 0 := by
    rw [pathString_append, hl0, zero_add, (step_string hM _ e).2 k3]
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := shift_ne d₀
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := shift_add d₀
  set w := Complex.exp (Complex.I * lam / 2) with hw
  set w' := Complex.exp (-(Complex.I * lam / 2)) with hw'
  have hww : w * w' = 1 := by rw [hw, hw', ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hP : stringFactor (-(lam + π)) true = -(w * w) := by
    rw [(stringFactor_string lam true).1, ite_eq_left rfl, hw, ← Complex.exp_add]
    congr 2
    ring
  have hP' : stringFactor (-(lam + π)) false = -(w' * w') := by
    rw [(stringFactor_string lam false).1, ite_eq_right Bool.false_ne_true, hw', ← Complex.exp_add]
    congr 2
    ring
  have hexp : Complex.exp (Complex.I * lam * ((a + 1 : ℤ) : ℂ) / 2) =
      Complex.exp (Complex.I * lam * a / 2) * w := by
    rw [hw, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have two : (D.mark lam v l a).value lam + (D.mark lam v (l ++ [a]) (a + 1)).value lam =
      (D.mark lam v l (a + 1)).value lam + (D.mark lam v (l ++ [a + 1]) a).value lam := by
    have off2 (f : Flag M) (hf : f.1 ≠ t) (hf' : (opp f).1 ≠ t) :
        pathString (lam + π) v (l ++ [a]) f = pathString (lam + π) v l f := by
      rw [pathString_append, step_string_off _ (Or.inl k1) hf hf', add_zero]
    have off4 (f : Flag M) (hf : f.1 ≠ t) (hf' : (opp f).1 ≠ t) :
        pathString (lam + π) v (l ++ [a + 1]) f = pathString (lam + π) v l f := by
      rw [pathString_append, step_string_off _ (Or.inr k3) hf hf', add_zero]
    rw [value_eq_sum_inner lam _ hM t, value_eq_sum_inner lam _ hM t,
      value_eq_sum_inner lam _ hM t, value_eq_sum_inner lam _ hM t, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun o _ ↦ ?_
    rw [(agreeOff_mark (Or.inl k1) fun _ _ _ ↦ rfl).outer_eq,
      (agreeOff_mark (Or.inl k2) off2).outer_eq,
      (agreeOff_mark (Or.inr k3) fun _ _ _ ↦ rfl).outer_eq,
      (agreeOff_mark (Or.inr k4) off4).outer_eq, ← mul_add, ← mul_add]
    refine congrArg _ ?_
    rw [inner_of_mark hM hD' (Or.inl k1) hl0, inner_of_mark hM hD' (Or.inl k2) s2,
      inner_of_mark hM hD' (Or.inr k3) hl0, inner_of_mark hM hD' (Or.inr k4) s4]
    simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, n2, n3, n4, n6, ite_true, ite_false,
      stringFactor_zero, (stringFactor_string lam _).2, hexp]
    exact marks_identity hww (pairings_eq lam) hP hP' _ _ _ _
  have rest (i : Fin m.length) :
      (D.mark lam v (l ++ [a, a + 1] ++ m.take i) m[i]).value lam =
        (D.mark lam v (l ++ [a + 1, a] ++ m.take i) m[i]).value lam := by
    have hm0 (e : Fin 4) :
        pathString (lam + π) (pathEnd v (l ++ [a, a + 1])) (m.take i) (t, e) = 0 := by
      refine pathString_take_eq_zero _ (fun j ↦ ?_) i
      have := hm e j
      simp only [mem_insert, mem_singleton, not_or, pathEnd_append _ (l ++ [a, a + 1])] at this
      exact this
    have s5 (e : Fin 4) : pathString (lam + π) v (l ++ [a, a + 1] ++ m.take i) (t, e) =
        (if e = d₀ then -(lam + π) else 0) + if e = d₀ + 1 then -(lam + π) else 0 := by
      rw [pathString_append, hm0, add_zero, show l ++ [a, a + 1] = l ++ [a] ++ [a + 1] by simp,
        pathString_append, s2, (step_string hM _ e).1 k2]
    have s6 (e : Fin 4) : pathString (lam + π) v (l ++ [a + 1, a] ++ m.take i) (t, e) =
        (if e = d₀ + 3 then lam + π else 0) + if e = d₀ + 2 then lam + π else 0 := by
      rw [pathString_append, ← e3, hm0, add_zero,
        show l ++ [a + 1, a] = l ++ [a + 1] ++ [a] by simp, pathString_append, s4,
        (step_string hM _ e).2 k4]
    have hsrc (l' : List ℤ) (hl' : pathEnd v l' = pathEnd v (l ++ [a, a + 1] ++ m.take i))
        (f : Flag M) (hf : ∃ e, f = (t, e) ∨ f = opp (t, e)) :
        (D.mark lam v l' m[i]).source f = none := by
      have h1 (e : Fin 4) := hm e i
      simp only [mem_insert, mem_singleton, not_or, ← hl'] at h1
      obtain ⟨e, rfl | rfl⟩ := hf
      · refine Eq.trans (ite_eq_right ?_) (hD' e).1.2.1
        exact not_or.2 ⟨Ne.symm (h1 e).1, fun h ↦ (h1 e).2 (opp_eq_iff.2 h).symm⟩
      · refine Eq.trans (ite_eq_right ?_) (hD' e).2.2.1
        refine not_or.2 ⟨Ne.symm (h1 e).2, fun h ↦ (h1 e).1 ?_⟩
        have := congrArg opp h
        rw [opp_opp, opp_opp] at this
        exact this.symm
    have hstr (l' : List ℤ) (e : Fin 4) : (D.mark lam v l' m[i]).string (opp (t, e)) =
        -(D.mark lam v l' m[i]).string (t, e) := by
      change D.string (opp (t, e)) + pathString (lam + π) v l' (opp (t, e)) =
        -(D.string (t, e) + pathString (lam + π) v l' (t, e))
      rw [(hD' e).1.2.2, (hD' e).2.2.2, pathString_opp]
      ring
    have hstr' (l' : List ℤ) (e : Fin 4) : (D.mark lam v l' m[i]).string (t, e) =
        pathString (lam + π) v l' (t, e) := by
      change D.string (t, e) + pathString (lam + π) v l' (t, e) = _
      rw [(hD' e).1.2.2, zero_add]
    have e4 : pathEnd v (l ++ [a + 1, a] ++ m.take i) =
        pathEnd v (l ++ [a, a + 1] ++ m.take i) := by
      rw [pathEnd_append, ← e3, ← pathEnd_append]
    have agree : (D.mark lam v (l ++ [a, a + 1] ++ m.take i) m[i]).AgreeOff t
        (D.mark lam v (l ++ [a + 1, a] ++ m.take i) m[i]) := by
      intro f hf hf'
      refine ⟨rfl, rfl, rfl, congrArg (D.string f + ·) ?_, ?_⟩
      · rw [pathString_append, pathString_append _ _ (l ++ [a + 1, a]), ← e3,
          show l ++ [a, a + 1] = l ++ [a] ++ [a + 1] by simp,
          show l ++ [a + 1, a] = l ++ [a + 1] ++ [a] by simp, pathString_append _ _ (l ++ [a]),
          pathString_append _ _ (l ++ [a + 1]), pathString_append _ _ l, pathString_append _ _ l,
          step_string_off _ (Or.inl k1) hf hf', step_string_off _ (Or.inl k2) hf hf',
          step_string_off _ (Or.inr k3) hf hf', step_string_off _ (Or.inr k4) hf hf']
      · simp only [mark, e4]
    rw [value_eq_sum_inner lam _ hM t, value_eq_sum_inner lam _ hM t]
    refine sum_congr rfl fun o _ ↦ ?_
    rw [agree.outer_eq]
    refine congrArg _ ?_
    rw [inner_none (D := D.mark lam v _ m[i]) (fun e ↦ ⟨(hD' e).1.1, (hD' e).2.1⟩)
        (fun e ↦ ⟨hsrc _ rfl _ ⟨e, Or.inl rfl⟩, hsrc _ rfl _ ⟨e, Or.inr rfl⟩⟩) (hstr _) _ d₀,
      inner_none (D := D.mark lam v _ m[i]) (fun e ↦ ⟨(hD' e).1.1, (hD' e).2.1⟩)
        (fun e ↦ ⟨hsrc _ e4 _ ⟨e, Or.inl rfl⟩, hsrc _ e4 _ ⟨e, Or.inr rfl⟩⟩) (hstr _) _ d₀]
    simp only [hstr', s5, s6, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, ite_true,
      ite_false, add_zero, zero_add, stringFactor_zero, (stringFactor_string lam _).2,
      Complex.ofReal_mul]
    exact strings_identity (pairings_eq lam) _ _ _ _
  rw [onePath_eq, onePath_eq, stepSum_append, stepSum_append _ (l ++ [a + 1, a]), stepSum_two,
    stepSum_two, two]
  exact congrArg _ (Fintype.sum_congr _ _ rest)

end Diagram
end StatMech.Tiles
