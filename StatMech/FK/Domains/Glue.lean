module

public import StatMech.FK.Domains.Law

/-!
# Gluing in finite sets of vertices

The gluing lemma `exists_gluing_le` for the free law on a finite set `D`, with connections by pairs.
The conditions on the couplings are collected in `Local`.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain
open StatMech.Network
universe u

theorem exists_linked_of_inter {W E : Type*} {G : Network W E} {A B : Finset E} {x y : W}
    (h : G.Linked (A ∩ B) x y) : ∃ C, (∀ e ∈ C, e ∈ A ∧ e ∈ B) ∧ G.Linked C x y :=
  ⟨_, fun _ he ↦ mem_inter.mp he, h⟩

/-- The couplings `J` have finite range `l`, there are at most `c` pairs with a coupling near every
vertex, and vertices at distance at most `2 l` are joined in a ball of radius `R` by pairs with
activity at least `a`. All activities are at most `b`. -/
structure Local {V : Type*} [PseudoMetricSpace V] (J : Sym2 V → ℝ≥0) (a b : ℝ) (c : ℕ) (l R : ℝ) :
    Prop where
  nonneg : 0 ≤ l
  act_le : ∀ e, Real.exp (J e) - 1 ≤ b
  length_le : ∀ x y, J s(x, y) ≠ 0 → dist x y ≤ l
  card_le : ∀ (x : V) (S : Finset (Sym2 V)),
    (∀ e ∈ S, J e ≠ 0 ∧ ∃ y ∈ e, dist y x ≤ 2 * R) → #S ≤ c
  link : ∀ x y, dist x y ≤ 2 * l → Relation.ReflTransGen
    (fun z z' ↦ dist z x ≤ R ∧ dist z' x ≤ R ∧ a ≤ Real.exp (J s(z, z')) - 1) x y

/-- The points `x` and `y` are joined in `S` by pairs with a coupling. -/
def Chain {V : Type*} (J : Sym2 V → ℝ≥0) (S : Set V) : V → V → Prop :=
  Relation.ReflTransGen fun x y ↦ x ∈ S ∧ y ∈ S ∧ J s(x, y) ≠ 0

/-- **Gluing in a finite set.** Let `𝓟` be an event that forces the cluster of `A₀` in `DA` to come
close to every chain in `DB` from `B₁` to `B₂`. If `𝓟` is likely, then it is unlikely that `B₁` and
`B₂` are joined in `DB` while `A₀` and `B₁` are not joined in `DS`. The set `DS` contains `DA`, `DB`
and all points near `DA`. -/
theorem exists_pr_gluing_le {q a : ℝ} (hq : 1 ≤ q) (ha : 0 < a) (b : ℝ) (c : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ {V : Type u} [PseudoMetricSpace V] {J : Sym2 V → ℝ≥0} {l R : ℝ},
      Local J a b c l R → ∀ {D : Finset V} {DA DB DS A₀ B₁ B₂ : Set V}, A₀ ⊆ DA → B₁ ⊆ DB →
      (∀ x ∈ A₀, ∀ y ∈ DB, l < dist x y) → (∀ x ∈ DA, ∀ y ∈ B₁, R < dist x y) → DA ⊆ DS →
      DB ⊆ DS → DS ⊆ D → (∀ x ∈ DA, ∀ y, dist y x ≤ R → y ∈ DS) → ∀ {𝓟 : Finset (Sym2 V) → Prop},
      (∀ ω : Finset (Sym2 V), (∀ e ∈ ω, e ∈ D.sym2 ∧ J e ≠ 0) → 𝓟 ω → ∀ Y ⊆ DB, ∀ x ∈ B₁, ∀ y ∈ B₂,
        x ∈ Y → y ∈ Y → Chain J Y x y →
        ∃ x' ∈ A₀, ∃ z, Conn DA ω x' z ∧ ∃ y' ∈ Y, dist z y' ≤ l) →
      pr J hq D (fun ω ↦ (∃ x ∈ B₁, ∃ y ∈ B₂, Conn DB ω x y) ∧
          ¬ ∃ x ∈ A₀, ∃ y ∈ B₁, Conn DS ω x y) ≤ 4 * pr J hq D (fun ω ↦ ¬ 𝓟 ω) ^ κ := by
  obtain ⟨κ, h₀, h₁, h⟩ := exists_gluing_le.{u, u} (b := b) hq ha c
  refine ⟨κ, h₀, h₁, ?_⟩
  intro V _ J l R hJ D DA DB DS A₀ B₁ B₂ hA hB hAB hBA hDA' hDB' hDS hball' 𝓟 hP
  have hDA := hDA'.trans hDS
  have hDB := hDB'.trans hDS
  have hball : ∀ x ∈ DA, ∀ y, dist y x ≤ R → y ∈ D := fun x hx y h ↦ hDS (hball' x hx y h)
  have hact {e : Sym2 V} (h : Real.exp (J e) - 1 ≠ 0) : J e ≠ 0 := fun h' ↦ h (by
    rw [h', NNReal.coe_zero, Real.exp_zero, sub_self])
  have hdist (e : D.sym2) (h : Real.exp (J e) - 1 ≠ 0) :
      dist ((boxNet D).src e).val ((boxNet D).dst e).val ≤ l :=
    hJ.length_le _ _ (by rw [ends_val]; exact hact h)
  have hG : (boxNet D).Gluing (fun e ↦ Real.exp (J e) - 1) a b c l R {x : D | x.val ∈ DA}
      {x : D | x.val ∈ DB} {x : D | x.val ∈ DS} {x : D | x.val ∈ A₀} {x : D | x.val ∈ B₁}
      {x : D | x.val ∈ B₂} := by
    refine ⟨fun e ↦ hJ.act_le e, hJ.nonneg, hdist, fun x ↦ ?_, fun x hx y hy hxy ↦ ?_,
      fun x hx ↦ hA hx, fun x hx ↦ hB hx, fun x hx y hy ↦ hAB x hx y hy,
      fun x hx y hy ↦ hBA x hx y hy, fun x hx ↦ hDA' hx, fun x hx ↦ hDB' hx,
      fun x hx y hxy ↦ hball' x hx y hxy⟩
    · rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
      refine hJ.card_le x _ fun e he ↦ ?_
      obtain ⟨e, he', rfl⟩ := mem_map.mp he
      obtain ⟨-, he, h⟩ := mem_filter.mp he'
      refine ⟨hact he, ?_⟩
      change ∃ y ∈ e.val, _
      rw [← ends_val e]
      exact h.elim (fun h ↦ ⟨_, Sym2.mem_mk_left _ _, h⟩) fun h ↦ ⟨_, Sym2.mem_mk_right _ _, h⟩
    · have key : ∀ z, Relation.ReflTransGen (fun z z' ↦ dist z x.val ≤ R ∧ dist z' x.val ≤ R ∧
          a ≤ Real.exp (J s(z, z')) - 1) x.val z → ∃ hz : z ∈ D, (boxNet D).Linked
          ((boxNet D).within (Metric.closedBall x R) ∩
            ({e | a ≤ Real.exp (J e) - 1} : Finset D.sym2)) x ⟨z, hz⟩ := by
        intro z hz
        induction hz with
        | refl => exact ⟨x.property, rfl⟩
        | @tail z z' _ h ih =>
          obtain ⟨hz, ih⟩ := ih
          have hz' : z' ∈ D := hball x hx z' h.2.1
          refine ⟨hz', ih.trans (Touch.linked ?_)⟩
          have he : s(z, z') ∈ D.sym2 := mk_mem_sym2_iff.mpr ⟨hz, hz'⟩
          obtain ⟨e, -, hee⟩ := (touch_toPairs (A := univ) (a := ⟨z, hz⟩) (b := ⟨z', hz'⟩)).mpr
            (mem_toPairs.mpr ⟨he, mem_univ _⟩)
          have hev : e.val = s(z, z') := by
            rw [← ends_val e]
            obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hee
            · rw [h₁, h₂]
            · rw [h₁, h₂, Sym2.eq_swap]
          refine ⟨e, mem_inter.mpr ⟨mem_within.mpr ?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, hee⟩
          · obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hee
            · rw [h₁, h₂]
              exact ⟨h.1, h.2.1⟩
            · rw [h₁, h₂]
              exact ⟨h.2.1, h.1⟩
          · rw [hev]
            exact h.2.2
      convert (key y (hJ.link x y hxy)).2
  have hj (S S' T : Set V) (hS : ∀ x ∈ S, x ∈ D) (hS' : ∀ x ∈ S', x ∈ D) (A B : Finset D.sym2)
      (hB : ∀ e, e ∈ B ↔ e ∈ A ∧ ((boxNet D).src e).val ∈ T ∧ ((boxNet D).dst e).val ∈ T) :
      (boxNet D).Joined {x : D | x.val ∈ S} {x : D | x.val ∈ S'} B ↔
        ∃ x ∈ S, ∃ y ∈ S', Conn T (toPairs A) x y := by
    constructor
    · rintro ⟨x, hx, y, hy, h⟩
      exact ⟨x, hx, y, hy, (linked_iff hB).mp h⟩
    · rintro ⟨x, hx, y, hy, h⟩
      exact ⟨⟨x, hS x hx⟩, hx, ⟨y, hS' y hy⟩, hy, (linked_iff hB).mpr h⟩
  have hAD : ∀ x ∈ A₀, x ∈ D := fun x hx ↦ hDA (hA hx)
  have hBD : ∀ x ∈ B₁, x ∈ D := fun x hx ↦ hDB (hB hx)
  refine le_trans ?_ (h (boxNet D) (fun e ↦ act_nonneg J e) hG (P := fun A ↦ 𝓟 (toPairs A)) ?_)
  · refine chance_mono _ fun A ⟨⟨x, hx, y, hy, h₁⟩, h₂⟩ ↦ ⟨⟨⟨x, hBD x hx⟩, hx,
      ⟨y, hDB (h₁.mem (hB hx))⟩, hy, (linked_iff fun e ↦ ?_).mpr h₁⟩, fun h₃ ↦ h₂ ?_⟩
    · simp [mem_within]
    · exact (hj A₀ B₁ DS hAD hBD A _ fun e ↦ by simp [mem_within]).mp h₃
  · rintro A hA' hPA Y hY ⟨x, ⟨hx, hxY⟩, y, ⟨hy, hyY⟩, hl⟩
    have hch : ∀ (B : Finset D.sym2), (∀ e ∈ B, e ∈ (boxNet D).within Y ∧
        e ∈ ({e | Real.exp (J e) - 1 ≠ 0} : Finset D.sym2)) → ∀ z : D, (boxNet D).Linked B x z →
        Chain J (Subtype.val '' Y) x.val z.val := by
      intro B hB z hz
      refine mem_of_linked (S := {z : D | Chain J (Subtype.val '' Y) x.val z.val})
        (fun p p' ⟨e, he, hee⟩ hp ↦ ?_) hz Relation.ReflTransGen.refl
      obtain ⟨h₁, h₂⟩ := hB e he
      obtain ⟨h₃, h₄⟩ := mem_within.mp h₁
      have h₅ : J s(((boxNet D).src e).val, ((boxNet D).dst e).val) ≠ 0 := by
        rw [ends_val]
        exact hact (mem_filter.mp h₂).2
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hee
      · exact Relation.ReflTransGen.tail hp ⟨⟨_, h₃, rfl⟩, ⟨_, h₄, rfl⟩, h₅⟩
      · exact Relation.ReflTransGen.tail hp ⟨⟨_, h₄, rfl⟩, ⟨_, h₃, rfl⟩, by rwa [Sym2.eq_swap]⟩
    obtain ⟨C, hC, hl⟩ := exists_linked_of_inter hl
    have hA'' : ∀ e ∈ toPairs A, e ∈ D.sym2 ∧ J e ≠ 0 := fun e he ↦ by
      obtain ⟨h₁, h₂⟩ := mem_toPairs.mp he
      exact ⟨h₁, hact (hA' _ h₂)⟩
    obtain ⟨x', hx', z, hz, y', ⟨y', hy', rfl⟩, hzy⟩ := hP (toPairs A) hA'' hPA
      (Subtype.val '' Y) (by rintro _ ⟨y, hy, rfl⟩; exact hY hy) x hx y hy ⟨x, hxY, rfl⟩
      ⟨y, hyY, rfl⟩ (hch C hC y hl)
    have hzD : z ∈ D := hDA (hz.mem (hA hx'))
    exact ⟨⟨x', hAD x' hx'⟩, hx', ⟨z, hzD⟩, (linked_iff fun e ↦ by simp [mem_within]).mpr hz,
      y', hy', hzy⟩

/-- The conclusion of the gluing lemma for the couplings `J` with the exponent `κ`. -/
def Glues {V : Type*} [PseudoMetricSpace V] (J : Sym2 V → ℝ≥0) {q : ℝ} (hq : 1 ≤ q) (κ l R : ℝ) :
    Prop :=
  ∀ (D : Finset V) (DA DB DS A₀ B₁ B₂ : Set V), A₀ ⊆ DA → B₁ ⊆ DB →
    (∀ x ∈ A₀, ∀ y ∈ DB, l < dist x y) → (∀ x ∈ DA, ∀ y ∈ B₁, R < dist x y) → DA ⊆ DS →
    DB ⊆ DS → DS ⊆ D → (∀ x ∈ DA, ∀ y, dist y x ≤ R → y ∈ DS) → ∀ 𝓟 : Finset (Sym2 V) → Prop,
    (∀ ω : Finset (Sym2 V), (∀ e ∈ ω, e ∈ D.sym2 ∧ J e ≠ 0) → 𝓟 ω → ∀ Y ⊆ DB, ∀ x ∈ B₁, ∀ y ∈ B₂,
      x ∈ Y → y ∈ Y → Chain J Y x y → ∃ x' ∈ A₀, ∃ z, Conn DA ω x' z ∧ ∃ y' ∈ Y, dist z y' ≤ l) →
    pr J hq D (fun ω ↦ (∃ x ∈ B₁, ∃ y ∈ B₂, Conn DB ω x y) ∧ ¬ ∃ x ∈ A₀, ∃ y ∈ B₁, Conn DS ω x y) ≤
      4 * pr J hq D (fun ω ↦ ¬ 𝓟 ω) ^ κ

theorem exists_glues {q a : ℝ} (hq : 1 ≤ q) (ha : 0 < a) (b : ℝ) (c : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ {V : Type u} [PseudoMetricSpace V] {J : Sym2 V → ℝ≥0} {l R : ℝ},
      Local J a b c l R → Glues J hq κ l R := by
  obtain ⟨κ, h₀, h₁, h⟩ := exists_pr_gluing_le.{u} hq ha b c
  exact ⟨κ, h₀, h₁, fun hJ D DA DB DS A₀ B₁ B₂ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ 𝓟 h' ↦
    h hJ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h'⟩

end StatMech.FKDomain
