module

public import StatMech.FK.Continuity.Torus
public import StatMech.FK.Continuity.TwoLarge

/-!
# Two large clusters near one place on a torus

On a torus all translates of a tile have the same probability to be met by two large clusters. A
maximal family of disjoint translates has at least `|U| / |B| ^ 2` members, where `U` is the torus
and `B` the tile. So the sum over the tiles bounds the probability for one tile, with a constant
that depends neither on the size of the torus nor on the inverse temperature, as long as this is
bounded below.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.Network

attribute [-instance] Fintype.decidablePiFintype

/-! ## Disjoint translates -/

/-- A maximal family of disjoint translates of a set in a finite group. -/
theorem exists_disjoint_translates {U : Type*} [Fintype U] [AddCommGroup U] {B : Finset U}
    (hB : B.Nonempty) : ∃ C : Finset U,
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (B.image (· + c)) (B.image (· + c'))) ∧
        Fintype.card U ≤ #C * #B ^ 2 := by
  let P : Finset U → Prop := fun C ↦
    ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (B.image (· + c)) (B.image (· + c'))
  obtain ⟨C, hC, hmax⟩ := exists_max_image (univ.filter P) card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, fun c hc ↦ absurd hc (notMem_empty c)⟩⟩
  have hC : P C := (mem_filter.mp hC).2
  refine ⟨C, hC, ?_⟩
  have hmeet : ∀ c, ∃ c' ∈ C, ∃ b ∈ B, ∃ b' ∈ B, b + c = b' + c' := by
    intro c
    by_contra hno
    push Not at hno
    have hc : c ∉ C := fun hc ↦ by
      obtain ⟨b, hb⟩ := hB
      exact hno c hc b hb b hb rfl
    have hdis : ∀ c' ∈ C, Disjoint (B.image (· + c)) (B.image (· + c')) := by
      refine fun c' hc' ↦ Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      obtain ⟨b', hb', h⟩ := mem_image.mp hx'
      exact hno c' hc' b hb b' hb' h.symm
    have hP : P (insert c C) := by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · rw [hx]
        exact hdis y hy
      · rw [hy]
        exact (hdis x hx).symm
      · exact hC x hx y hy hxy
    have := hmax _ (mem_filter.mpr ⟨mem_univ _, hP⟩)
    rw [card_insert_of_notMem hc] at this
    omega
  have hsub : (univ : Finset U) ⊆ (C ×ˢ (B ×ˢ B)).image fun p ↦ p.2.2 - p.2.1 + p.1 := by
    intro c _
    obtain ⟨c', hc', b, hb, b', hb', h⟩ := hmeet c
    refine mem_image.mpr ⟨(c', b, b'), ?_, ?_⟩
    · simp only [mem_product]
      exact ⟨hc', hb, hb'⟩
    · change b' - b + c' = c
      rw [sub_add_eq_add_sub, ← h, add_sub_cancel_left]
  calc Fintype.card U = #(univ : Finset U) := card_univ.symm
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = _ := by rw [card_product, card_product, sq]

/-! ## Clusters under a symmetry -/

section Symm
variable {U : Type*} [Fintype U]

/-- Some large cluster meets `S`. -/
def SomeLarge {V E : Type*} [Fintype V] (G : Network V E) (n : ℕ) (S : Set V) (A : Finset E) :
    Prop := ∃ x ∈ S, G.Large (fun _ ↦ 1) n A x

theorem large_iff {V E : Type*} [Fintype V] {G : Network V E} {n : ℕ} {A : Finset E} {x : V} :
    G.Large (fun _ ↦ 1) n A x ↔ n ≤ #(G.cluster A x) := by
  change (n : ℝ) ≤ ∑ y with G.Linked A x y, (1 : ℝ) ↔ _
  rw [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
  rfl

theorem noLarge_iff_not {V E : Type*} [Fintype V] {G : Network V E} {n : ℕ} {S : Set V}
    {A : Finset E} : G.NoLarge (fun _ ↦ 1) n S A ↔ ¬ G.SomeLarge n S A := by
  rw [NoLarge, SomeLarge]
  push Not
  rfl

/-- The image of the open edges under a bijection of the vertices. -/
def pairImage (σ : U ≃ U) : Finset (Sym2 U) → Finset (Sym2 U) := lump fun e ↦ some (e.map σ)

theorem linked_pairImage (σ : U ≃ U) {A : Finset (Sym2 U)} {x y : U} :
    (pairNet U).Linked (pairImage σ A) (σ x) (σ y) ↔ (pairNet U).Linked A x y :=
  (lumps_symm σ).linked_iff

theorem large_pairImage (σ : U ≃ U) {n : ℕ} {A : Finset (Sym2 U)} {x : U} :
    (pairNet U).Large (fun _ ↦ 1) n (pairImage σ A) (σ x) ↔
      (pairNet U).Large (fun _ ↦ 1) n A x := by
  rw [large_iff, large_iff]
  have : (pairNet U).cluster (pairImage σ A) (σ x) =
      ((pairNet U).cluster A x).map σ.toEmbedding := by
    ext y
    rw [mem_cluster, mem_map]
    constructor
    · intro h
      refine ⟨σ.symm y, mem_cluster.mpr ((linked_pairImage σ).mp ?_), σ.apply_symm_apply y⟩
      rwa [σ.apply_symm_apply]
    · rintro ⟨z, hz, rfl⟩
      exact (linked_pairImage σ).mpr (mem_cluster.mp hz)
  rw [this, card_map]

variable {K : Sym2 U → ℝ≥0} {q : ℝ} {σ : U ≃ U}

theorem chance_twoLarge_symm (hσ : ∀ a b, K s(σ a, σ b) = K s(a, b)) (hq : 0 < q) (n : ℕ)
    (S T : Set U) :
    chance (pairLaw K q hq) ((pairNet U).TwoLarge (fun _ ↦ 1) n (σ '' S) (σ '' T)) =
      chance (pairLaw K q hq) ((pairNet U).TwoLarge (fun _ ↦ 1) n S T) := by
  rw [← chance_pair_symm σ hσ]
  refine congrArg _ (funext fun A ↦ propext ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h₁, h₂, h₃⟩
    exact ⟨x, hx, y, hy, (large_pairImage σ).mp h₁, (large_pairImage σ).mp h₂,
      fun h ↦ h₃ ((linked_pairImage σ).mpr h)⟩
  · rintro ⟨x, hx, y, hy, h₁, h₂, h₃⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (large_pairImage σ).mpr h₁,
      (large_pairImage σ).mpr h₂, fun h ↦ h₃ ((linked_pairImage σ).mp h)⟩

theorem chance_someLarge_symm (hσ : ∀ a b, K s(σ a, σ b) = K s(a, b)) (hq : 0 < q) (n : ℕ)
    (S : Set U) : chance (pairLaw K q hq) ((pairNet U).SomeLarge n (σ '' S)) =
      chance (pairLaw K q hq) ((pairNet U).SomeLarge n S) := by
  rw [← chance_pair_symm σ hσ]
  refine congrArg _ (funext fun A ↦ propext ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, (large_pairImage σ).mp h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (large_pairImage σ).mpr h⟩

end Symm

/-! ## Connected tiles in the lattice -/

variable {d : ℕ}

/-- Two vertices of `B` are joined by a path inside `B` along positive couplings. -/
def Inside {V : Type*} (J : Sym2 V → ℝ≥0) (B : Finset V) : V → V → Prop :=
  Relation.ReflTransGen fun a b ↦ a ∈ B ∧ b ∈ B ∧ 0 < J s(a, b)

theorem Inside.mono {V : Type*} {J : Sym2 V → ℝ≥0} {B B' : Finset V} (h : B ⊆ B') {x y : V}
    (hxy : Inside J B x y) : Inside J B' x y :=
  Relation.ReflTransGen.mono (fun _ _ ⟨ha, hb, hJ⟩ ↦ ⟨h ha, h hb, hJ⟩) _ _ hxy

theorem Inside.symm {V : Type*} {J : Sym2 V → ℝ≥0} {B : Finset V} {x y : V}
    (h : Inside J B x y) : Inside J B y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.2.1, h.1, by rw [Sym2.eq_swap]; exact h.2.2⟩ ih

/-- Every finite set lies in a finite set that is connected by the positive couplings inside it. -/
theorem exists_inside {V : Type*} {J : Sym2 V → ℝ≥0}
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (K : Finset V) (o : V) :
    ∃ B : Finset V, K ⊆ B ∧ o ∈ B ∧ ∀ x ∈ B, ∀ y ∈ B, Inside J B x y := by
  have hpath : ∀ y, ∃ S : Finset V, o ∈ S ∧ y ∈ S ∧ ∀ z ∈ S, Inside J S o z := by
    intro y
    induction hconn o y with
    | refl => exact ⟨{o}, mem_singleton_self o, mem_singleton_self o, fun z hz ↦ by
        rw [mem_singleton.mp hz]
        exact .refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨S, ho, hb, hS⟩ := ih
      have hsub : S ⊆ insert c S := subset_insert c S
      refine ⟨insert c S, hsub ho, mem_insert_self c S, fun z hz ↦ ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact ((hS b hb).mono hsub).tail ⟨hsub hb, mem_insert_self _ S, hbc⟩
      · exact (hS z hz).mono hsub
  choose S ho hy hS using hpath
  have hsub : ∀ {y}, y ∈ insert o K → S y ⊆ (insert o K).biUnion S := fun hy ↦
    subset_biUnion_of_mem S hy
  have hmem : ∀ x ∈ (insert o K).biUnion S, Inside J ((insert o K).biUnion S) o x := by
    intro x hx
    obtain ⟨y, hyK, hxy⟩ := mem_biUnion.mp hx
    exact (hS y x hxy).mono (hsub hyK)
  refine ⟨(insert o K).biUnion S, fun x hx ↦ hsub (mem_insert_of_mem hx) (hy x),
    hsub (mem_insert_self o K) (ho o), fun x hx y hy ↦ (hmem x hx).symm.trans (hmem y hy)⟩

/-- The projection of the translate `K + x` to the torus. -/
def tile (N : ℕ) (K : Finset (Fin d → ℤ)) (x : Fin d → ℤ) : Finset (Fin d → ZMod N) :=
  K.image fun k ↦ proj N (k + x)

theorem tile_add (N : ℕ) (K : Finset (Fin d → ℤ)) (x a : Fin d → ℤ) :
    ((tile N K (x + a) : Finset (Fin d → ZMod N)) : Set (Fin d → ZMod N)) =
      Equiv.addRight (proj N a) '' (tile N K x : Set (Fin d → ZMod N)) := by
  ext z
  simp only [tile, coe_image, Set.mem_image, mem_coe, exists_exists_and_eq_and,
    Equiv.coe_addRight, ← proj_add, add_assoc]

/-- Products of numbers in `[0, 1]` increase if repeated factors are dropped. -/
theorem prod_le_prod_image {α β : Type*} [DecidableEq β] (s : Finset α) (φ : α → β) {f : β → ℝ}
    (h₀ : ∀ b, 0 ≤ f b) (h₁ : ∀ b, f b ≤ 1) : ∏ a ∈ s, f (φ a) ≤ ∏ b ∈ s.image φ, f b := by
  rw [prod_comp]
  refine prod_le_prod₀ (fun b _ ↦ pow_nonneg (h₀ b) _) fun b hb ↦ ?_
  obtain ⟨a, ha, hab⟩ := mem_image.mp hb
  exact pow_le_of_le_one (h₀ b) (h₁ b)
    (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hab⟩⟩).ne'

variable {J : Sym2 (Fin d → ℤ) → ℝ≥0} {F : Finset (Fin d → ℤ)} {q : ℝ}

theorem div_add_mono {x y : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (h : x ≤ y) :
    x / (x + q) ≤ y / (y + q) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Two large clusters near one place.** The bound is uniform in the size of the torus and in
the inverse temperature `β ≥ β₁`. -/
theorem exists_twoLarge_le (hF : FiniteRange J F)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q) {β₁ : ℝ≥0}
    (hβ₁ : 0 < β₁) (K : Finset (Fin d → ℤ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ β, β₁ ≤ β → ∀ (N : ℕ) [NeZero N],
      ∀ n : ℕ, 0 < n → ∀ x : Fin d → ℤ,
        chance (pairLaw (wrap (β • J) F N) q (zero_lt_one.trans_le hq))
          ((pairNet _).TwoLarge (fun _ ↦ 1) n (tile N K x) (tile N K x)) ≤ C / √n := by
  have hq₀ := zero_lt_one.trans_le hq
  obtain ⟨B, hKB, hoB, hB⟩ := exists_inside hconn K 0
  -- The connecting edges, and a lower bound for the conditional probability that they are open.
  let T := B.sym2.filter fun e ↦ 0 < J e
  let ρ : ℝ := ∏ e ∈ T, (Real.exp ((β₁ • J) e) - 1) / (Real.exp ((β₁ • J) e) - 1 + q)
  have hρ : 0 < ρ := prod_pos fun e he ↦ by
    have : 0 < Real.exp ((β₁ • J) e) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (NNReal.coe_pos.mpr (mul_pos hβ₁ (mem_filter.mp he).2)))
    exact div_pos this (by linarith)
  refine ⟨2 * #B ^ 2 / ρ, by positivity, fun β hβ N _ n hn x ↦ ?_⟩
  set W := wrap (β • J) F N
  set μ := pairLaw W q hq₀
  have hFβ := hF.smul β
  let B' : Finset (Fin d → ZMod N) := B.image (proj N)
  have hB' : B'.Nonempty := ⟨_, mem_image_of_mem _ hoB⟩
  obtain ⟨C, hdis, hcard⟩ := exists_disjoint_translates hB'
  let φ : (Fin d → ZMod N) → Sym2 (Fin d → ℤ) → Sym2 (Fin d → ZMod N) := fun c e ↦
    e.map fun k ↦ proj N k + c
  -- All translates have the same probability.
  have hsymm : ∀ (c : Fin d → ZMod N) a b, W s(Equiv.addRight c a, Equiv.addRight c b) =
    W s(a, b) := fun c a b ↦ hFβ.wrap_add a b c
  set p := chance μ ((pairNet _).TwoLarge (fun _ ↦ 1) n (B' : Set (Fin d → ZMod N)) B')
  have hp : ∀ c, chance μ ((pairNet _).TwoLarge (fun _ ↦ 1) n (B'.image (· + c) : Finset _)
      (B'.image (· + c) : Finset _)) = p := fun c ↦ by
    rw [coe_image]
    exact chance_twoLarge_symm (hsymm c) hq₀ n _ _
  have key := sum_twoLarge_le (pairNet (Fin d → ZMod N)) (pairAct_nonneg W) hq (ι := C)
    (H := fun c ↦ B'.image (· + c.val)) (T := fun c ↦ T.image (φ c.val))
    (fun c c' h ↦ hdis c c.property c' c'.property fun h' ↦ h (Subtype.ext h')) ?_ ?_ hn
  rotate_left
  · intro c e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    have hends : ∀ y ∈ φ c.val e, y ∈ B'.image (· + c.val) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Sym2.mem_map.mp hy
      exact mem_image_of_mem _ (mem_image_of_mem _
        (mem_sym2_iff.mp (mem_filter.mp he).1 k hk))
    exact ⟨hends _ (Sym2.out_fst_mem _), hends _ (Sym2.out_snd_mem _)⟩
  · intro c
    have hl : ∀ x ∈ B, ∀ y ∈ B, (pairNet _).Linked (T.image (φ c.val)) (proj N x + c.val)
        (proj N y + c.val) := by
      intro x hx y hy
      have h := hB x hx y hy
      clear hy
      induction h with
      | refl => exact rfl
      | @tail a b _ h ih =>
        refine ih.trans ?_
        have he : s(proj N a + c.val, proj N b + c.val) ∈ T.image (φ c.val) :=
          mem_image.mpr ⟨s(a, b), mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
        have hl := (pairNet _).edge_linked _ he
        rcases Sym2.eq_iff.mp (ends_eq s(proj N a + c.val, proj N b + c.val)) with
          ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · change (pairNet _).Linked _ (Quot.out s(proj N a + c.val, proj N b + c.val)).1
            (Quot.out s(proj N a + c.val, proj N b + c.val)).2 at hl
          rwa [h₁, h₂] at hl
        · change (pairNet _).Linked _ (Quot.out s(proj N a + c.val, proj N b + c.val)).1
            (Quot.out s(proj N a + c.val, proj N b + c.val)).2 at hl
          rw [h₁, h₂] at hl
          exact Eq.symm hl
    intro x₂ hx₂ y₂ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hx₂
    obtain ⟨y₁, hy₁, rfl⟩ := mem_image.mp hy₂
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx₁
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy₁
    exact hl x hx y hy
  -- The lower bound for the product of the activities.
  have hprod : ∀ c, ρ ≤ ∏ e ∈ T.image (φ c), (Real.exp (W e) - 1) / (Real.exp (W e) - 1 + q) := by
    intro c
    have hnn := pairAct_nonneg W
    have himage := prod_le_prod_image T (φ c)
      (f := fun e ↦ (Real.exp (W e) - 1) / (Real.exp (W e) - 1 + q))
      (fun e ↦ div_nonneg (hnn e) (by linarith [hnn e]))
      fun e ↦ (div_le_one (by linarith [hnn e])).mpr (by linarith)
    refine le_trans (prod_le_prod₀ (fun e _ ↦ ?_) fun e _ ↦ ?_) himage
    · have : 0 ≤ Real.exp ((β₁ • J) e) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (NNReal.coe_nonneg _))
      exact div_nonneg this (by linarith)
    · refine div_add_mono hq₀ (sub_nonneg.mpr (Real.one_le_exp (NNReal.coe_nonneg _)))
        (sub_le_sub_right (Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr ?_)) 1)
      induction e using Sym2.ind with
      | _ a b =>
        calc (β₁ • J) s(a, b) ≤ (β • J) s(a, b) := mul_le_mul_left hβ _
          _ ≤ W s(proj N a, proj N b) := hFβ.le_wrap a b
          _ = W s(proj N a + c, proj N b + c) := (hFβ.wrap_add _ _ c).symm
  have hC : 0 < #C := by
    rcases Nat.eq_zero_or_pos #C with h | h
    · rw [h, zero_mul] at hcard
      exact absurd hcard (not_le.mpr Fintype.card_pos)
    · exact h
  have hp₀ : 0 ≤ p := chance_nonneg _ _
  have hlow : (#C : ℝ) * (ρ * p) ≤ #C * #B ^ 2 * (2 / √n) := by
    calc (#C : ℝ) * (ρ * p) = ∑ _c : C, ρ * p := by
          rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
      _ ≤ _ := sum_le_sum fun c _ ↦ by
          exact (mul_le_mul_of_nonneg_right (hprod c.val) hp₀).trans_eq
            (congrArg (_ * ·) (hp c.val).symm)
      _ ≤ _ := key
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h₁ : (Fintype.card (Fin d → ZMod N) : ℝ) ≤ #C * #B' ^ 2 := by exact_mod_cast hcard
          have h₂ : (#B' : ℝ) ≤ #B := Nat.cast_le.mpr card_image_le
          refine h₁.trans ?_
          gcongr
  have hC' : (0 : ℝ) < #C := Nat.cast_pos.mpr hC
  have hpB : p ≤ 2 * #B ^ 2 / ρ / √n := by
    rw [mul_assoc] at hlow
    have := le_of_mul_le_mul_left hlow hC'
    rw [div_div, mul_comm ρ, ← div_div, le_div_iff₀ hρ]
    calc p * ρ = ρ * p := mul_comm _ _
      _ ≤ _ := this
      _ = _ := by ring
  refine le_trans ?_ hpB
  have hx : ((tile N K x : Finset _) : Set (Fin d → ZMod N)) ⊆
      (B'.image (· + proj N x) : Finset _) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (mem_coe.mp hz)
    exact mem_coe.mpr (mem_image.mpr ⟨_, mem_image_of_mem _ (hKB hk), (proj_add k x).symm⟩)
  rw [← hp (proj N x)]
  exact chance_mono _ fun A ⟨a, ha, b, hb, h⟩ ↦ ⟨a, hx ha, b, hx hb, h⟩

end StatMech.Network
