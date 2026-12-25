module

public import StatMech.FK.Gluing.Surgery
public import StatMech.FK.Continuity.Resample

/-!
# Few links

The random order of the paths is given by one permutation `u x` of the vertices for every vertex
`x`. Let `l` be the smallest open path from `B₁` to `B₂` in `DB`, and let `K` be the set of all
vertices that are joined to `A₀` in `DA` without coming close to the path. If the number of links
between the path and `K` is small, then we close all edges that lead from `K` to the vertices close
to the path (`contact`). After this the cluster of `A₀` in `DA` is `K`, and it is not close to the
path (`Gluing.sum_few_le`).
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

/-- The geometry of the gluing lemma. The vertices lie in a (pseudo)metric space, and only the edges
with positive activity `v e` count. Clusters of `A₀` are taken in `DA`, and paths from `B₁` to `B₂`
in `DB`. -/
structure Gluing {V : Type*} {E : Type*} [PseudoMetricSpace V] [Fintype E] (G : Network V E)
    (v : E → ℝ) (a b : ℝ) (c : ℕ) (l R : ℝ) (DA DB D A₀ B₁ B₂ : Set V) : Prop where
  /-- The activities are bounded. -/
  act_le : ∀ e, v e ≤ b
  nonneg : 0 ≤ l
  /-- The edges have length at most `l`. -/
  length_le : ∀ e, v e ≠ 0 → dist (G.src e) (G.dst e) ≤ l
  /-- At most `c` edges have an end in a given ball of radius `2 R`. -/
  card_le : ∀ x, #{e | v e ≠ 0 ∧ (dist (G.src e) x ≤ 2 * R ∨ dist (G.dst e) x ≤ 2 * R)} ≤ c
  /-- Vertices at distance at most `2 l` are joined in a ball of radius `R` by edges with activity
  at least `a`. -/
  link : ∀ x ∈ DA, ∀ y ∈ DB, dist x y ≤ 2 * l →
    G.Linked (G.within (Metric.closedBall x R) ∩ ({e | a ≤ v e} : Finset E)) x y
  subset_left : A₀ ⊆ DA
  subset_right : B₁ ⊆ DB
  /-- `A₀` is not close to `DB`. -/
  far_left : ∀ x ∈ A₀, ∀ y ∈ DB, l < dist x y
  /-- `B₁` is not close to `DA`. -/
  far_right : ∀ x ∈ DA, ∀ y ∈ B₁, R < dist x y
  left_subset : DA ⊆ D
  right_subset : DB ⊆ D
  ball_subset : ∀ x ∈ DA, Metric.closedBall x R ⊆ D

/-- A sum over a set of configurations is bounded through a map with small fibres that does not
change the weights much. -/
theorem sum_le_of_map {X Y : Type*} [DecidableEq Y] {S : Finset X} {T : Finset Y} (f : X → Y)
    (hf : ∀ x ∈ S, f x ∈ T) {w : X → ℝ} {w' : Y → ℝ} (hw : ∀ y, 0 ≤ w' y) {Z : ℝ} (hZ : 0 ≤ Z)
    {N : ℕ} (h : ∀ x ∈ S, w x ≤ Z * w' (f x)) (hN : ∀ y ∈ T, #{x ∈ S | f x = y} ≤ N) :
    ∑ x ∈ S, w x ≤ Z * N * ∑ y ∈ T, w' y := by
  rw [← sum_fiberwise_of_maps_to hf, mul_sum]
  refine sum_le_sum fun y hy ↦ ?_
  calc ∑ x ∈ S with f x = y, w x ≤ ∑ x ∈ S with f x = y, Z * w' y := sum_le_sum fun x hx ↦ by
        obtain ⟨hx, hxy⟩ := mem_filter.mp hx
        exact hxy ▸ h x hx
    _ = #{x ∈ S | f x = y} * (Z * w' y) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * (Z * w' y) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN y hy)) (mul_nonneg hZ (hw y))
    _ = Z * N * w' y := by ring

variable {V E : Type*} [Fintype V] [Fintype E] {G : Network V E} {v : E → ℝ} {a b q : ℝ} {c : ℕ}

/-- **Changing a few edges** changes the weight by a bounded factor for each of them. -/
theorem fk_mass_le (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (ha : 0 < a) {Z : ℝ} (hZ : 1 ≤ Z)
    (hvZ : ∀ e, v e ≤ Z) (haZ : q / a ≤ Z) {A A' : Finset E} (h : ∀ e ∈ A', e ∉ A → a ≤ v e) :
    (G.fk v hv q (zero_lt_one.trans_le hq)).mass A ≤
      Z ^ #(A \ A' ∪ A' \ A) * (G.fk v hv q (zero_lt_one.trans_le hq)).mass A' := by
  have hq₀ := zero_lt_one.trans_le hq
  have hZ₀ := zero_lt_one.trans_le hZ
  change bondMass v A * q ^ G.count A ≤ _ * (bondMass v A' * q ^ G.count A')
  set M := bondMass v (A ∩ A') with hM
  have hM₀ : 0 ≤ M := bondMass_nonneg hv _
  have h₁ : bondMass v A ≤ Z ^ #(A \ A') * M := by
    rw [hM, bondMass, bondMass, ← prod_sdiff (inter_subset_left (s₁ := A) (s₂ := A')),
      sdiff_inter_self_left]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun e _ ↦ hv e)
    rw [← prod_const]
    exact prod_le_prod₀ (fun e _ ↦ hv e) fun e _ ↦ hvZ e
  have h₂ : a ^ #(A' \ A) * M ≤ bondMass v A' := by
    rw [hM, bondMass, bondMass, inter_comm, ← prod_sdiff (inter_subset_left (s₁ := A') (s₂ := A)),
      sdiff_inter_self_left]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun e _ ↦ hv e)
    rw [← prod_const]
    exact prod_le_prod₀ (fun e _ ↦ ha.le) fun e he ↦
      h e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2
  have h₃ : G.count A ≤ G.count A' + #(A' \ A) := by
    refine (G.count_anti (A ∩ A') inter_subset_left).trans ?_
    have h₄ := G.count_le_add_card (A ∩ A') (A' \ A)
    rwa [show A ∩ A' ∪ A' \ A = A' by
      ext e
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto] at h₄
  have h₅ : (q / a) ^ #(A' \ A) ≤ Z ^ #(A' \ A) := pow_le_pow_left₀ (by positivity) haZ _
  rw [card_union_of_disjoint (disjoint_left.mpr fun e he he' ↦
    (mem_sdiff.mp he).2 (mem_sdiff.mp he').1), pow_add]
  calc bondMass v A * q ^ G.count A ≤ Z ^ #(A \ A') * M * q ^ (G.count A' + #(A' \ A)) :=
        mul_le_mul h₁ (pow_le_pow_right₀ hq h₃) (by positivity) (by positivity)
    _ = Z ^ #(A \ A') * (q / a) ^ #(A' \ A) * (a ^ #(A' \ A) * M * q ^ G.count A') := by
        rw [pow_add, div_pow]
        field_simp
    _ ≤ Z ^ #(A \ A') * Z ^ #(A' \ A) * (bondMass v A' * q ^ G.count A') := by
        gcongr

/-! ### The random order -/

/-- The position of a vertex in a fixed list of all vertices. -/
def vertexRank (x : V) : ℕ := Fintype.equivFin V x

theorem vertexRank_injective : Function.Injective (vertexRank : V → ℕ) := fun _ _ h ↦
  (Fintype.equivFin V).injective (Fin.ext h)

/-- The number of `y` for paths that go from `x` to `y`. -/
def order (u : V → Equiv.Perm V) (x y : V) : ℕ := vertexRank (u x y)

theorem order_injective (u : V → Equiv.Perm V) (x : V) : Function.Injective (order u x) :=
  vertexRank_injective.comp (u x).injective

variable (G) in
/-- The list `l` is the smallest open path from `B₁` to `B₂` in `DB`. The first vertex counts
first. -/
def IsPath (B₁ B₂ DB : Set V) (A : Finset E) (u : V → Equiv.Perm V) (l : List V) : Prop :=
  ∃ x₀ ∈ B₁, G.Least A B₂ (order u) DB x₀ l ∧
    ∀ x ∈ B₁, G.Reaches A B₂ DB x → vertexRank x₀ ≤ vertexRank x

variable {B₁ B₂ DA DB D A₀ : Set V} {A : Finset E} {u : V → Equiv.Perm V} {l l' : List V}

theorem exists_isPath (hB : B₁ ⊆ DB) (h : G.Joined B₁ B₂ (A ∩ G.within DB)) :
    ∃ l, G.IsPath B₁ B₂ DB A u l := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  have hyD : y ∈ DB := mem_of_linked (fun _ _ hw _ ↦ (touch_within.mp hw).2.2) h (hB hx)
  obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image
    ({x | x ∈ B₁ ∧ G.Reaches A B₂ DB x} : Finset V) vertexRank
    ⟨x, mem_filter.mpr ⟨mem_univ _, hx, hB hx, y, hy, hyD, h⟩⟩
  obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hx₀
  obtain ⟨l, hl⟩ := exists_least (order u) h₂
  exact ⟨l, x₀, h₁, hl, fun x h₃ h₄ ↦ hmin x (mem_filter.mpr ⟨mem_univ _, h₃, h₄⟩)⟩

theorem IsPath.unique (h : G.IsPath B₁ B₂ DB A u l) (h' : G.IsPath B₁ B₂ DB A u l') : l = l' := by
  obtain ⟨x, hx, hl, hmin⟩ := h
  obtain ⟨x', hx', hl', hmin'⟩ := h'
  obtain rfl := vertexRank_injective (le_antisymm (hmin x' hx' (hl'.reaches _ hl'.head_mem))
    (hmin' x hx (hl.reaches _ hl.head_mem)))
  exact hl.unique (order_injective u) _ hl'

theorem IsPath.subset (h : G.IsPath B₁ B₂ DB A u l) : ∀ w ∈ l, w ∈ DB := by
  obtain ⟨x, -, hl, -⟩ := h
  exact hl.mem

/-! ### The vertices close to the path -/

variable [PseudoMetricSpace V] {r R : ℝ}

/-- The vertices at distance at most `r` from the path. -/
def halo (r : ℝ) (l : List V) : Set V := {w | ∃ g ∈ l, dist w g ≤ r}

variable (G) in
/-- The vertices that are joined to `A₀` in `DA` without coming close to the path. -/
def core (r : ℝ) (DA A₀ : Set V) (A : Finset E) (l : List V) : Set V :=
  {w | ∃ x ∈ A₀, G.Linked (A ∩ G.within (DA \ halo r l)) x w}

variable (G) in
/-- The edges between a set `K` and the vertices of `DA` close to the path. -/
def contact (v : E → ℝ) (r : ℝ) (DA K : Set V) (l : List V) : Finset E :=
  {e | v e ≠ 0 ∧ (G.src e ∈ K ∧ G.dst e ∈ DA ∩ halo r l ∨ G.dst e ∈ K ∧ G.src e ∈ DA ∩ halo r l)}

variable (G) in
/-- The edges with an end at distance at most `2 R` from `g`. -/
def near (v : E → ℝ) (R : ℝ) (g : V) : Finset E :=
  {e | v e ≠ 0 ∧ (dist (G.src e) g ≤ 2 * R ∨ dist (G.dst e) g ≤ 2 * R)}

variable (G) in
/-- A link at `g`, given by its first inner vertex, its end, its inner vertices and its edges. It
lies near `g`. -/
def LinkAt (v : E → ℝ) (a R : ℝ) (D B₁ Γ K : Set V) (g : V) (d : V × V × Set V × Finset E) :
    Prop :=
  G.IsLink Γ K g d.1 d.2.1 d.2.2.1 d.2.2.2 ∧ (∀ e ∈ d.2.2.2, a ≤ v e) ∧
    ∀ x ∈ d.2.2.1, dist x g ≤ 2 * R ∧ x ∈ D ∧ x ∉ B₁

variable (G) in
/-- The vertices of the path with a link to `K`. -/
def links (v : E → ℝ) (a R : ℝ) (D B₁ K : Set V) (l : List V) : Finset V :=
  {g | g ∈ l ∧ ∃ d, G.LinkAt v a R D B₁ {w | w ∈ l} K g d}

namespace Gluing
variable {P : Finset E → Prop} (h : G.Gluing v a b c r R DA DB D A₀ B₁ B₂)
include h

omit [Fintype V] in
theorem core_subset (hl : ∀ w ∈ l, w ∈ DB) : ∀ w ∈ G.core r DA A₀ A l, w ∈ DA ∧ w ∉ halo r l := by
  rintro w ⟨x, hx, hw⟩
  refine mem_of_linked (S := DA \ halo r l) (fun _ _ hw _ ↦ (touch_within.mp hw).2.2) hw
    ⟨h.subset_left hx, ?_⟩
  rintro ⟨g, hg, hd⟩
  exact (h.far_left x hx g (hl g hg)).not_ge hd

omit [Fintype V] in
theorem not_mem_core (hl : ∀ w ∈ l, w ∈ DB) : ∀ w ∈ G.core r DA A₀ A l, w ∉ l := fun w hw hwl ↦
  (h.core_subset hl w hw).2 ⟨w, hwl, by rw [dist_self]; exact h.nonneg⟩


omit [Fintype V] in
/-- After closing the contacts the cluster of `A₀` in `DA` is the core. -/
theorem cluster_eq (hl : ∀ w ∈ l, w ∈ DB) (hA : ∀ e ∈ A, v e ≠ 0) :
    {w | ∃ x ∈ A₀, G.Linked ((A \ G.contact v r DA (G.core r DA A₀ A l) l) ∩ G.within DA) x w} =
      G.core r DA A₀ A l := by
  set K := G.core r DA A₀ A l with hK
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    refine mem_of_linked (S := K) (fun w w' hww hwK ↦ ?_) hw (⟨x, hx, rfl⟩)
    obtain ⟨x', hx', hw⟩ := hwK
    obtain ⟨⟨e, he, hee⟩, hwD, hwD'⟩ := touch_within.mp hww
    obtain ⟨heA, heF⟩ := mem_sdiff.mp he
    have hwK : w ∈ K := ⟨x', hx', hw⟩
    have hwN := (h.core_subset hl w hwK).2
    have hwN' : w' ∉ halo r l := fun hN ↦ by
      refine heF (mem_filter.mpr ⟨mem_univ _, hA e heA, ?_⟩)
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hee
      exacts [.inl ⟨hwK, hwD', hN⟩, .inr ⟨hwK, hwD', hN⟩]
    have hT : G.Touch (A ∩ G.within (DA \ halo r l)) w w' :=
      touch_within.mpr ⟨⟨e, heA, hee⟩, ⟨hwD, hwN⟩, hwD', hwN'⟩
    exact ⟨x', hx', hw.trans hT.linked⟩
  · rintro ⟨x, hx, hw⟩
    refine ⟨x, hx, G.linked_mono _ (fun e he ↦ ?_) (linked_in_cluster hw)⟩
    obtain ⟨heA, heK⟩ := mem_inter.mp he
    obtain ⟨h₁, h₂⟩ := mem_within.mp heK
    have h₁ := h.core_subset hl _ (show G.src e ∈ K from ⟨x, hx, h₁⟩)
    have h₂ := h.core_subset hl _ (show G.dst e ∈ K from ⟨x, hx, h₂⟩)
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨heA, fun hF ↦ ?_⟩, mem_within.mpr ⟨h₁.1, h₂.1⟩⟩
    obtain ⟨-, -, h₃ | h₃⟩ := mem_filter.mp hF
    exacts [h₂.2 h₃.2.2, h₁.2 h₃.2.2]

omit [Fintype V] in
theorem not_touch (hl : ∀ w ∈ l, w ∈ DB) (hA : ∀ e ∈ A, v e ≠ 0) {A' : Finset E} {x y : V}
    (hx : x ∈ l) (hy : y ∈ G.core r DA A₀ A' l) : ¬ G.Touch A x y := by
  rintro ⟨e, he, hee⟩
  refine (h.core_subset hl y hy).2 ⟨x, hx, ?_⟩
  have hd := h.length_le e (hA e he)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hee
  exacts [dist_comm (G.src e) (G.dst e) ▸ hd, hd]

/-- **Every contact is near a link.** -/
theorem contact_subset (ha : 0 < a) (hl : ∀ w ∈ l, w ∈ DB) :
    G.contact v r DA (G.core r DA A₀ A l) l ⊆
      (G.links v a R D B₁ (G.core r DA A₀ A l) l).biUnion (G.near v R) := by
  set K := G.core r DA A₀ A l with hK
  intro e he
  obtain ⟨-, hve, he⟩ := mem_filter.mp he
  have hd := h.length_le e hve
  -- The end `x` of `e` in the core, and a vertex `z` of the path.
  obtain ⟨x, z, hx, hz, hxz, hex⟩ : ∃ x z, x ∈ K ∧ z ∈ l ∧ dist x z ≤ 2 * r ∧
      (G.src e = x ∨ G.dst e = x) := by
    obtain ⟨h₁, -, z, hz, h₂⟩ | ⟨h₁, -, z, hz, h₂⟩ := he
    · exact ⟨_, z, h₁, hz, by linarith [dist_triangle (G.src e) (G.dst e) z], .inl rfl⟩
    · refine ⟨_, z, h₁, hz, ?_, .inr rfl⟩
      linarith [dist_triangle (G.dst e) (G.src e) z, dist_comm (G.src e) (G.dst e)]
  have hxA := (h.core_subset hl x hx).1
  have hlink := (h.link x hxA z (hl z hz) hxz).symm
  have hpos : ∀ e ∈ G.within (Metric.closedBall x R) ∩ ({e | a ≤ v e} : Finset E), v e ≠ 0 :=
    fun e he ↦ (ha.trans_le (mem_filter.mp (mem_inter.mp he).2).2).ne'
  obtain ⟨g, y, k, I, Λ, hΛ, hsub, ⟨w, hgw⟩, hI⟩ := exists_link (Γ := {w | w ∈ l}) hz hx hlink
    (fun w hw hwK ↦ h.not_mem_core hl w hwK hw) (fun w hw w' hw' ↦ h.not_touch hl hpos hw hw')
  have hball {w w' : V} (hw : G.Touch (G.within (Metric.closedBall x R) ∩
      ({e | a ≤ v e} : Finset E)) w w') : dist w x ≤ R := by
    rw [inter_comm] at hw
    exact Metric.mem_closedBall.mp (touch_within.mp hw).2.1
  have hg := hball hgw
  have hR : 0 ≤ R := dist_nonneg.trans hg
  refine mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, hΛ.left_mem, (y, k, I, Λ), hΛ,
    fun e he ↦ (mem_filter.mp (mem_inter.mp (hsub he)).2).2, fun w hw ↦ ?_⟩, ?_⟩
  · obtain ⟨w', hw'⟩ := hI w hw
    have hwx := hball hw'
    refine ⟨?_, h.ball_subset x hxA (Metric.mem_closedBall.mpr hwx), fun hwB ↦ ?_⟩
    · linarith [dist_triangle w x g, dist_comm g x]
    · linarith [h.far_right x hxA w hwB, dist_comm w x]
  · refine mem_filter.mpr ⟨mem_univ _, hve, ?_⟩
    have h₁ : dist x g ≤ 2 * R := by linarith [dist_comm g x]
    obtain rfl | rfl := hex
    exacts [.inl h₁, .inr h₁]

theorem card_contact_le (ha : 0 < a) (hl : ∀ w ∈ l, w ∈ DB) :
    #(G.contact v r DA (G.core r DA A₀ A l) l) ≤
      c * #(G.links v a R D B₁ (G.core r DA A₀ A l) l) := by
  refine (card_le_card (h.contact_subset ha hl)).trans (card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun g _ ↦ h.card_le g

/-- After closing the contacts the smallest path is the same. -/
theorem isPath_sdiff (hl : G.IsPath B₁ B₂ DB A u l) :
    G.IsPath B₁ B₂ DB (A \ G.contact v r DA (G.core r DA A₀ A l) l) u l := by
  have hlD := hl.subset
  obtain ⟨x₀, hx₀, hl, hmin⟩ := hl
  refine ⟨x₀, hx₀, ?_, fun x hx hr ↦ hmin x hx (hr.mono sdiff_subset subset_rfl)⟩
  refine hl.transfer (Γ := {w | w ∈ l}) (D₀ := DB) (P := fun _ _ ↦ True)
    (fun x y hx hy hxy ↦ ?_) (fun D₁ x y y' _ _ _ _ hxy hr ↦ .inr
      ⟨hxy.mono sdiff_subset, hr.mono sdiff_subset subset_rfl, id⟩) subset_rfl
    (fun w ↦ ⟨fun hw ↦ ⟨hw, hl.mem w hw⟩, And.left⟩) fun _ _ _ ↦ trivial
  obtain ⟨e, he, hee⟩ := hxy
  refine ⟨e, mem_sdiff.mpr ⟨he, fun hF ↦ ?_⟩, hee⟩
  obtain ⟨-, -, hF⟩ := mem_filter.mp hF
  have hx' : x ∉ G.core r DA A₀ A l := fun hK ↦ h.not_mem_core hlD x hK hx
  have hy' : y ∉ G.core r DA A₀ A l := fun hK ↦ h.not_mem_core hlD y hK hy
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hee
  · exact hF.elim (fun hF ↦ hx' hF.1) fun hF ↦ hy' hF.1
  · exact hF.elim (fun hF ↦ hy' hF.1) fun hF ↦ hx' hF.1

end Gluing

variable (G) in
/-- The smallest open path, or the empty list. -/
def pathOf (B₁ B₂ DB : Set V) (A : Finset E) (u : V → Equiv.Perm V) : List V :=
  if h : ∃ l, G.IsPath B₁ B₂ DB A u l then h.choose else []

omit [PseudoMetricSpace V] in
theorem IsPath.pathOf_eq (h : G.IsPath B₁ B₂ DB A u l) : G.pathOf B₁ B₂ DB A u = l := by
  have hex : ∃ l, G.IsPath B₁ B₂ DB A u l := ⟨l, h⟩
  rw [pathOf, dite_eq_left hex]
  exact hex.choose_spec.unique h

/-- **Few links.** For a fixed order of the paths, the total weight of the configurations with an
open path and at most `n` links is bounded by the weight of the configurations without `P`. -/
theorem Gluing.sum_few_le {P : Finset E → Prop} (h : G.Gluing v a b c r R DA DB D A₀ B₁ B₂)
    (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (ha : 0 < a) {Z : ℝ} (hZ : 1 ≤ Z) (hvZ : ∀ e, v e ≤ Z)
    (haZ : q / a ≤ Z)
    (hP : ∀ A, (∀ e ∈ A, v e ≠ 0) → P A → ∀ Y ⊆ DB,
      G.Joined (B₁ ∩ Y) (B₂ ∩ Y) (G.within Y ∩ ({e | v e ≠ 0} : Finset E)) →
      ∃ x ∈ A₀, ∃ z, G.Linked (A ∩ G.within DA) x z ∧ ∃ y ∈ Y, dist z y ≤ r)
    (u : V → Equiv.Perm V) (n : ℕ) :
    ∑ A with (∀ e ∈ A, v e ≠ 0) ∧ G.IsPath B₁ B₂ DB A u (G.pathOf B₁ B₂ DB A u) ∧
        #(G.links v a R D B₁ (G.core r DA A₀ A (G.pathOf B₁ B₂ DB A u))
          (G.pathOf B₁ B₂ DB A u)) ≤ n, (G.fk v hv q (zero_lt_one.trans_le hq)).mass A ≤
      Z ^ (c * n) * (2 ^ (c * n) : ℕ) *
        ∑ A with ¬ P A, (G.fk v hv q (zero_lt_one.trans_le hq)).mass A := by
  let F (A : Finset E) (l : List V) : Finset E := G.contact v r DA (G.core r DA A₀ A l) l
  have hF {A : Finset E} {l : List V} (hA : ∀ e ∈ A, v e ≠ 0) (hl : G.IsPath B₁ B₂ DB A u l) :
      F A l = G.contact v r DA {w | ∃ x ∈ A₀, G.Linked ((A \ F A l) ∩ G.within DA) x w} l := by
    rw [h.cluster_eq hl.subset hA]
  refine sum_le_of_map (fun A ↦ A \ F A (G.pathOf B₁ B₂ DB A u)) (fun A hA ↦ ?_)
    (fun A ↦ (G.fk v hv q _).nonneg A) (by positivity) (fun A hA ↦ ?_) fun A' _ ↦ ?_
  · obtain ⟨-, hA, hl, -⟩ := mem_filter.mp hA
    set l := G.pathOf B₁ B₂ DB A u
    refine mem_filter.mpr ⟨mem_univ _, fun hPA ↦ ?_⟩
    have hsub : {w | w ∈ l} ⊆ DB := hl.subset
    obtain ⟨x₀, hx₀, hl', -⟩ := id hl
    obtain ⟨z, hz, hzB⟩ := hl'.exists_mem
    obtain ⟨x, hx, w, hxw, y, hy, hwy⟩ := hP _ (fun e he ↦ hA e (mem_sdiff.mp he).1) hPA
      {w | w ∈ l} hsub ⟨x₀, ⟨hx₀, hl'.head_mem⟩, z, ⟨hzB, hz⟩, G.linked_mono _ (fun e he ↦
        mem_inter.mpr ⟨(mem_inter.mp he).2, mem_filter.mpr ⟨mem_univ _,
          hA e (mem_inter.mp he).1⟩⟩) (hl'.linked z hz)⟩
    have hw : w ∈ G.core r DA A₀ A l := by
      rw [← h.cluster_eq hl.subset hA]
      exact ⟨x, hx, hxw⟩
    exact (h.core_subset hl.subset w hw).2 ⟨y, hy, hwy⟩
  · obtain ⟨-, hA, hl, hn⟩ := mem_filter.mp hA
    set l := G.pathOf B₁ B₂ DB A u
    refine (fk_mass_le hv hq ha hZ hvZ haZ fun e he he' ↦
      absurd (mem_sdiff.mp he).1 he').trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hZ ?_) ((G.fk v hv q _).nonneg _))
    refine (card_le_card (t := F A l) fun e he ↦ ?_).trans
      ((h.card_contact_le ha hl.subset).trans (Nat.mul_le_mul_left c hn))
    simp only [mem_union, mem_sdiff] at he
    tauto
  · -- The contacts are determined by the new configuration.
    let l := G.pathOf B₁ B₂ DB A' u
    let F₀ := G.contact v r DA {w | ∃ x ∈ A₀, G.Linked (A' ∩ G.within DA) x w} l
    have key {A : Finset E} (hA : ∀ e ∈ A, v e ≠ 0)
        (hl : G.IsPath B₁ B₂ DB A u (G.pathOf B₁ B₂ DB A u))
        (hAA : A \ F A (G.pathOf B₁ B₂ DB A u) = A') :
        G.pathOf B₁ B₂ DB A u = l ∧ F A (G.pathOf B₁ B₂ DB A u) = F₀ := by
      have h₁ : l = G.pathOf B₁ B₂ DB A u := by
        change G.pathOf B₁ B₂ DB A' u = _
        rw [← hAA]
        exact (h.isPath_sdiff hl).pathOf_eq
      refine ⟨h₁.symm, (hF hA hl).trans ?_⟩
      rw [hAA, ← h₁]
    rcases Finset.eq_empty_or_nonempty _ with hem | ⟨A, hne⟩
    · exact (card_eq_zero.mpr hem).trans_le (Nat.zero_le _)
    have hF₀ : #F₀ ≤ c * n := by
      obtain ⟨hA, hAA⟩ := mem_filter.mp hne
      obtain ⟨-, hA, hl, hn⟩ := mem_filter.mp hA
      rw [← (key hA hl hAA).2]
      exact (h.card_contact_le ha hl.subset).trans (Nat.mul_le_mul_left c hn)
    refine (card_le_card_of_injOn (t := F₀.powerset) (fun A ↦ A ∩ F₀)
      (fun A _ ↦ mem_powerset.mpr inter_subset_right) fun A₁ hA₁ A₂ hA₂ h₁₂ ↦ ?_).trans ?_
    · obtain ⟨hA₁, h₁⟩ := mem_filter.mp hA₁
      obtain ⟨hA₂, h₂⟩ := mem_filter.mp hA₂
      obtain ⟨-, hA₁, hl₁, -⟩ := mem_filter.mp hA₁
      obtain ⟨-, hA₂, hl₂, -⟩ := mem_filter.mp hA₂
      rw [(key hA₁ hl₁ h₁).2] at h₁
      rw [(key hA₂ hl₂ h₂).2] at h₂
      rw [← sdiff_union_inter A₁ F₀, ← sdiff_union_inter A₂ F₀, h₁, h₂]
      exact congrArg _ h₁₂
    · rw [card_powerset]
      exact Nat.pow_le_pow_right two_pos hF₀

end StatMech.Network
