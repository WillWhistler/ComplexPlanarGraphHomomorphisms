module

public import SymPlGH.Hardness.Sorted.PumpOneClosure
public import SymPlGH.Paper.GadgetsGluing

/-!
# The terminals of the averaging annulus

A complement to Lemma 28.2 (the averaging map), part (iv). The averaging annulus of a gadget
with two terminals on the left consists of the gadget, two new terminals `x, y` on the left, two
new right vertices `c, c'` and bundles of `1` and `ℓ - 1` edges, `ℓ` the period. If the gadget is
connected and its two terminals have degree exactly `ℓ`, then the annulus is connected, its two
terminals have degree exactly `ℓ`, and it is a plane gadget with both terminals on its outer
face: the annulus of a two-terminal value has a two-terminal value
(`annTable_mem_sortedExactTables`), and on twin classes this value is the nonzero multiple
`annConst` of the averaging map applied to the given value (`exists_annulus_exactTable`).

The annulus is built by the plane operations of the library (bundles, juxtaposition, rotation
and reflection of the terminals, gathering of terminals, the seam join); along each operation
the degrees of the terminals and the connections between them are followed (`ET`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.AnnulusTerminals

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Hardness.Sorted.PumpOne
open SymPlGH.Algorithm.Pfaffian
open scoped BigOperators Classical

/-! ### Reachability -/

section Reach

/-- Two vertices are joined by a chain of edges. -/
def Reach {X E : Type} (G : MultiGraph X E) : X → X → Prop :=
  Relation.EqvGen (EndpointStep G.src G.dst)

theorem Reach.refl {X E : Type} (G : MultiGraph X E) (u : X) : Reach G u u :=
  Relation.EqvGen.refl u

theorem Reach.symm {X E : Type} {G : MultiGraph X E} {u v : X} (h : Reach G u v) : Reach G v u :=
  Relation.EqvGen.symm _ _ h

theorem Reach.trans {X E : Type} {G : MultiGraph X E} {u v w : X} (h : Reach G u v)
    (h' : Reach G v w) : Reach G u w :=
  Relation.EqvGen.trans _ _ _ h h'

theorem Reach.edge {X E : Type} (G : MultiGraph X E) (e : E) : Reach G (G.src e) (G.dst e) :=
  Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩

/-- Chains of edges are carried along a map of vertices that carries edges to edges. -/
theorem Reach.map {X Y E F : Type} {G : MultiGraph X E} {G' : MultiGraph Y F} (φ : X → Y)
    (ψ : E → F) (hs : ∀ e, G'.src (ψ e) = φ (G.src e)) (hd : ∀ e, G'.dst (ψ e) = φ (G.dst e))
    {u v : X} (h : Reach G u v) : Reach G' (φ u) (φ v) := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, h1, h2⟩ := hab
    exact Relation.EqvGen.rel _ _ ⟨ψ e, by rw [hs, h1], by rw [hd, h2]⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

end Reach

/-! ### Linked terminals -/

/-- Every inner vertex is joined to a terminal, and the terminals related by `r` are joined. -/
structure Linked {m : ℕ} {V E : Type} (G : MultiGraph (Fin m ⊕ V) E)
    (r : Fin m → Fin m → Prop) : Prop where
  rooted : ∀ v, ∃ i, Reach G (.inr v) (.inl i)
  linked : ∀ i j, r i j → Reach G (.inl i) (.inl j)

theorem Linked.mono {m : ℕ} {V E : Type} {G : MultiGraph (Fin m ⊕ V) E}
    {r r' : Fin m → Fin m → Prop} (h : Linked G r) (hr : ∀ i j, r' i j → r i j) :
    Linked G r' :=
  ⟨h.rooted, fun i j hij => h.linked i j (hr i j hij)⟩

theorem Linked.graphConnected {m : ℕ} {V E : Type} [Fintype V] {G : MultiGraph (Fin m ⊕ V) E}
    (h : Linked G fun _ _ => True) : GraphConnected G := by
  have toMark : ∀ u, ∃ i, Reach G u (.inl i) := by
    rintro (i | v)
    · exact ⟨i, Reach.refl G _⟩
    · exact h.rooted v
  intro u v
  obtain ⟨i, hi⟩ := toMark u
  obtain ⟨j, hj⟩ := toMark v
  exact hi.trans ((h.linked i j trivial).trans hj.symm)

theorem linked_of_graphConnected {m : ℕ} {V E : Type} [Fintype V] {G : MultiGraph (Fin m ⊕ V) E}
    (hm : 0 < m) (h : GraphConnected G) : Linked G fun _ _ => True :=
  ⟨fun _ => ⟨⟨0, hm⟩, h _ _⟩, fun _ _ _ => h _ _⟩

/-! ### Sorted tensors with the degrees and the connections of their terminals -/

section Generic

variable {L R K : Type} [Fintype L] [Fintype R] [Field K] (B : Matrix L R K)

/-- The inner vertices outside the image of an injection of `Old` have degrees divisible by
`ℓ`. -/
def Neutral {m : ℕ} {V E : Type} [Fintype E] (G : MultiGraph (Fin m ⊕ V) E) (ℓ : ℕ)
    (Old : Type) : Prop :=
  ∃ emb : Old → V, Function.Injective emb ∧ ∀ v, ℓ ∣ G.degree (.inr v) ∨ ∃ o, emb o = v

/-- Sorted tensors at `m` ordered marks with shores `w` whose graph has the degree `deg i` at
mark `i`, every inner vertex joined to a mark, the marks related by `r` joined, and every inner
vertex outside the image of an injection of `Old` of degree divisible by `ℓ`. -/
def ET (κ : Prop) (ℓ : ℕ) (Old : Type) {m : ℕ} (w : Fin m → Fin 2) (deg : Fin m → ℕ)
    (r : Fin m → Fin m → Prop) : Set ((Fin m → L ⊕ R) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin m ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) = deg i) ∧ (κ → Linked G r) ∧
      Neutral G ℓ Old ∧ ∃ sort : V → Fin 2,
        f = typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim w sort)}

variable {B} {κ : Prop} {ℓ : ℕ} {Old : Type}

theorem ET.congr {m : ℕ} {w : Fin m → Fin 2} {deg deg' : Fin m → ℕ}
    {r r' : Fin m → Fin m → Prop} {f : (Fin m → L ⊕ R) → K} (hf : f ∈ ET B κ ℓ Old w deg r)
    (hdeg : ∀ i, deg i = deg' i) (hr : ∀ i j, r' i j → r i j) : f ∈ ET B κ ℓ Old w deg' r' := by
  obtain ⟨V, E, _, _, G, D, hd, hL, hN, sort, rfl⟩ := hf
  exact ⟨V, E, inferInstance, inferInstance, G, D, fun i => (hd i).trans (hdeg i), fun hκ => (hL hκ).mono hr,
    hN, sort, rfl⟩

theorem ET.equiv_old {Old' : Type} (e : Old ≃ Old') {m : ℕ} {w : Fin m → Fin 2}
    {deg : Fin m → ℕ} {r : Fin m → Fin m → Prop} {f : (Fin m → L ⊕ R) → K}
    (hf : f ∈ ET B κ ℓ Old w deg r) : f ∈ ET B κ ℓ Old' w deg r := by
  obtain ⟨V, E, _, _, G, D, hd, hL, ⟨emb, inj, hN⟩, sort, rfl⟩ := hf
  refine ⟨V, E, inferInstance, inferInstance, G, D, hd, hL,
    ⟨emb ∘ e.symm, inj.comp e.symm.injective, fun v => ?_⟩, sort, rfl⟩
  rcases hN v with h | ⟨o, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e o, by simp⟩

/-! ### Degrees through a map of the marks -/

theorem degree_portMap {n m : ℕ} {V E : Type} [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (G' : MultiGraph (Fin m ⊕ V) E) (π : Fin n → Fin m)
    (hsrc : ∀ e, G'.src e = Sum.map π id (G.src e))
    (hdst : ∀ e, G'.dst e = Sum.map π id (G.dst e)) (k : Fin m) :
    G'.degree (.inl k) = ∑ i ∈ Finset.univ.filter (fun i => π i = k), G.degree (.inl i) := by
  have one (u : Fin n ⊕ V) : (if Sum.map π id u = Sum.inl k then 1 else 0) =
      ∑ i ∈ Finset.univ.filter (fun i => π i = k), (if u = Sum.inl i then 1 else 0) := by
    rcases u with i | v
    · simp [Finset.sum_ite_eq, Finset.mem_filter]
    · simp
  simp only [degree_eq_sum]
  simp only [hsrc, hdst, one, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> rfl

theorem degree_portMap_inr {n m : ℕ} {V E : Type} [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (G' : MultiGraph (Fin m ⊕ V) E) (π : Fin n → Fin m)
    (hsrc : ∀ e, G'.src e = Sum.map π id (G.src e))
    (hdst : ∀ e, G'.dst e = Sum.map π id (G.dst e)) (v : V) :
    G'.degree (.inr v) = G.degree (.inr v) := by
  have one (u : Fin n ⊕ V) : (if Sum.map π id u = Sum.inr v then 1 else 0) =
      (if u = Sum.inr v then 1 else 0) := by
    rcases u with i | w <;> simp
  simp only [degree_eq_sum, hsrc, hdst, one]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> rfl

/-- The relation on the new marks made by the images of related old marks. -/
def Rim {n m : ℕ} (π : Fin n → Fin m) (r : Fin n → Fin n → Prop) (k k' : Fin m) : Prop :=
  ∃ i j, π i = k ∧ π j = k' ∧ r i j

theorem linked_portMap {n m : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E)
    (G' : MultiGraph (Fin m ⊕ V) E) (π : Fin n → Fin m)
    (hsrc : ∀ e, G'.src e = Sum.map π id (G.src e))
    (hdst : ∀ e, G'.dst e = Sum.map π id (G.dst e)) {r : Fin n → Fin n → Prop}
    (hL : Linked G r) : Linked G' (Relation.EqvGen (Rim π r)) := by
  have carry {u v : Fin n ⊕ V} (h : Reach G u v) : Reach G' (Sum.map π id u) (Sum.map π id v) :=
    Reach.map (Sum.map π id) id (fun e => hsrc e) (fun e => hdst e) h
  refine ⟨fun v => ?_, fun k k' h => ?_⟩
  · obtain ⟨i, hi⟩ := hL.rooted v
    exact ⟨π i, carry hi⟩
  · induction h with
    | rel a b hab =>
      obtain ⟨i, j, rfl, rfl, hij⟩ := hab
      exact carry (hL.linked i j hij)
    | refl a => exact Reach.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- A relation all of whose new marks reach one hub through the images is total. -/
theorem rim_total_of_hub {n m : ℕ} (π : Fin n → Fin m) (r : Fin n → Fin n → Prop) (hub : Fin m)
    (h : ∀ k, ∃ i j, π i = k ∧ π j = hub ∧ r i j) (k k' : Fin m) :
    Relation.EqvGen (Rim π r) k k' := by
  obtain ⟨i, j, hi, hj, hij⟩ := h k
  obtain ⟨i', j', hi', hj', hij'⟩ := h k'
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨i, j, hi, hj, hij⟩)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨i', j', hi', hj', hij'⟩))

theorem et_portMap {n m : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (G' : MultiGraph (Fin m ⊕ V) E) (hG' : Nonempty (OrderedBoundaryDrawing G'))
    (π : Fin n → Fin m) (hπ : Function.Surjective π)
    (hsrc : ∀ e, G'.src e = Sum.map π id (G.src e))
    (hdst : ∀ e, G'.dst e = Sum.map π id (G.dst e)) (w : Fin m → Fin 2) (sort : V → Fin 2)
    {deg : Fin n → ℕ} (hdeg : ∀ i, G.degree (.inl i) = deg i) {r : Fin n → Fin n → Prop}
    (hL : κ → Linked G r) (hN : Neutral G ℓ Old) :
    (fun y => typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
      (Sum.elim (w ∘ π) sort) (y ∘ π)) ∈
      ET B κ ℓ Old w (fun k => ∑ i ∈ Finset.univ.filter (fun i => π i = k), deg i)
        (Relation.EqvGen (Rim π r)) := by
  obtain ⟨emb, inj, hN⟩ := hN
  refine ⟨V, E, inferInstance, inferInstance, G', hG', fun k => ?_,
    fun hκ => linked_portMap G G' π hsrc hdst (hL hκ),
    ⟨emb, inj, fun v => by rw [degree_portMap_inr G G' π hsrc hdst v]; exact hN v⟩, sort, ?_⟩
  · rw [degree_portMap G G' π hsrc hdst k]
    exact Finset.sum_congr rfl fun i _ => hdeg i
  · exact funext fun y => (typedBoundaryGraphValue_portMap G G' π hπ hsrc hdst
      (fun _ => doubleTable B) shoreOf w sort y).symm

/-! ### Rotation, reflection and gathering of the marks -/

theorem sum_filter_equiv {n : ℕ} (π : Fin n ≃ Fin n) (deg : Fin n → ℕ) (k : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun i => π i = k), deg i = deg (π.symm k) := by
  rw [Finset.sum_eq_single (π.symm k)]
  · intro i hi hne
    exact absurd (by rw [← (Finset.mem_filter.mp hi).2, Equiv.symm_apply_apply]) hne
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) h

theorem rim_equiv {n : ℕ} (π : Fin n ≃ Fin n) (r : Fin n → Fin n → Prop) (k k' : Fin n)
    (h : r (π.symm k) (π.symm k')) : Relation.EqvGen (Rim π r) k k' :=
  Relation.EqvGen.rel _ _ ⟨π.symm k, π.symm k', by simp, by simp, h⟩

theorem et_rotate {a : ℕ} {w : Fin (a + 2) → Fin 2} {deg : Fin (a + 2) → ℕ}
    {r : Fin (a + 2) → Fin (a + 2) → Prop} {f : (Fin (a + 2) → L ⊕ R) → K}
    (hf : f ∈ ET B κ ℓ Old (w ∘ finRotate (a + 2)) deg r) :
    (fun p => f (p ∘ finRotate (a + 2))) ∈ ET B κ ℓ Old w (fun k => deg ((finRotate (a + 2)).symm k))
      (fun k k' => r ((finRotate (a + 2)).symm k) ((finRotate (a + 2)).symm k')) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hd, hL, hN, sort, rfl⟩ := hf
  exact ET.congr (et_portMap G (cyclicBoundaryGraph G) ⟨D.rotateCut⟩ (finRotate (a + 2))
    (finRotate (a + 2)).surjective (fun _ => rfl) (fun _ => rfl) w sort hd hL hN)
    (fun k => sum_filter_equiv _ deg k) (fun k k' h => rim_equiv _ r k k' h)

theorem et_reflect {a : ℕ} {w : Fin a → Fin 2} {deg : Fin a → ℕ} {r : Fin a → Fin a → Prop}
    {f : (Fin a → L ⊕ R) → K} (hf : f ∈ ET B κ ℓ Old (w ∘ Fin.rev) deg r) :
    (fun p => f (p ∘ Fin.rev)) ∈ ET B κ ℓ Old w (fun k => deg k.rev) (fun k k' => r k.rev k'.rev) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hd, hL, hN, sort, rfl⟩ := hf
  exact ET.congr (et_portMap G (reflectedBoundaryGraph G) ⟨D.reflectBoundary⟩ (Fin.revPerm (n := a))
    Fin.rev_surjective (fun _ => rfl) (fun _ => rfl) w sort hd hL hN)
    (fun k => sum_filter_equiv (Fin.revPerm (n := a)) deg k)
    (fun k k' h => rim_equiv (Fin.revPerm (n := a)) r k k' h)

theorem et_gather {a b : ℕ} {w : Fin (a + 1) → Fin 2} {deg : Fin (a + (b + 1)) → ℕ}
    {r : Fin (a + (b + 1)) → Fin (a + (b + 1)) → Prop} {f : (Fin (a + (b + 1)) → L ⊕ R) → K}
    (hf : f ∈ ET B κ ℓ Old (w ∘ gatherMap a b) deg r) :
    (fun pins : Fin (a + 1) → L ⊕ R => f (copyGatherPins (b := b) pins)) ∈
      ET B κ ℓ Old w (fun k => ∑ i ∈ Finset.univ.filter (fun i => gatherMap a b i = k), deg i)
        (Relation.EqvGen (Rim (gatherMap a b) r)) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hd, hL, hN, sort, rfl⟩ := hf
  let π := gatherMap a b
  have hmap (v : Fin (a + (b + 1)) ⊕ V) : copyGatherVertex v = Sum.map π id v := by
    rcases v with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [copyGatherVertex_kept, Sum.map_inl, π, gatherMap, Fin.addCases_left]
      · simp only [copyGatherVertex_merged, Sum.map_inl, π, gatherMap, Fin.addCases_right]
    · rfl
  have hπ : Function.Surjective π := by
    intro k
    refine Fin.lastCases ⟨Fin.natAdd a 0, by simp [π, gatherMap]⟩
      (fun j => ⟨Fin.castAdd (b + 1) j, ?_⟩) k
    simp only [π, gatherMap, Fin.addCases_left]
    rfl
  have hpins (pins : Fin (a + 1) → L ⊕ R) : copyGatherPins (b := b) pins = pins ∘ π := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [copyGatherPins, π, gatherMap]
    · simp [copyGatherPins, π, gatherMap]
  have h := et_portMap (B := B) G (copyGatherGraph G) ⟨D.gatherCopyTail⟩ π hπ (fun e => hmap _)
    (fun e => hmap _) w sort hd hL hN
  simpa only [hpins] using h

/-- The degrees after gathering: the kept marks keep theirs, the gathered mark has the sum. -/
theorem sum_filter_gather_castAdd {a b : ℕ} (deg : Fin (a + (b + 1)) → ℕ) (i : Fin a) :
    ∑ j ∈ Finset.univ.filter (fun j => gatherMap a b j = Fin.castAdd 1 i), deg j =
      deg (Fin.castAdd (b + 1) i) := by
  rw [Finset.sum_eq_single (Fin.castAdd (b + 1) i)]
  · intro j hj hne
    exfalso
    have hj' := (Finset.mem_filter.mp hj).2
    revert hne hj'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · intro hne hk
      simp only [gatherMap, Fin.addCases_left] at hk
      exact hne (by rw [Fin.castAdd_inj.mp hk])
    · intro _ hk
      simp only [gatherMap, Fin.addCases_right] at hk
      exact absurd (congrArg Fin.val hk) (by simp; omega)
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gatherMap]⟩) h

theorem sum_filter_gather_last {a b : ℕ} (deg : Fin (a + (b + 1)) → ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j => gatherMap a b j = Fin.last a), deg j =
      ∑ j : Fin (b + 1), deg (Fin.natAdd a j) := by
  have hfilter : Finset.univ.filter (fun j => gatherMap a b j = Fin.last a) =
      Finset.univ.map (Fin.natAddEmb a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.natAddEmb_apply]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [gatherMap, Fin.addCases_left]
      constructor
      · intro h; exact absurd (congrArg Fin.val h) (by simp [Fin.val_last]; exact k.isLt.ne)
      · rintro ⟨l, hl⟩
        exact absurd (congrArg Fin.val hl) (by simp; omega)
    · simp only [gatherMap, Fin.addCases_right, true_iff]
      exact ⟨k, rfl⟩
  rw [hfilter, Finset.sum_map]
  rfl

/-! ### Bundles -/

theorem et_edgePow (k : ℕ) (hk : 0 < k) :
    edgePow B k ∈ ET B κ ℓ Empty ![0, 1] (fun _ => k) (fun _ _ => True) := by
  let D := boundaryEdgeOrderedDrawing
  have nonnegative : ∀ v, 0 ≤ (D.drawing.point v).2 := by
    rintro (i | v)
    · rw [D.boundaryAxis i]
    · exact v.elim
  obtain ⟨out, same, inside⟩ := D.drawing.exists_replicateDrawing_upperHalfPlane nonnegative
    D.privateCurves (fun _ => k)
  let placed : OrderedBoundaryDrawing (boundaryEdgeGraph.replicateOccurrences (fun _ => k)) :=
    ⟨out, fun i => by rw [same]; exact D.boundaryAxis i,
      by rw [same]; exact D.boundaryOrder,
      fun v => by rw [same]; exact D.privateVertices v, inside⟩
  refine ⟨Empty, (Σ _ : Unit, Fin k), inferInstance, inferInstance,
    boundaryEdgeGraph.replicateOccurrences (fun _ => k), ⟨placed⟩, ?_, ?_,
    ⟨Empty.elim, fun x => x.elim, fun v => v.elim⟩, Empty.elim, rfl⟩
  · intro i
    rw [degree_eq_sum]
    fin_cases i <;> simp [MultiGraph.replicateOccurrences, boundaryEdgeGraph]
  · intro _
    refine ⟨fun v => v.elim, fun i j _ => ?_⟩
    have e : Reach (boundaryEdgeGraph.replicateOccurrences (fun _ => k)) (.inl 0) (.inl 1) :=
      Reach.edge _ ⟨(), ⟨0, hk⟩⟩
    fin_cases i <;> fin_cases j
    · exact Reach.refl _ _
    · exact e
    · exact e.symm
    · exact Reach.refl _ _

/-! ### The seam join -/

section Seam

open SymPlGH.Paper

variable {a b c : ℕ} {V W E F : Type}

/-- The seam graph of two ordered graphs. -/
abbrev seamGraph (G : MultiGraph (Fin (a + b) ⊕ V) E) (H : MultiGraph (Fin (c + b) ⊕ W) F) :
    MultiGraph (Fin (a + c) ⊕ (Fin b ⊕ (V ⊕ W))) (E ⊕ F) :=
  boundarySeamGraph (splitBoundaryGraph G) (splitBoundaryGraph H)

theorem reach_seamLeft (G : MultiGraph (Fin (a + b) ⊕ V) E) (H : MultiGraph (Fin (c + b) ⊕ W) F)
    {x y : Fin (a + b) ⊕ V} (h : Reach G x y) :
    Reach (seamGraph G H) (seamLeftVertex x) (seamLeftVertex y) :=
  Reach.map seamLeftVertex Sum.inl (fun e => seamLeft_split (G.src e))
    (fun e => seamLeft_split (G.dst e)) h

theorem reach_seamRight (G : MultiGraph (Fin (a + b) ⊕ V) E) (H : MultiGraph (Fin (c + b) ⊕ W) F)
    {x y : Fin (c + b) ⊕ W} (h : Reach H x y) :
    Reach (seamGraph G H) (seamRightVertex x) (seamRightVertex y) :=
  Reach.map seamRightVertex Sum.inr (fun e => seamRight_split (H.src e))
    (fun e => seamRight_split (H.dst e)) h

theorem seam_cover (u : Fin (a + c) ⊕ (Fin b ⊕ (V ⊕ W))) :
    (∃ x, seamLeftVertex (c := c) (W := W) x = u) ∨
      ∃ y, seamRightVertex (a := a) (V := V) y = u := by
  rcases u with i | (j | (v | w))
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · exact Or.inl ⟨.inl (Fin.castAdd b k), by simp [seamLeftVertex]⟩
    · exact Or.inr ⟨.inl (Fin.castAdd b k.rev), by simp [seamRightVertex]⟩
  · exact Or.inl ⟨.inl (Fin.natAdd a j), by simp [seamLeftVertex]⟩
  · exact Or.inl ⟨.inr v, rfl⟩
  · exact Or.inr ⟨.inr w, rfl⟩

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

omit [Fintype V] [Fintype W] in
theorem degree_seam_left (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (i : Fin a) :
    (seamGraph G H).degree (.inl (Fin.castAdd c i)) = G.degree (.inl (Fin.castAdd b i)) :=
  vertexDegree_seamGadget_left (ofLibGraph G) (ofLibGraph H) i

omit [Fintype V] [Fintype W] in
theorem degree_seam_right (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (i : Fin c) :
    (seamGraph G H).degree (.inl (Fin.natAdd a i)) = H.degree (.inl (Fin.castAdd b i.rev)) :=
  vertexDegree_seamGadget_right (ofLibGraph G) (ofLibGraph H) i

omit [Fintype V] [Fintype W] in
theorem degree_seam_shared (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (j : Fin b) :
    (seamGraph G H).degree (.inr (.inl j)) =
      G.degree (.inl (Fin.natAdd a j)) + H.degree (.inl (Fin.natAdd c j)) :=
  vertexDegree_seamGadget_shared (ofLibGraph G) (ofLibGraph H) j

omit [Fintype V] [Fintype W] in
theorem degree_seam_innerLeft (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (v : V) :
    (seamGraph G H).degree (.inr (.inr (.inl v))) = G.degree (.inr v) :=
  vertexDegree_seamGadget_innerLeft (ofLibGraph G) (ofLibGraph H) v

omit [Fintype V] [Fintype W] in
theorem degree_seam_innerRight (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (w : W) :
    (seamGraph G H).degree (.inr (.inr (.inr w))) = H.degree (.inr w) :=
  vertexDegree_seamGadget_innerRight (ofLibGraph G) (ofLibGraph H) w

omit [Fintype V] [Fintype W] in
theorem neutral_seam {Old₁ Old₂ : Type} (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (hG : Neutral G ℓ Old₁) (hH : Neutral H ℓ Old₂)
    (shared : ∀ j : Fin b,
      ℓ ∣ G.degree (.inl (Fin.natAdd a j)) + H.degree (.inl (Fin.natAdd c j))) :
    Neutral (seamGraph G H) ℓ (Old₁ ⊕ Old₂) := by
  obtain ⟨e₁, i₁, h₁⟩ := hG
  obtain ⟨e₂, i₂, h₂⟩ := hH
  let emb : Old₁ ⊕ Old₂ → Fin b ⊕ (V ⊕ W) :=
    fun o => Sum.inr (Sum.elim (fun o₁ => Sum.inl (e₁ o₁)) (fun o₂ => Sum.inr (e₂ o₂)) o)
  refine ⟨emb, ?_, ?_⟩
  · rintro (o | o) (o' | o') h
    · simp only [emb, Sum.elim_inl, Sum.inr.injEq, Sum.inl.injEq] at h
      rw [i₁ h]
    · simp [emb] at h
    · simp [emb] at h
    · simp only [emb, Sum.elim_inr, Sum.inr.injEq] at h
      rw [i₂ h]
  · rintro (j | (v | w))
    · left; rw [degree_seam_shared]; exact shared j
    · rcases h₁ v with h | ⟨o, rfl⟩
      · left; rw [degree_seam_innerLeft]; exact h
      · right; exact ⟨.inl o, rfl⟩
    · rcases h₂ w with h | ⟨o, rfl⟩
      · left; rw [degree_seam_innerRight]; exact h
      · right; exact ⟨.inr o, rfl⟩

/-- The value, drawing and degrees of the seam join. -/
theorem et_joinSeam_raw {u : Fin (a + b) → Fin 2} {v : Fin (c + b) → Fin 2}
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (G : MultiGraph (Fin (a + b) ⊕ V) E) (D : OrderedBoundaryDrawing G) (sG : V → Fin 2)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (T : OrderedBoundaryDrawing H) (sH : W → Fin 2)
    {r' : Fin (a + c) → Fin (a + c) → Prop} (hL : κ → Linked (seamGraph G H) r') {Old' : Type}
    (hN : Neutral (seamGraph G H) ℓ Old') :
    boundarySeamContraction
        (typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim u sG))
        (typedBoundaryGraphValue H (fun _ => doubleTable B) shoreOf (Sum.elim v sH)) ∈
      ET B κ ℓ Old' (boundarySeamWord u v)
        (Fin.append (fun i => G.degree (.inl (Fin.castAdd b i)))
          (fun j => H.degree (.inl (Fin.castAdd b j.rev)))) r' := by
  let Ls := Sum.elim u sG ∘ splitBoundaryVertexEquiv
  let Rs := Sum.elim v sH ∘ splitBoundaryVertexEquiv
  have hsort : boundarySeamSort Ls Rs =
      Sum.elim (boundarySeamWord u v) (fun v => boundarySeamSort Ls Rs (.inr v)) := by
    funext x
    rcases x with i | y
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [boundarySeamSort, Ls, Fin.addCases_left, Function.comp_apply,
          boundarySeamWord, Sum.elim_inl, Fin.append_left]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
      · simp only [boundarySeamSort, Rs, Fin.addCases_right, Function.comp_apply,
          boundarySeamWord, Sum.elim_inl, Fin.append_right]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
    · rfl
  have hmatch : ∀ j, Ls (.inr (.inl j)) = Rs (.inr (.inl j)) := by
    intro j
    simp only [Ls, Rs, Function.comp_apply, splitBoundaryVertexEquiv_shared, Sum.elim_inl]
    exact matched j
  refine ⟨Fin b ⊕ (V ⊕ W), E ⊕ F, inferInstance, inferInstance, seamGraph G H,
    ⟨SplitBoundaryDrawing.joinOrderedSeam D T⟩, fun k => ?_, hL, hN,
    fun v => boundarySeamSort Ls Rs (.inr v), ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [degree_seam_left, Fin.append_left]
    · rw [degree_seam_right, Fin.append_right]
  funext pins
  let x (i : Fin a) := pins (Fin.castAdd c i)
  let y (j : Fin c) := pins (Fin.natAdd a j.rev)
  have order : Fin.append x (y ∘ Fin.rev) = pins := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply, x, y, Fin.rev_rev]
  have read := typedBoundaryGraphValue_boundarySeam_all Ls Rs
    (splitBoundaryGraph (a := a) (b := b) G) (splitBoundaryGraph (a := c) (b := b) H)
    (fun _ => doubleTable B) (fun _ => doubleTable B) shoreOf hmatch x y
  rw [order, hsort] at read
  have labels : (Sum.elim (fun _ : E => doubleTable B) (fun _ : F => doubleTable B)) =
      fun _ => doubleTable B := funext fun e => by rcases e with e | e <;> rfl
  rw [labels] at read
  rw [read]
  simp only [boundarySeamContraction]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [splitTypedSeamValue_splitBoundaryGraph, splitTypedSeamValue_splitBoundaryGraph]

omit [Fintype E] [Fintype F] in
/-- The seam join of two connected pieces along at least one shared mark is connected. -/
theorem linked_seam_total (hb : 0 < b) (hac : 0 < a + c) (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (hG : Linked G fun _ _ => True)
    (hH : Linked H fun _ _ => True) : Linked (seamGraph G H) fun _ _ => True := by
  have cG := hG.graphConnected
  have cH := hH.graphConnected
  let j0 : Fin b := ⟨0, hb⟩
  let hub : Fin (a + c) ⊕ (Fin b ⊕ (V ⊕ W)) := .inr (.inl j0)
  have toHub : ∀ u, Reach (seamGraph G H) u hub := by
    intro u
    rcases seam_cover (a := a) (b := b) (c := c) u with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have h := reach_seamLeft G H (cG x (.inl (Fin.natAdd a j0)))
      simpa [seamLeftVertex, hub] using h
    · have h := reach_seamRight G H (cH y (.inl (Fin.natAdd c j0)))
      simpa [seamRightVertex, hub] using h
  have conn : GraphConnected (seamGraph G H) := fun u v => (toHub u).trans (toHub v).symm
  exact linked_of_graphConnected hac conn

omit [Fintype E] [Fintype F] in
/-- The seam join along no shared mark of two connected pieces: the marks of each piece are
joined. -/
theorem linked_seam_zero (ha : 0 < a) (hc : 0 < c) (G : MultiGraph (Fin (a + 0) ⊕ V) E)
    (H : MultiGraph (Fin (c + 0) ⊕ W) F) (hG : Linked G fun _ _ => True)
    (hH : Linked H fun _ _ => True) :
    Linked (seamGraph G H) fun k k' => ((k : ℕ) < a ↔ (k' : ℕ) < a) := by
  have cG := hG.graphConnected
  have cH := hH.graphConnected
  refine ⟨fun w => ?_, fun k k' hkk => ?_⟩
  · rcases w with j | (v | w)
    · exact j.elim0
    · refine ⟨Fin.castAdd c ⟨0, ha⟩, ?_⟩
      have h := reach_seamLeft G H (cG (.inr v) (.inl (Fin.castAdd 0 ⟨0, ha⟩)))
      simp only [seamLeftVertex, Fin.addCases_left] at h
      exact h
    · refine ⟨Fin.natAdd a (⟨0, hc⟩ : Fin c).rev, ?_⟩
      have h := reach_seamRight G H (cH (.inr w) (.inl (Fin.castAdd 0 ⟨0, hc⟩)))
      simp only [seamRightVertex, Fin.addCases_left] at h
      exact h
  · revert hkk
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) k' <;> intro hkk
    · have h := reach_seamLeft G H (cG (.inl (Fin.castAdd 0 i)) (.inl (Fin.castAdd 0 i')))
      simp only [seamLeftVertex, Fin.addCases_left] at h
      exact h
    · exfalso; revert hkk; simp
    · exfalso; revert hkk; simp
    · have h := reach_seamRight G H (cH (.inl (Fin.castAdd 0 j.rev)) (.inl (Fin.castAdd 0 j'.rev)))
      simp only [seamRightVertex, Fin.addCases_left, Fin.rev_rev] at h
      exact h

theorem et_joinSeam {u : Fin (a + b) → Fin 2} {v : Fin (c + b) → Fin 2}
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j)) (hb : 0 < b) (hac : 0 < a + c)
    {dG : Fin (a + b) → ℕ} {dH : Fin (c + b) → ℕ} {Old₁ Old₂ : Type}
    (shared : ∀ j : Fin b, ℓ ∣ dG (Fin.natAdd a j) + dH (Fin.natAdd c j))
    {f : (Fin (a + b) → L ⊕ R) → K} {g : (Fin (c + b) → L ⊕ R) → K}
    (hf : f ∈ ET B κ ℓ Old₁ u dG fun _ _ => True) (hg : g ∈ ET B κ ℓ Old₂ v dH fun _ _ => True) :
    boundarySeamContraction f g ∈ ET B κ ℓ (Old₁ ⊕ Old₂) (boundarySeamWord u v)
      (Fin.append (fun i => dG (Fin.castAdd b i)) (fun j => dH (Fin.castAdd b j.rev)))
      fun _ _ => True := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdG, hLG, hNG, sG, rfl⟩ := hf
  obtain ⟨W, F, _, _, H, ⟨T⟩, hdH, hLH, hNH, sH, rfl⟩ := hg
  refine ET.congr (et_joinSeam_raw matched G D sG H T sH
    (fun hκ => linked_seam_total hb hac G H (hLG hκ) (hLH hκ))
    (neutral_seam G H hNG hNH fun j => by rw [hdG, hdH]; exact shared j)) (fun k => ?_)
    (fun _ _ h => h)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left, hdG]
  · simp only [Fin.append_right, hdH]

end Seam

/-- Two connected pieces side by side, the second read in reverse. -/
theorem et_juxtaposeRev {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {u : Fin a → Fin 2}
    {v : Fin c → Fin 2} {dG : Fin a → ℕ} {dH : Fin c → ℕ} {Old₁ Old₂ : Type}
    {f : (Fin a → L ⊕ R) → K} {g : (Fin c → L ⊕ R) → K}
    (hf : f ∈ ET B κ ℓ Old₁ u dG fun _ _ => True) (hg : g ∈ ET B κ ℓ Old₂ v dH fun _ _ => True) :
    (fun pins : Fin (a + c) → L ⊕ R =>
      f (fun i => pins (Fin.castAdd c i)) * g (fun j => pins (Fin.natAdd a j.rev))) ∈
        ET B κ ℓ (Old₁ ⊕ Old₂) (Fin.append u (fun j => v j.rev)) (Fin.append dG (fun j => dH j.rev))
          (fun k k' => ((k : ℕ) < a ↔ (k' : ℕ) < a)) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdG, hLG, hNG, sG, rfl⟩ := hf
  obtain ⟨W, F, _, _, H, ⟨T⟩, hdH, hLH, hNH, sH, rfl⟩ := hg
  have h := et_joinSeam_raw (B := B) (a := a) (b := 0) (c := c) (u := u) (v := v)
    (fun j => j.elim0) G D sG H T sH (fun hκ => linked_seam_zero ha hc G H (hLG hκ) (hLH hκ))
    (neutral_seam (a := a) (b := 0) (c := c) G H hNG hNH fun j => j.elim0)
  have word : boundarySeamWord (a := a) (b := 0) (c := c) u v = Fin.append u (fun j => v j.rev) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [boundarySeamWord, Fin.append_left]; rfl
    · simp only [boundarySeamWord, Fin.append_right]; rfl
  rw [word] at h
  refine ET.congr (Set.mem_of_eq_of_mem ?_ h) (fun k => ?_) (fun _ _ h => h)
  · funext pins
    simp only [boundarySeamContraction, Fintype.sum_unique]
    congr 1
    · congr 1
      funext i
      rw [Fin.append_right_nil _ _ rfl]; rfl
    · congr 1
      funext i
      rw [Fin.append_right_nil _ _ rfl]; rfl
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]; exact hdG _
    · simp only [Fin.append_right]; exact hdH _

/-! ### The pieces of the annulus -/

theorem et_edge (σ : Fin 2) (k : ℕ) (hk : 0 < k) :
    edge B σ k ∈ ET B κ ℓ Empty ![σ, 1 - σ] (fun _ => k) (fun _ _ => True) := by
  rcases Fin.exists_fin_two.mp ⟨σ, rfl⟩ with h | h <;> subst h
  · have e : (![(0 : Fin 2), 1 - 0] : Fin 2 → Fin 2) = ![0, 1] := by
      funext i; fin_cases i <;> rfl
    rw [e, edge_zero]
    exact et_edgePow k hk
  · have e : (![(1 : Fin 2), 1 - 1] : Fin 2 → Fin 2) ∘ Fin.rev = ![0, 1] := by
      funext i; fin_cases i <;> rfl
    rw [edge_one]
    exact ET.congr (et_reflect (w := ![(1 : Fin 2), 1 - 1]) (f := edgePow B k)
      (by rw [e]; exact et_edgePow k hk)) (fun _ => rfl) (fun _ _ _ => trivial)

/-- **The cherry**: marks `(v, u, p)`, bundles `u–p` of `k₁` and `v–p` of `k₂` edges; the marks
have the degrees `k₂, k₁, k₁ + k₂`, and the graph is connected. -/
theorem et_cherry (σ : Fin 2) (k₁ k₂ : ℕ) (h₁ : 0 < k₁) (h₂ : 0 < k₂) :
    (fun q : Fin 3 → L ⊕ R => edge B σ k₁ ![q 1, q 2] * edge B σ k₂ ![q 0, q 2]) ∈
      ET B κ ℓ Empty ![σ, σ, 1 - σ] ![k₂, k₁, k₁ + k₂] (fun _ _ => True) := by
  have j1 := et_juxtaposeRev (a := 2) (c := 2) two_pos two_pos (et_edge (B := B) (κ := κ) (ℓ := ℓ) σ k₁ h₁)
    (et_edge (B := B) (κ := κ) (ℓ := ℓ) σ k₂ h₂)
  have e2 : (![σ, σ, 1 - σ, 1 - σ] ∘ finRotate 4 : Fin 4 → Fin 2) =
      Fin.append ![σ, 1 - σ] (fun j => (![σ, 1 - σ] : Fin 2 → Fin 2) j.rev) := by
    funext i; fin_cases i <;> rfl
  have h2 := et_rotate (a := 2) (w := ![σ, σ, 1 - σ, 1 - σ]) (by rw [e2]; exact j1)
  have e3 : (![σ, σ, 1 - σ] ∘ gatherMap 2 1 : Fin 4 → Fin 2) = ![σ, σ, 1 - σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  have h3 := et_gather (a := 2) (b := 1) (w := ![σ, σ, 1 - σ]) (by rw [e3]; exact h2)
  refine ET.congr (ET.equiv_old (Equiv.emptySum Empty Empty) (Set.mem_of_eq_of_mem ?_ h3)) (fun k => ?_) (fun k k' _ => ?_)
  · funext q
    congr 1
  · fin_cases k
    · exact sum_filter_gather_castAdd (a := 2) (b := 1) _ 0
    · exact sum_filter_gather_castAdd (a := 2) (b := 1) _ 1
    · refine (sum_filter_gather_last (a := 2) (b := 1) _).trans ?_
      rw [Fin.sum_univ_two]
      rfl
  · exact rim_total_of_hub _ _ (Fin.last 2) (by decide) k k'

/-- **The cherry with the piece `X`**: marks `(p, u, v)`, value
`X(u,v) E(u,p)^{k₁} E(v,p)^{k₂}`; the marks have the degrees `k₁ + k₂`, `k₁ + d₀`, `d₁ + k₂`
for the degrees `d₀, d₁` of the marks of `X`, and the graph is connected if that of `X` is. -/
theorem et_cherryX (σ : Fin 2) (k₁ k₂ : ℕ) (h₁ : 0 < k₁) (h₂ : 0 < k₂) {dX : Fin 2 → ℕ}
    {X : (Fin 2 → L ⊕ R) → K} (hX : X ∈ ET B κ ℓ Old ![σ, σ] dX fun _ _ => True) :
    (fun q : Fin 3 → L ⊕ R => X ![q 1, q 2] * (edge B σ k₁ ![q 1, q 0] * edge B σ k₂ ![q 2, q 0])) ∈
      ET B κ ℓ Old ![1 - σ, σ, σ] ![k₁ + k₂, k₁ + dX 0, dX 1 + k₂] (fun _ _ => True) := by
  have c0 := et_cherry (B := B) (κ := κ) (ℓ := ℓ) σ k₁ k₂ h₁ h₂
  have e1 : (![σ, 1 - σ, σ] ∘ finRotate 3 : Fin 3 → Fin 2) = ![1 - σ, σ, σ] := by
    funext i; fin_cases i <;> rfl
  have e1' : (![1 - σ, σ, σ] ∘ finRotate 3 : Fin 3 → Fin 2) = ![σ, σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  have c1 := et_rotate (a := 1) (w := ![1 - σ, σ, σ]) (by rw [e1']; exact c0)
  have c2 := et_rotate (a := 1) (w := ![σ, 1 - σ, σ]) (by rw [e1]; exact c1)
  have c2' := ET.congr c2 (deg' := ![k₁, k₁ + k₂, k₂]) (r' := fun _ _ => True)
    (fun k => by fin_cases k <;> rfl) (fun _ _ _ => trivial)
  have j := et_juxtaposeRev (a := 2) (c := 3) two_pos three_pos hX c2'
  have w1 : (![1 - σ, σ, σ, σ, σ] ∘ finRotate 5 : Fin 5 → Fin 2) = ![σ, σ, σ, σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  have w0 : (![σ, σ, σ, σ, 1 - σ] ∘ finRotate 5 : Fin 5 → Fin 2) =
      Fin.append ![σ, σ] (fun j => (![σ, 1 - σ, σ] : Fin 3 → Fin 2) j.rev) := by
    funext i; fin_cases i <;> rfl
  have r1 := et_rotate (a := 3) (w := ![σ, σ, σ, σ, 1 - σ]) (by rw [w0]; exact j)
  have r2 := et_rotate (a := 3) (w := ![1 - σ, σ, σ, σ, σ]) (by rw [w1]; exact r1)
  have g1w : (![1 - σ, σ, σ, σ] ∘ gatherMap 3 1 : Fin 5 → Fin 2) = ![1 - σ, σ, σ, σ, σ] := by
    funext i; fin_cases i <;> rfl
  have g1 := et_gather (a := 3) (b := 1) (w := ![1 - σ, σ, σ, σ]) (by rw [g1w]; exact r2)
  have g1' := ET.congr g1 (deg' := ![k₁ + k₂, k₁, dX 0, dX 1 + k₂]) (r' := fun _ _ => True)
    (fun k => by
      fin_cases k
      · exact sum_filter_gather_castAdd (a := 3) (b := 1) _ 0
      · exact sum_filter_gather_castAdd (a := 3) (b := 1) _ 1
      · exact sum_filter_gather_castAdd (a := 3) (b := 1) _ 2
      · refine (sum_filter_gather_last (a := 3) (b := 1) _).trans ?_
        rw [Fin.sum_univ_two]
        rfl)
    (fun k k' _ => rim_total_of_hub _ _ (Fin.last 3) (by decide) k k')
  have r3w : (![σ, 1 - σ, σ, σ] ∘ finRotate 4 : Fin 4 → Fin 2) = ![1 - σ, σ, σ, σ] := by
    funext i; fin_cases i <;> rfl
  have r3 := et_rotate (a := 2) (w := ![σ, 1 - σ, σ, σ]) (by rw [r3w]; exact g1')
  have r3' := ET.congr r3 (deg' := ![dX 1 + k₂, k₁ + k₂, k₁, dX 0]) (r' := fun _ _ => True)
    (fun k => by fin_cases k <;> rfl) (fun _ _ _ => trivial)
  have g2w : (![σ, 1 - σ, σ] ∘ gatherMap 2 1 : Fin 4 → Fin 2) = ![σ, 1 - σ, σ, σ] := by
    funext i; fin_cases i <;> rfl
  have g2 := et_gather (a := 2) (b := 1) (w := ![σ, 1 - σ, σ]) (by rw [g2w]; exact r3')
  have g2' := ET.congr g2 (deg' := ![dX 1 + k₂, k₁ + k₂, k₁ + dX 0]) (r' := fun _ _ => True)
    (fun k => by
      fin_cases k
      · exact sum_filter_gather_castAdd (a := 2) (b := 1) _ 0
      · exact sum_filter_gather_castAdd (a := 2) (b := 1) _ 1
      · refine (sum_filter_gather_last (a := 2) (b := 1) _).trans ?_
        rw [Fin.sum_univ_two]
        rfl)
    (fun k k' _ => rim_total_of_hub _ _ (Fin.last 2) (by decide) k k')
  have r4w : (![σ, σ, 1 - σ] ∘ finRotate 3 : Fin 3 → Fin 2) = ![σ, 1 - σ, σ] := by
    funext i; fin_cases i <;> rfl
  have r4 := et_rotate (a := 1) (w := ![σ, σ, 1 - σ]) (by rw [r4w]; exact g2')
  have r5 := et_rotate (a := 1) (w := ![1 - σ, σ, σ]) (by rw [e1']; exact r4)
  refine ET.congr (ET.equiv_old (Equiv.sumEmpty Old Empty) (Set.mem_of_eq_of_mem ?_ r5))
    (fun k => by fin_cases k <;> rfl) (fun _ _ _ => trivial)
  funext q
  congr 1
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The box** of a connected two-mark piece `X` at marks of shore `σ`: its two new marks, of the
other shore, have the degrees `b₁ + a₁` and `a₂ + b₂`, the graph is connected, and its two new
inner vertices (the marks of `X`) have the degrees `a₁ + a₂ + d₀` and `b₁ + d₁ + b₂`. -/
theorem et_box (σ : Fin 2) (a₁ a₂ b₁ b₂ : ℕ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) {dX : Fin 2 → ℕ} {X : (Fin 2 → L ⊕ R) → K}
    (hX : X ∈ ET B κ ℓ Old ![σ, σ] dX fun _ _ => True) (n₀ : ℓ ∣ a₁ + (a₂ + dX 0))
    (n₁ : ℓ ∣ b₁ + (dX 1 + b₂)) :
    box B σ a₁ a₂ b₁ b₂ X ∈ ET B κ ℓ Old ![1 - σ, 1 - σ] ![b₁ + a₁, a₂ + b₂] (fun _ _ => True) := by
  have c0 := et_cherry (B := B) (κ := κ) (ℓ := ℓ) σ b₁ a₁ hb₁ ha₁
  have e1' : (![1 - σ, σ, σ] ∘ finRotate 3 : Fin 3 → Fin 2) = ![σ, σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  have f1 := et_rotate (a := 1) (w := ![1 - σ, σ, σ]) (by rw [e1']; exact c0)
  have f2 := et_cherryX σ a₂ b₂ ha₂ hb₂ hX
  have hs := et_joinSeam (a := 1) (b := 2) (c := 1) (u := ![1 - σ, σ, σ]) (v := ![1 - σ, σ, σ])
    (fun j => by fin_cases j <;> rfl) two_pos (by norm_num)
    (fun j => by fin_cases j; exacts [n₀, n₁]) f1 f2
  have w : boundarySeamWord (a := 1) (b := 2) (c := 1) (![1 - σ, σ, σ] : Fin 3 → Fin 2)
      ![1 - σ, σ, σ] = ![1 - σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  rw [w] at hs
  refine ET.congr (ET.equiv_old (Equiv.emptySum Empty Old) (Set.mem_of_eq_of_mem ?_ hs))
    (fun k => by fin_cases k <;> rfl) (fun _ _ _ => trivial)
  funext p
  simp only [box, boundarySeamContraction]
  refine Finset.sum_congr rfl fun z _ => ?_
  rfl

/-- **The annulus of a two-mark piece with neutral marks**: if `X` is the value of a
plane graph with two row marks whose degrees are divisible by `m + 1`, then the
annulus with bundles of `1` and `m ≥ 1` edges is the value of a plane graph with two row marks,
each of degree `m + 1`, in which every new inner vertex has a degree divisible by `m + 1`; the
graph is connected when that of `X` is (the flag `κ`). -/
theorem et_ann (m : ℕ) (hm : 0 < m) {dX : Fin 2 → ℕ} {X : (Fin 2 → L ⊕ R) → K}
    (hX : X ∈ ET B κ (m + 1) Old ![0, 0] dX fun _ _ => True) (neutral : ∀ i, m + 1 ∣ dX i) :
    ann B m X ∈ ET B κ (m + 1) Old (fun _ => 0) ![m + 1, m + 1] (fun _ _ => True) := by
  have h1 := et_box (B := B) 0 m 1 1 m hm one_pos one_pos hm hX
    (by rw [show m + (1 + dX 0) = (m + 1) + dX 0 by ring]; exact dvd_add dvd_rfl (neutral 0))
    (by rw [show 1 + (dX 1 + m) = (m + 1) + dX 1 by ring]; exact dvd_add dvd_rfl (neutral 1))
  have w1 : (![1 - 0, 1 - 0] : Fin 2 → Fin 2) = ![1, 1] := by funext i; fin_cases i <;> rfl
  rw [w1] at h1
  have h2 := et_box (B := B) 1 1 m m 1 one_pos hm hm one_pos h1
    (Dvd.intro 2 (by simp; ring)) (Dvd.intro 2 (by simp; ring))
  have w2 : (![1 - 1, 1 - 1] : Fin 2 → Fin 2) = fun _ => 0 := by
    funext i; fin_cases i <;> rfl
  rw [w2] at h2
  exact ET.congr h2 (fun k => by fin_cases k <;> simp) (fun _ _ _ => trivial)

/-! ### The annulus of a two-terminal value -/

/-- The table of the averaging annulus of a two-terminal value `t`, with bundles of `1` and `m`
edges: rows `x₁, x₂`, right vertices `z, z'`, inner row vertices `s, s'`. -/
def annTable (B : Matrix L R K) (m : ℕ) (t : Matrix L L K) : Matrix L L K :=
  Matrix.of fun x₁ x₂ => ∑ z : R, ∑ z' : R, ∑ s : L, ∑ s' : L, t s s' *
    ((B x₁ z * B x₂ z ^ m * B x₁ z' ^ m * B x₂ z') *
      (B s z ^ m * B s z' * B s' z * B s' z' ^ m))

/-- A two-terminal value is the reading of a connected two-mark piece. -/
theorem exists_piece_of_mem_sortedExactTables {h : ℕ} {t : Matrix L L K}
    (ht : t ∈ sortedExactTables B h) :
    ∃ (V : Type) (X : (Fin 2 → L ⊕ R) → K), X ∈ ET B True h V ![0, 0] (fun _ => h) (fun _ _ => True) ∧
      ∀ x y, X ![Sum.inl x, Sum.inl y] = t x y := by
  obtain ⟨V, E, _, _, G, D, conn, deg, sort, rfl⟩ := ht
  have w : (fun _ : Fin 2 => (0 : Fin 2)) = ![0, 0] := by funext i; fin_cases i <;> rfl
  refine ⟨V, typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim ![0, 0] sort),
    ⟨V, E, inferInstance, inferInstance, G, D, deg, fun _ => linked_of_graphConnected two_pos conn,
      ⟨id, Function.injective_id, fun v => Or.inr ⟨v, rfl⟩⟩, sort, rfl⟩, fun x y => ?_⟩
  rw [← w]
  rfl

/-- **The terminals of the averaging annulus.** If `t` is a two-terminal value at degree `m + 1`
(the value of a connected plane gadget with two distinct row terminals on its outer face, both of
degree exactly `m + 1`) and `m ≥ 1`, then the table of its averaging annulus is again a
two-terminal value at degree `m + 1`. -/
theorem annTable_mem_sortedExactTables (m : ℕ) (hm : 0 < m) {t : Matrix L L K}
    (ht : t ∈ sortedExactTables B (m + 1)) : annTable B m t ∈ sortedExactTables B (m + 1) := by
  obtain ⟨V₀, X, hX, read⟩ := exists_piece_of_mem_sortedExactTables ht
  obtain ⟨V, E, _, _, G, D, deg, hL, -, sort, hval⟩ :=
    et_ann (B := B) m hm hX (fun _ => dvd_rfl)
  refine ⟨V, E, inferInstance, inferInstance, G, D, (hL trivial).graphConnected,
    fun i => by fin_cases i <;> simp [deg], sort, ?_⟩
  ext x₁ x₂
  simp only [Matrix.of_apply]
  rw [← hval, ann_apply, annTable, Matrix.of_apply]
  simp only [read]

/-- **The terminals of the averaging annulus**, for graphs. Let a gadget `G` be a plane graph,
connected or not, with two distinct row terminals on its outer face, both of degree divisible by
`m + 1` (neutral at the period `m + 1`), `m ≥ 1`. Its averaging annulus, with bundles of `1` and
`m` edges, is a plane graph `G'` with two distinct row terminals on its outer face, both of degree
exactly `m + 1`; the inner vertices of `G` are inner vertices of `G'`, and every other inner vertex
of `G'` has a degree divisible by `m + 1`; `G'` is connected if `G` is; and the value of `G'` is
the annulus of the value of `G`. -/
theorem exists_annulus_graph (m : ℕ) (hm : 0 < m) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (hD : Nonempty (OrderedBoundaryDrawing G))
    (neutral : ∀ i, m + 1 ∣ G.degree (.inl i)) (sort : V → Fin 2) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (G' : MultiGraph (Fin 2 ⊕ V') E')
      (sort' : V' → Fin 2) (emb : V → V'),
      Nonempty (OrderedBoundaryDrawing G') ∧ (GraphConnected G → GraphConnected G') ∧
        (∀ i, G'.degree (.inl i) = m + 1) ∧ Function.Injective emb ∧
        (∀ v', m + 1 ∣ G'.degree (.inr v') ∨ ∃ v, emb v = v') ∧
        typedBoundaryGraphValue G' (fun _ => doubleTable B) shoreOf
            (Sum.elim (fun _ => 0) sort') =
          ann B m (typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
            (Sum.elim ![0, 0] sort)) := by
  have hX : typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim ![0, 0] sort) ∈
      ET B (GraphConnected G) (m + 1) V ![0, 0] (fun i => G.degree (.inl i)) (fun _ _ => True) :=
    ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => rfl,
      fun conn => linked_of_graphConnected two_pos conn,
      ⟨id, Function.injective_id, fun v => Or.inr ⟨v, rfl⟩⟩, sort, rfl⟩
  obtain ⟨V', E', _, _, G', D', deg, hL, ⟨emb, inj, hN⟩, sort', hval⟩ :=
    et_ann (B := B) m hm hX neutral
  exact ⟨V', E', inferInstance, inferInstance, G', sort', emb, D', fun hc => (hL hc).graphConnected,
    fun i => by fin_cases i <;> simp [deg], inj, hN, hval.symm⟩

end Generic

section Lift

open SymPlGH.Assembly SymPlGH.Hardness.Sorted

variable {l r : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- **The annulus of a two-terminal value has a two-terminal value, a nonzero multiple of the
averaging map.** Let `t` be a two-terminal value at the full period `ℓ = m + 1` of a periodic
lift, whose complex image is read on the row classes as `Y`. Then the table of its averaging
annulus is a two-terminal value at the period, and its complex image, read on the row classes,
is `annConst` (which is not zero) times the averaging map applied to `Y`. -/
theorem exists_annulus_exactTable (m : ℕ) (hm : P.period = m + 1) {t : Matrix (Fin l) (Fin l) K}
    (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    (Y : Matrix (Fin P.order) (Fin P.order) ℂ)
    (hY : ∀ s s', ι (t s s') = Y (P.rowClass s) (P.rowClass s')) :
    annTable (Matrix.of B) m t ∈ sortedExactTables (Matrix.of B) P.period ∧
      annConst ι P m ≠ 0 ∧
      ∀ x₁ x₂, ι (annTable (Matrix.of B) m t x₁ x₂) =
        annConst ι P m * Channel.phi P.core Y (P.rowClass x₁) (P.rowClass x₂) := by
  have hm1 : 0 < m := by have := P.two_le_period; omega
  rw [hm] at ht ⊢
  refine ⟨annTable_mem_sortedExactTables m hm1 ht, annConst_ne_zero ι P m, fun x₁ x₂ => ?_⟩
  obtain ⟨-, X, -, read⟩ := exists_piece_of_mem_sortedExactTables ht
  have hX : ∀ s s', ι (X ![Sum.inl s, Sum.inl s']) = Y (P.rowClass s) (P.rowClass s') :=
    fun s s' => by rw [read]; exact hY s s'
  have h := ann_read ι P m hm Y hX x₁ x₂
  rw [ann_apply] at h
  rw [← h, annTable, Matrix.of_apply]
  simp only [read]

end Lift

end SymPlGH.Paper.AnnulusTerminals
