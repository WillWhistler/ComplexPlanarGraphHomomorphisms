module

public import SymPlGH.FiniteType.Neutral

/-!
# Deleting closed components of an ordered boundary graph

Lemma 7.5: closed components are deleted, accounting for
scalar factors. A vertex is *live* when it is joined to a mark by a
chain of edge occurrences. The live vertices and the edges at them form
an ordered boundary graph with the restricted drawing; its value differs
from the original value by the constant factor of the closed
components (possibly zero), and every live vertex reaches a mark.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Algorithm.Pfaffian
open scoped BigOperators Classical

section Maps

/-- Chains of edge occurrences map along graph homomorphisms. -/
theorem eqvGen_map {V W E F : Type} (G : MultiGraph V E) (H : MultiGraph W F) (f : V → W)
    (g : E → F) (hs : ∀ e, H.src (g e) = f (G.src e)) (hd : ∀ e, H.dst (g e) = f (G.dst e))
    {u v : V} (h : Relation.EqvGen (EndpointStep G.src G.dst) u v) :
    Relation.EqvGen (EndpointStep H.src H.dst) (f u) (f v) := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, rfl, rfl⟩ := hab
    exact Relation.EqvGen.rel _ _ ⟨g e, hs e, hd e⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- The incidence degree as a sum over edge occurrences. -/
theorem degree_eq_sum {V E : Type} [Fintype E] (G : MultiGraph V E) (v : V) :
    G.degree v = ∑ e, ((if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)) := by
  unfold MultiGraph.degree
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]

end Maps

section Live

variable {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E)

/-- A vertex joined to some mark by a chain of edge occurrences. -/
def Reach (u : Fin n ⊕ V) : Prop :=
  ∃ i, Relation.EqvGen (EndpointStep G.src G.dst) (.inl i) u

/-- Live private vertices. -/
abbrev LiveVertex := {v : V // Reach G (.inr v)}

/-- Live edge occurrences. -/
abbrev LiveEdge := {e : E // Reach G (G.src e)}

variable {G}

/-- Reachability from the boundary is preserved along endpoint steps. -/
theorem Reach.of_eqvGen {u u' : Fin n ⊕ V} (hu : Reach G u)
    (h : Relation.EqvGen (EndpointStep G.src G.dst) u u') : Reach G u' := by
  obtain ⟨i, hi⟩ := hu
  exact ⟨i, hi.trans _ _ _ h⟩

/-- If the source of an edge is reachable from the boundary, so is its target. -/
theorem reach_dst (e : E) (h : Reach G (G.src e)) : Reach G (G.dst e) :=
  h.of_eqvGen (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩)

variable (G)

/-- The live copy of a reachable vertex. -/
def liveVertex : (u : Fin n ⊕ V) → Reach G u → Fin n ⊕ LiveVertex G
  | .inl i, _ => .inl i
  | .inr v, h => .inr ⟨v, h⟩

/-- Embedding a live vertex recovers it. -/
theorem embed_liveVertex (u : Fin n ⊕ V) (h : Reach G u) :
    Sum.map id Subtype.val (liveVertex G u h) = u := by
  cases u <;> rfl

/-- The graph after deletion of all closed components. -/
def liveGraph : MultiGraph (Fin n ⊕ LiveVertex G) (LiveEdge G) where
  src e := liveVertex G (G.src e.1) e.2
  dst e := liveVertex G (G.dst e.1) (reach_dst e.1 e.2)

/-- The restricted ordered drawing. -/
def OrderedBoundaryDrawing.live (D : OrderedBoundaryDrawing G) :
    OrderedBoundaryDrawing (liveGraph G) where
  drawing :=
    { point := fun u => D.drawing.point (Sum.map id Subtype.val u)
      point_injective := fun u v h =>
        (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩)
          (D.drawing.point_injective h)
      curve := fun e => D.drawing.curve e.1
      curve_zero := fun e => by
        rw [D.drawing.curve_zero]
        exact congrArg D.drawing.point (embed_liveVertex G _ _).symm
      curve_one := fun e => by
        rw [D.drawing.curve_one]
        exact congrArg D.drawing.point (embed_liveVertex G _ _).symm
      interior_injective := fun e f s t hs ht h => by
        obtain ⟨h1, h2⟩ := D.drawing.interior_injective _ _ s t hs ht h
        exact ⟨Subtype.ext h1, h2⟩
      interior_avoids := fun e t ht v => D.drawing.interior_avoids _ t ht _ }
  boundaryAxis := fun i => D.boundaryAxis i
  boundaryOrder := D.boundaryOrder
  privateVertices := fun v => D.privateVertices v.1
  privateCurves := fun e t ht => D.privateCurves e.1 t ht

/-- Chains through reachable vertices survive the deletion. -/
theorem eqvGen_live {u u' : Fin n ⊕ V} (h : Relation.EqvGen (EndpointStep G.src G.dst) u u') :
    ∀ (hu : Reach G u) (hu' : Reach G u'),
      Relation.EqvGen (EndpointStep (liveGraph G).src (liveGraph G).dst)
        (liveVertex G u hu) (liveVertex G u' hu') := by
  induction h with
  | rel a b hab =>
    intro ha hb
    obtain ⟨e, he1, he2⟩ := hab
    subst he1 he2
    exact Relation.EqvGen.rel _ _ ⟨⟨e, ha⟩, rfl, rfl⟩
  | refl a => intro _ _; exact Relation.EqvGen.refl _
  | symm a b _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
  | trans a b c hab _ ih1 ih2 =>
    intro ha hc
    have hb := ha.of_eqvGen hab
    exact Relation.EqvGen.trans _ _ _ (ih1 ha hb) (ih2 hb hc)

/-- After deletion every vertex reaches a mark. -/
theorem live_rooted (u : Fin n ⊕ LiveVertex G) :
    ∃ i, Relation.EqvGen (EndpointStep (liveGraph G).src (liveGraph G).dst) (.inl i) u := by
  rcases u with i | ⟨v, hv⟩
  · exact ⟨i, Relation.EqvGen.refl _⟩
  · obtain ⟨i, hi⟩ := hv
    exact ⟨i, eqvGen_live G hi ⟨i, Relation.EqvGen.refl _⟩ ⟨i, hi⟩⟩

variable {C K : Type} [Fintype C] [CommSemiring K] [Fintype V] [Fintype E]

/-- **Deletion of closed components**: the value changes by one factor,
the value of the closed components, which may be zero. -/
theorem boundaryGraphValue_live (A : E → Matrix C C K) :
    ∃ s : K, ∀ x : Fin n → C, boundaryGraphValue G A (fun _ => 1) x =
      s * boundaryGraphValue (liveGraph G) (fun e => A e.1) (fun _ => 1) x := by
  let p : V → Prop := fun v => Reach G (.inr v)
  let comb : (LiveVertex G → C) → ({v // ¬ p v} → C) → V → C := fun c1 c2 =>
    (Equiv.piEquivPiSubtypeProd p (fun _ => C)).symm (c1, c2)
  have comb_live (c1 c2) (v : V) (hv : p v) : comb c1 c2 v = c1 ⟨v, hv⟩ := by
    simp [comb, Equiv.piEquivPiSubtypeProd, hv]
  have comb_dead (c1 c2) (v : V) (hv : ¬ p v) : comb c1 c2 v = c2 ⟨v, hv⟩ := by
    simp [comb, Equiv.piEquivPiSubtypeProd, hv]
  -- the factor of the closed components
  let P2 : (Fin n → C) → (LiveVertex G → C) → ({v // ¬ p v} → C) → K := fun x c1 c2 =>
    ∏ e : {e // ¬ Reach G (G.src e)}, A e.1 (Sum.elim x (comb c1 c2) (G.src e.1))
      (Sum.elim x (comb c1 c2) (G.dst e.1))
  have P2_const : ∀ x x' c1 c1' c2, P2 x c1 c2 = P2 x' c1' c2 := by
    intro x x' c1 c1' c2
    refine Finset.prod_congr rfl fun e _ => ?_
    have hd : ¬ Reach G (G.dst e.1) := fun h =>
      e.2 (h.of_eqvGen (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e.1, rfl, rfl⟩)))
    have key : ∀ u, ¬ Reach G u → Sum.elim x (comb c1 c2) u = Sum.elim x' (comb c1' c2) u := by
      rintro (i | v) hu
      · exact absurd ⟨i, Relation.EqvGen.refl _⟩ hu
      · simp only [Sum.elim_inr]
        rw [comb_dead _ _ v hu, comb_dead _ _ v hu]
    rw [key _ e.2, key _ hd]
  -- the live factor
  have live_eq : ∀ x c1 c2, ∏ e : LiveEdge G, A e.1 (Sum.elim x (comb c1 c2) (G.src e.1))
      (Sum.elim x (comb c1 c2) (G.dst e.1)) =
      ∏ e : LiveEdge G, A e.1 (Sum.elim x c1 ((liveGraph G).src e))
        (Sum.elim x c1 ((liveGraph G).dst e)) := by
    intro x c1 c2
    refine Finset.prod_congr rfl fun e _ => ?_
    have key : ∀ (u : Fin n ⊕ V) (hu : Reach G u),
        Sum.elim x (comb c1 c2) u = Sum.elim x c1 (liveVertex G u hu) := by
      rintro (i | v) hu
      · rfl
      · simp only [Sum.elim_inr, liveVertex]
        exact comb_live _ _ v hu
    rw [key _ e.2, key _ (reach_dst e.1 e.2)]
    rfl
  by_cases hx : IsEmpty (Fin n → C)
  · exact ⟨0, fun x => (hx.false x).elim⟩
  obtain ⟨x0⟩ := not_isEmpty_iff.mp hx
  by_cases hC : IsEmpty (LiveVertex G → C)
  · refine ⟨0, fun x => ?_⟩
    rw [zero_mul]
    unfold boundaryGraphValue
    have : IsEmpty (V → C) := ⟨fun col => hC.false fun v => col v.1⟩
    simp
  obtain ⟨c0⟩ := not_isEmpty_iff.mp hC
  refine ⟨∑ c2, P2 x0 c0 c2, fun x => ?_⟩
  have split : ∀ c1 c2, ∏ e, A e (Sum.elim x (comb c1 c2) (G.src e))
      (Sum.elim x (comb c1 c2) (G.dst e)) =
      (∏ e : LiveEdge G, A e.1 (Sum.elim x c1 ((liveGraph G).src e))
        (Sum.elim x c1 ((liveGraph G).dst e))) * P2 x c1 c2 := by
    intro c1 c2
    rw [← live_eq x c1 c2]
    exact (Fintype.prod_subtype_mul_prod_subtype (fun e => Reach G (G.src e)) _).symm
  unfold boundaryGraphValue
  simp only [Finset.prod_const_one, one_mul]
  rw [← (Equiv.piEquivPiSubtypeProd p (fun _ => C)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr (by convert rfl) fun c1 _ => ?_
  change ∑ c2, ∏ e, A e (Sum.elim x (comb c1 c2) (G.src e)) (Sum.elim x (comb c1 c2) (G.dst e)) = _
  simp only [split, ← Finset.mul_sum]
  rw [mul_comm]
  congr 1
  simp only [P2_const x x0 c1 c0]
