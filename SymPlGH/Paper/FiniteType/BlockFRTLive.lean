module

public import SymPlGH.FiniteType.ClosedComponents
public import PlanarHom.FisherTrianglePermutation

/-!
# Vertex-weighted boundary values after deletion of closed components

A boundary value with one weight per private vertex changes by one
constant factor, possibly zero, when the closed components are deleted
(Theorem 7.1). On a graph in which every vertex reaches a
mark, a vertex property that the marks have and that every edge carries
across holds at every vertex. Reversing a selected set of edges keeps
an ordered boundary drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FiniteType

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Algorithm.Pfaffian
open scoped BigOperators Classical

section Weighted

variable {n : ℕ} {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]

/-- The boundary value with the vertex weight `w v` at each private
vertex `v`: the sum over colourings of the private vertices of the
vertex weights times the edge entries. -/
def vertexWeightedBoundaryValue (G : MultiGraph (Fin n ⊕ V) E) (A : E → Matrix C C K)
    (w : V → C → K) (x : Fin n → C) : K :=
  ∑ c : V → C, (∏ v, w v (c v)) *
    ∏ e, A e (Sum.elim x c (G.src e)) (Sum.elim x c (G.dst e))

/-- **Deletion of closed components, with vertex weights**: the value
changes by one factor, the weighted value of the closed components,
which may be zero. -/
theorem vertexWeightedBoundaryValue_live (G : MultiGraph (Fin n ⊕ V) E)
    (A : E → Matrix C C K) (w : V → C → K) :
    ∃ s : K, ∀ x : Fin n → C, vertexWeightedBoundaryValue G A w x =
      s * vertexWeightedBoundaryValue (liveGraph G) (fun e => A e.1) (fun v => w v.1) x := by
  let p : V → Prop := fun v => Reach G (.inr v)
  let comb : (LiveVertex G → C) → ({v // ¬ p v} → C) → V → C := fun c1 c2 =>
    (Equiv.piEquivPiSubtypeProd p (fun _ => C)).symm (c1, c2)
  have comb_live (c1 c2) (v : V) (hv : p v) : comb c1 c2 v = c1 ⟨v, hv⟩ := by
    simp [comb, Equiv.piEquivPiSubtypeProd, hv]
  have comb_dead (c1 c2) (v : V) (hv : ¬ p v) : comb c1 c2 v = c2 ⟨v, hv⟩ := by
    simp [comb, Equiv.piEquivPiSubtypeProd, hv]
  -- the factor of the closed components
  let P2 : (Fin n → C) → (LiveVertex G → C) → ({v // ¬ p v} → C) → K := fun x c1 c2 =>
    (∏ v : {v // ¬ p v}, w v.1 (c2 v)) *
      ∏ e : {e // ¬ Reach G (G.src e)}, A e.1 (Sum.elim x (comb c1 c2) (G.src e.1))
        (Sum.elim x (comb c1 c2) (G.dst e.1))
  have P2_const : ∀ x x' c1 c1' c2, P2 x c1 c2 = P2 x' c1' c2 := by
    intro x x' c1 c1' c2
    refine congrArg ((∏ v : {v // ¬ p v}, w v.1 (c2 v)) * ·) (Finset.prod_congr rfl fun e _ => ?_)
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
    unfold vertexWeightedBoundaryValue
    have : IsEmpty (V → C) := ⟨fun col => hC.false fun v => col v.1⟩
    simp
  obtain ⟨c0⟩ := not_isEmpty_iff.mp hC
  refine ⟨∑ c2, P2 x0 c0 c2, fun x => ?_⟩
  have split : ∀ c1 c2, (∏ v, w v (comb c1 c2 v)) * ∏ e, A e (Sum.elim x (comb c1 c2) (G.src e))
      (Sum.elim x (comb c1 c2) (G.dst e)) =
      ((∏ v : LiveVertex G, w v.1 (c1 v)) *
        ∏ e : LiveEdge G, A e.1 (Sum.elim x c1 ((liveGraph G).src e))
          (Sum.elim x c1 ((liveGraph G).dst e))) * P2 x c1 c2 := by
    intro c1 c2
    have hw : ∏ v, w v (comb c1 c2 v) =
        (∏ v : LiveVertex G, w v.1 (c1 v)) * ∏ v : {v // ¬ p v}, w v.1 (c2 v) := by
      refine (Fintype.prod_subtype_mul_prod_subtype p (fun v => w v (comb c1 c2 v))).symm.trans ?_
      congr 1
      · exact Finset.prod_congr rfl fun v _ => by rw [comb_live _ _ v.1 v.2]
      · exact Finset.prod_congr rfl fun v _ => by rw [comb_dead _ _ v.1 v.2]
    have he : ∏ e, A e (Sum.elim x (comb c1 c2) (G.src e)) (Sum.elim x (comb c1 c2) (G.dst e)) =
        (∏ e : LiveEdge G, A e.1 (Sum.elim x c1 ((liveGraph G).src e))
          (Sum.elim x c1 ((liveGraph G).dst e))) *
        ∏ e : {e // ¬ Reach G (G.src e)}, A e.1 (Sum.elim x (comb c1 c2) (G.src e.1))
          (Sum.elim x (comb c1 c2) (G.dst e.1)) := by
      rw [← live_eq x c1 c2]
      exact (Fintype.prod_subtype_mul_prod_subtype (fun e => Reach G (G.src e)) _).symm
    rw [hw, he]
    simp only [P2]
    ring
  unfold vertexWeightedBoundaryValue
  rw [← (Equiv.piEquivPiSubtypeProd p (fun _ => C)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr (by convert rfl) fun c1 _ => ?_
  change ∑ c2, (∏ v, w v (comb c1 c2 v)) * ∏ e, A e (Sum.elim x (comb c1 c2) (G.src e))
    (Sum.elim x (comb c1 c2) (G.dst e)) = _
  simp only [split, ← Finset.mul_sum]
  rw [mul_comm]
  congr 1
  simp only [P2_const x x0 c1 c0]

end Weighted

section Rooted

variable {n : ℕ} {V E : Type}

/-- On a graph in which every vertex reaches a mark, a vertex property
that holds at the marks and is carried across every edge holds at
every vertex. -/
theorem holds_of_rooted (G : MultiGraph (Fin n ⊕ V) E)
    (hroot : ∀ u, ∃ i, Relation.EqvGen (EndpointStep G.src G.dst) (.inl i) u)
    (Q : Fin n ⊕ V → Prop) (hmark : ∀ i, Q (.inl i)) (hedge : ∀ e, (Q (G.src e) ↔ Q (G.dst e)))
    (u : Fin n ⊕ V) : Q u := by
  have key : ∀ a b, Relation.EqvGen (EndpointStep G.src G.dst) a b → (Q a ↔ Q b) := by
    intro a b h
    induction h with
    | rel a b hab =>
      obtain ⟨e, rfl, rfl⟩ := hab
      exact hedge e
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨i, hi⟩ := hroot u
  exact (key _ _ hi).mp (hmark i)

end Rooted

section Reorient

variable {n : ℕ} {V E : Type}

/-- The graph with the selected edges traversed in the opposite direction. -/
def reorientBoundaryEdges (G : MultiGraph (Fin n ⊕ V) E) (flip : E → Bool) :
    MultiGraph (Fin n ⊕ V) E where
  src e := if flip e then G.dst e else G.src e
  dst e := if flip e then G.src e else G.dst e

/-- Reversing the selected edge curves keeps an ordered boundary drawing. -/
def orderedBoundaryDrawingReorient {G : MultiGraph (Fin n ⊕ V) E} (D : OrderedBoundaryDrawing G)
    (flip : E → Bool) : OrderedBoundaryDrawing (reorientBoundaryEdges G flip) where
  drawing := D.drawing.reorient flip (fun _ => rfl) (fun _ => rfl)
  boundaryAxis := D.boundaryAxis
  boundaryOrder := D.boundaryOrder
  privateVertices := D.privateVertices
  privateCurves := fun e t ht =>
    D.privateCurves e _ (MultiGraph.PlaneDrawing.orientedTime_inside (flip e) t ht)

end Reorient

end SymPlGH.Paper.FiniteType
