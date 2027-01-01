module

public import SymPlGH.Problem.ClosedBoundaryPairDrawing
public import SymPlGH.Problem.Twin.TwinSplitExpandedGraph
public import SymPlGH.Core.Finite.FiniteUnitGramRays

/-!
# Closed values of ordered graph pairings

The closed graph uses one shared assignment on the boundary and
independent private assignments. Physical conjugate labels give the
ordinary Hermitian pairing, which has finitely many rays when all
closed values belong to a finitely generated multiplicative group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.TwoTerminal SymPlGH
open scoped Classical

/-- Read a labelled drawing with the ordinary closed graph sum. -/
def labelledPlaneGraphValue {V E C K : Type} [Fintype V] [Fintype E] [Fintype C]
    [CommSemiring K] (G : MultiGraph V E) (A : E → Matrix C C K) : K :=
  @SymPlGH.GHStatement.labelledMultigraphValue V E K C _ _ _ (Classical.decEq V) _
    ⟨G.src,G.dst⟩ (fun e x y => A e x y)

variable {n : ℕ} {V W E F C K : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
  [Fintype C] [CommSemiring K]

/-- The scalar of the closed graph is the pairing of the actual
tensors with matching boundary order. -/
theorem closedBoundaryPairGraph_value (G : MultiGraph (Fin n ⊕ V) E)
    (H : MultiGraph (Fin n ⊕ W) F) (A : E → Matrix C C K) (B : F → Matrix C C K) :
    labelledPlaneGraphValue (closedBoundaryPairGraph G H) (Sum.elim A B) =
      ∑ x : Fin n → C, boundaryGraphValue G A (fun _ => 1) x *
        boundaryGraphValue H B (fun _ => 1) x := by
  let _ : DecidableEq (V ⊕ W) := Classical.decEq _
  have coloursLeft (x : Fin n → C) (f : V → C) (g : W → C) (v : Fin n ⊕ V) :
      Sum.elim x (Sum.elim f g) (boundaryPairLeft v) = Sum.elim x f v := by
    rcases v with i | v <;> rfl
  have coloursRight (x : Fin n → C) (f : V → C) (g : W → C) (v : Fin n ⊕ W) :
      Sum.elim x (Sum.elim f g) (boundaryPairRight v) = Sum.elim x g v := by
    rcases v with i | v <;> rfl
  let term (f : Fin n ⊕ (V ⊕ W) → C) : K :=
    ∏ e : E ⊕ F, (Sum.elim A B e)
      (f ((closedBoundaryPairGraph G H).src e)) (f ((closedBoundaryPairGraph G H).dst e))
  let _ : DecidableEq (Fin n ⊕ (V ⊕ W)) := Classical.decEq _
  change (∑ f, term f) = _
  calc
    _ = ∑ x : Fin n → C, ∑ f : V ⊕ W → C, term (Sum.elim x f) := by
      apply (sum_colorings_sum term).trans
      apply Finset.sum_congr (by ext x; simp)
      intro x _
      rfl
    _ = _ := by
      simp only [term,closedBoundaryPairGraph,sum_colorings_sum,Sum.elim_inl,Sum.elim_inr,
        Fintype.prod_sum_type,Function.comp_apply,coloursLeft,coloursRight,boundaryGraphValue,
        Finset.prod_const_one,one_mul,Finset.sum_mul_sum]

omit [Fintype W] [Fintype F] in
/-- Applying a ring homomorphism to every edge matrix applies it to the boundary graph value. -/
theorem boundaryGraphValue_map_labels (G : MultiGraph (Fin n ⊕ V) E)
    (A : E → Matrix C C K) (map : K →+* K) (x : Fin n → C) :
    boundaryGraphValue G (fun e => (A e).map map) (fun _ => 1) x =
      map (boundaryGraphValue G A (fun _ => 1) x) := by
  simp only [boundaryGraphValue,Finset.prod_const_one,one_mul,map_sum,map_prod,Matrix.map_apply]

section Field

variable {L : Type} [Field L] [NumberField L]

/-- Raw ordered graph values over a fixed occurrence palette. -/
def orderedBoundaryGraphValues (tables : Set (Matrix C C L)) (n : ℕ) :
    Set ((Fin n → C) → L) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧
    ∃ A : E → Matrix C C L, (∀ e, A e ∈ tables) ∧ f = boundaryGraphValue G A (fun _ => 1)}

/-- A closed-value group controls finite raw type at every ordered
boundary of a conjugation-closed graph palette. -/
theorem finite_orderedBoundaryGraphRays_of_closedGroup
    (tables : Set (Matrix C C L))
    (embed : L →+* ℂ) (conjugate : L →+* L)
    (compatible : ∀ x, embed (conjugate x) = star (embed x))
    (labels : ∀ B ∈ tables, B.map conjugate ∈ tables)
    (group : Subgroup Lˣ) (fg : group.FG)
    (closed : ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph V E), G.Planar →
      ∀ W : E → Matrix C C L, (∀ e, W e ∈ tables) →
        labelledPlaneGraphValue G W ∈ unitValuesWithZero group)
    (n : ℕ) :
    (projectiveRay L '' orderedBoundaryGraphValues tables n).Finite := by
  apply finite_projectiveRays_of_coordinateUnitGram embed conjugate compatible group fg
  rintro a ⟨V,E,_,_,G,⟨D⟩,A,memA,rfl⟩ b
    ⟨W,F,_,_,H,⟨R⟩,B,memB,rfl⟩
  let adjoint := fun e => (A e).map conjugate
  have memAdjoint (e : E) : adjoint e ∈ tables := labels (A e) (memA e)
  have evaluated := closed _ _ (closedBoundaryPairGraph H G) (R.closedBoundaryPair_planar D)
    (Sum.elim B adjoint) (Sum.rec memB memAdjoint)
  rw [closedBoundaryPairGraph_value H G B adjoint] at evaluated
  simpa only [adjoint,boundaryGraphValue_map_labels,mul_comm] using evaluated

end Field
end SymPlGH
