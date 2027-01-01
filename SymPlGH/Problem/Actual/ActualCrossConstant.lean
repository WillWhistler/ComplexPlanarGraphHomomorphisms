module

public import SymPlGH.Problem.Actual.ActualCrossTorus
public import SymPlGH.Problem.Source.SourceSchurCapGramWitness
public import PlanarHom.PlanarFaces

/-!
# A scalar from an isolated typed vertex

Two distinct exposed terminals and one isolated private vertex
give a constant actual cross table, equal to the size of the
private vertex's shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.TypedGadgetAppend PlanarHom.PrescribedDomains
open SymPlGH.TypedPendant SymPlGH
open scoped Classical

def edgelessBinaryGraph : TwoTerminal (Fin 1) (Fin 0) :=
  ⟨Fin.elim0, Fin.elim0⟩

theorem edgelessBinaryGraph_planar : TwoTerminal.PlanarEdgeGadget edgelessBinaryGraph := by
  let index := Fintype.equivFin (Bool ⊕ Fin 1)
  let draw : MultiGraph.PlaneDrawing edgelessBinaryGraph :=
    { point := fun v => ((index v).val, 0)
      point_injective := by
        intro x y eq
        apply index.injective
        apply Fin.ext
        have h : ((index x).val : ℝ) = ((index y).val : ℝ) := congrArg Prod.fst eq
        exact Nat.cast_inj.mp h
      curve := Fin.elim0
      curve_zero := fun e => e.elim0
      curve_one := fun e => e.elim0
      interior_injective := fun e => e.elim0
      interior_avoids := fun e => e.elim0 }
  refine ⟨draw, draw.outerCofacial_of_upperHalfPlane ?_ _ _ rfl rfl⟩
  intro point member
  rcases member with ⟨v, rfl⟩ | edges
  · exact le_rfl
  · simp only [Set.mem_iUnion] at edges
    obtain ⟨e, _⟩ := edges
    exact Fin.elim0 e

/-- The gadget with one isolated private vertex on a shore and no edges. -/
def isolatedCrossScalar (s t shore : Fin 2) : ActualBipartiteBinary s t where
  privateVertices := 1
  edges := 0
  graph := edgelessBinaryGraph
  privateTag := fun _ => shore
  plane := edgelessBinaryGraph_planar
  cross := fun e => e.elim0

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- The actual binary value of an isolated cross is, at every entry, the number of colours of its
    shore's cross domain. -/
theorem actualBinaryValue_isolatedCrossScalar (s t shore : Fin 2) (i j : Fin (l+r)) :
    D.actualBinaryValue (isolatedCrossScalar s t shore) i j =
      (Fintype.card (crossDomains l r shore) : F.K) := by
  let f (η : Fin 1 → Fin (l+r)) : F.K := indicator (crossDomains l r shore) (η 0)
  have sumForm : D.actualBinaryValue (isolatedCrossScalar s t shore) i j = ∑ η, f η := by
    simp only [actualBinaryValue,nativeBinaryValue,coloredDomainInteraction,
      isolatedCrossScalar, Finset.prod_of_isEmpty, mul_one, f]
    exact Finset.sum_congr rfl (fun _ _ => Fin.prod_univ_one _)
  rw [sumForm]
  let e := Equiv.funUnique (Fin 1) (Fin (l+r))
  have reindex := e.symm.sum_comp f
  rw [← reindex]
  change (∑ z : Fin (l+r), indicator (crossDomains l r shore) z) = _
  calc
    _ = ∑ z : Fin (l+r), indicator (crossDomains l r shore) z * (1 : F.K) := by simp only [mul_one]
    _ = ∑ _ : crossDomains l r shore, (1 : F.K) := sum_indicator_domain _ _
    _ = _ := by simp

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
