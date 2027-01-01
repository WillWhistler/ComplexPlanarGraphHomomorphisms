module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedChargeBalance
public import SymPlGH.Reduction.ExactProgram

/-!
# Two isolated centers for charge-zero completed inputs

Append one vertex of residue zero on each shore. The original edge
occurrences and original mark rows retain their positions. Summing the
new marks over all twin classes counts all original colours on each shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped BigOperators

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

def centerPlaneInput : PlaneInput := by
  let g : GraphCode := ⟨1, 1, []⟩
  have valid : g.Valid := fun e => Fin.elim0 e
  let : IsEmpty (Fin g.edges.length) := by dsimp [g]; infer_instance
  exact ⟨g, valid, fromPlanarHomGraph_isPlane
    (PlanarHom.MultiGraph.planar_of_isEmpty_edges (toPlanarHomGraph (g.toGraph valid)))⟩

/-- The fixed completed input with one isolated site on each shore. -/
def isolatedCenterInput : D.CompletedInput := D.degreeInput centerPlaneInput

/-- The isolated centre input is one left and one right vertex with no edges. -/
@[simp] theorem isolatedCenterInput_graph : D.isolatedCenterInput.val.graph.val = ⟨1, 1, []⟩ := rfl

/-- The isolated left centre has residue zero. -/
@[simp] theorem isolatedCenterInput_leftResidue (v : Fin 1) :
    (D.leftResidue D.isolatedCenterInput v).val = 0 := by
  change 0 % D.period = 0
  exact Nat.zero_mod _

/-- The isolated right centre has residue zero. -/
@[simp] theorem isolatedCenterInput_rightResidue (v : Fin 1) :
    (D.rightResidue D.isolatedCenterInput v).val = 0 := by
  change 0 % D.period = 0
  exact Nat.zero_mod _

/-- Each isolated centre carries the zero mark. -/
@[simp] theorem isolatedCenterInput_marks :
    D.isolatedCenterInput.val.publicRecord.2 = ([[0]], [[0]]) := by
  rw [D.completed_publicRecord]
  change (List.ofFn (fun v : Fin 1 => [(D.leftResidue D.isolatedCenterInput v).val]),
    List.ofFn (fun v : Fin 1 => [(D.rightResidue D.isolatedCenterInput v).val])) = _
  simp

/-- The isolated centre input has charge zero. -/
@[simp] theorem charge_isolatedCenterInput : D.charge D.isolatedCenterInput = 0 := by
  change ((∑ v : Fin 1, ((D.leftResidue D.isolatedCenterInput v).val : ZMod D.period)) -
    ∑ v : Fin 1, ((D.rightResidue D.isolatedCenterInput v).val : ZMod D.period)) = 0
  simp only [isolatedCenterInput_leftResidue, isolatedCenterInput_rightResidue, Nat.cast_zero,
    Finset.sum_const_zero, sub_self]

/-- Append the two centers without adding any ordinary edges. -/
def padIsolatedCenters (input : D.ChargeZeroInput) : D.ChargeZeroInput :=
  ⟨D.disjointUnion input.val D.isolatedCenterInput, by
    rw [D.charge_disjointUnion, input.property, D.charge_isolatedCenterInput, add_zero]⟩

/-- Padding adds one isolated left and one isolated right vertex and keeps the edges. -/
theorem padIsolatedCenters_graph (input : D.ChargeZeroInput) :
    (D.padIsolatedCenters input).val.val.graph.val =
      ⟨input.val.val.graph.val.leftVertices + 1, input.val.val.graph.val.rightVertices + 1,
        input.val.val.graph.val.edges⟩ := by
  change input.val.val.graph.val.disjointUnion ⟨1, 1, []⟩ = _
  simp only [GraphCode.disjointUnion, List.map_nil, List.append_nil]

/-- The new vertex on the left has the original left shore size as its index. -/
def leftPaddingCenter (input : D.ChargeZeroInput) :
    Fin (D.padIsolatedCenters input).val.val.graph.val.leftVertices :=
  Fin.natAdd input.val.val.graph.val.leftVertices (0 : Fin 1)

/-- The new vertex on the right has the original right shore size as its index. -/
def rightPaddingCenter (input : D.ChargeZeroInput) :
    Fin (D.padIsolatedCenters input).val.val.graph.val.rightVertices :=
  Fin.natAdd input.val.val.graph.val.rightVertices (0 : Fin 1)

/-- The left padding centre is the new last left vertex. -/
@[simp] theorem leftPaddingCenter_val (input : D.ChargeZeroInput) :
    (D.leftPaddingCenter input).val = input.val.val.graph.val.leftVertices := rfl

/-- The right padding centre is the new last right vertex. -/
@[simp] theorem rightPaddingCenter_val (input : D.ChargeZeroInput) :
    (D.rightPaddingCenter input).val = input.val.val.graph.val.rightVertices := rfl

/-- The standard-TM2 fixed-record writer retains the charge certificate. -/
def padIsolatedCentersProgram :
    Program D.ChargeZeroInput D.ChargeZeroInput D.chargeZeroBits D.chargeZeroBits := by
  let program := (D.disjointUnionFixedRightProgram D.isolatedCenterInput).restrictInput
    (predicate := fun input => D.charge input = 0)
  let certified := program.certifyOutput (predicate := fun completed => D.charge completed = 0)
    (fun input => (D.padIsolatedCenters input).property)
  exact certified.transport D.padIsolatedCenters (fun input => Subtype.ext rfl)

/-- Running `D.padIsolatedCentersProgram` on `input` returns `D.padIsolatedCenters input`. -/
@[simp] theorem padIsolatedCentersProgram_run (input : D.ChargeZeroInput) :
    D.padIsolatedCentersProgram.run input = D.padIsolatedCenters input := rfl

end SymPlGH.TwoSorted.TwinPhaseCompletionData
