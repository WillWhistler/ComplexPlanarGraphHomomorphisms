module

public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeMomentComparison
public import SymPlGH.Problem.SplitInsertionParityProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedSingleResidueEdgeScale
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct

/-!
# Costed degree-selected class moment factor

The original edge frames pay for the edge scalar power. Each vertex
pays for one lookup at its actual degree residue, followed by one
factor in the field product for its shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Bridge SymPlGH.Complexity.Structured

variable {field : ExactFieldPresentation} {l r c d : ℕ}
variable (D : TwinPhaseCompletionData field l r c d)

/-- The fixed period for a degree-only lookup. -/
def residueTable : ShoreInsertionTable 0 where
  period := D.period
  period_pos := D.period_pos
  active := fun _ => true
  insertion := fun _ => Fin.elim0

/-- Compute the exact edge and vertex scalar in the challenge's value
encoding. The vertex tables are fixed with the presentation. -/
def degreeResidueFactorProgram (edgeScale : field.K)
    (leftScale rightScale : Fin D.period → field.K) :
    Program PlaneInput field.K publicInputBits (valueBitEncoding field.toValueCodecPresentation) :=
  let P := field.toValueCodecPresentation
  let edgePower := (graphEdgeScalarPowerProgram field edgeScale).comp
    PlaneInput.publicToNumericProgram
  let scales := splitResidueValuesProgram D.residueTable D.residueTable
    (valueBitEncoding P) leftScale rightScale
  let product := bitizedFieldListProductProgram P
  let multiply := bitizedFieldMultiplicationProgram P
  let shoreFactor := multiply.comp ((product.parallel product).comp scales)
  multiply.comp (edgePower.fanout shoreFactor)

/-- The factor program computes the degree residue factor. -/
@[simp] theorem degreeResidueFactorProgram_run (edgeScale : field.K)
    (leftScale rightScale : Fin D.period → field.K) (input : PlaneInput) :
    (D.degreeResidueFactorProgram edgeScale leftScale rightScale).run input =
      D.degreeResidueFactor edgeScale leftScale rightScale input := by
  let P := field.toValueCodecPresentation
  let table := D.residueTable
  let base : P.K := edgeScale
  let left : Fin table.period → P.K := leftScale
  let right : Fin table.period → P.K := rightScale
  let rows := (splitResidueValuesProgram table table (valueBitEncoding P) left right).run input
  let edge : P.K := (graphEdgeScalarPowerProgram field edgeScale).run input.val
  let target : P.K := D.degreeResidueFactor edgeScale leftScale rightScale input
  change edge * ((bitizedFieldListProductProgram P).run rows.1 *
    (bitizedFieldListProductProgram P).run rows.2) = target
  have hEdge : edge = base ^ input.val.edges.length :=
    graphEdgeScalarPowerProgram_run field edgeScale input.val
  have hRows : rows =
      (List.ofFn fun v => left (table.residue (input.val.leftDegree v)),
       List.ofFn fun v => right (table.residue (input.val.rightDegree v))) :=
    splitResidueValuesProgram_run table table (valueBitEncoding P) left right input
  rw [hEdge, hRows]
  simp only [bitizedFieldListProductProgram_run, List.prod_ofFn]
  rfl

end SymPlGH.TwoSorted.TwinPhaseCompletionData
