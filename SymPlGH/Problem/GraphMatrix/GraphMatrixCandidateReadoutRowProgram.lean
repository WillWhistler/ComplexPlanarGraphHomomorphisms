module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixFirstCandidateProductReadout
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid readout row for candidate products

The public graph determines a polynomial candidate row. For each
candidate, the fixed second table is evaluated at the first exact
count witness of the original table's product. The relation hypothesis
makes this readout independent of that witness.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Compute one second-table product for every physical candidate
of the first table. -/
noncomputable def graphCandidateReadoutRowProgram
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K) :
    Program Code (List P.K) bitEncoding
      (listBitEncoding P.bitEncoding) :=
  (retainedWordRow
    (graphFirstCandidateProductReadoutProgram P M B)).comp
      ((Program.identity bitEncoding).fanout
        (graphCandidateProductsProgram P M))

/-- The readout row program reads out each candidate product of the source. -/
@[simp] theorem graphCandidateReadoutRowProgram_run
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (source : Code) :
    (graphCandidateReadoutRowProgram P M B).run source =
      ((graphCandidateProductsProgram P M).run source).map
        (fun product =>
          (graphFirstCandidateProductReadoutProgram P M B).run
            (source, product)) := by
  simp [graphCandidateReadoutRowProgram]

/-- If `B` preserves the entry product relations of `M`, the candidate readout row is the product
    relation readout of each candidate product. -/
theorem graphCandidateReadoutRowProgram_correct
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (hrelation : PreservesEntryProductRelations M B)
    (source : Code) :
    (graphCandidateReadoutRowProgram P M B).run source =
      ((graphCandidateProductsProgram P M).run source).map
        (productRelationReadout M B) := by
  rw [graphCandidateReadoutRowProgram_run]
  apply List.map_congr_left
  intro product hproduct
  exact graphFirstCandidateProductReadoutProgram_correct
    P M B hrelation source product hproduct

end SymPlGH.Problem.GraphMatrix
