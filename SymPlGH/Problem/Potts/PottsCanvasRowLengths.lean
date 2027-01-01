module

public import SymPlGH.Problem.Potts.PottsCanvasAnswerSlicing
public import PlanarHom.ListMapMachines
public import PlanarHom.UnaryNatConversionMachine

/-!
# Costed Potts canvas row lengths

The coefficient graph fixes the number of positive Potts parallel queries
in its row. These lengths are printed from the numeric source formula
without reading the oracle answers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PottsCanvasSourceReduction
open PlanarHom.PottsSourceCoefficientQueries

/-- The row lengths of the Potts canvas queries: one more than the edge count of each query graph. -/
def canvasRowLengths
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula) :
    List ℕ :=
  (queries (data f)).map fun p => p.2.edges.length + 1

private theorem fp_innerRowLength :
    FP PlanarHom.PottsCoefficientPrograms.inputEncoding
      BitEncoding.nat
      (fun p : ℕ × PlanarHom.Complexity.MixedCode =>
        p.2.edges.length + 1) := by
  have hqueries : FP
      PlanarHom.PottsCoefficientPrograms.inputEncoding
      PlanarHom.Complexity.MixedCode.encoding.list
      (fun p => PlanarHom.PottsCoefficientPrograms.queries p.2) := by
    have h := PlanarHom.PottsCoefficientPrograms.fp_prepare
    exact h.comp (fp_snd _ _)
  have hlength := hqueries.comp
    ((PlanarHom.ListUnaryLengthMachine.fp_length
      PlanarHom.Complexity.MixedCode.encoding).comp
      PlanarHom.UnaryNatConversionMachine.fp_conversion)
  exact hlength.congr (fun p => by
    simp [PlanarHom.PottsCoefficientPrograms.queries,
      PlanarHom.GraphInterpolationQueries.queries])

/-- Computing the canvas row lengths of a formula is in polynomial time. -/
theorem fp_canvasRowLengths :
    FP PlanarHom.ParsimoniousNorOneInThree.formulaEncoding
      BitEncoding.nat.list canvasRowLengths := by
  have houter : FP
      PlanarHom.ParsimoniousNorOneInThree.formulaEncoding
      PlanarHom.PottsCoefficientPrograms.inputEncoding.list
      (fun f => queries (data f)) := by
    have h := PlanarHom.PottsCanvasSourceReduction.fp_prepare
    exact h.comp (fp_snd _ _)
  exact houter.comp
    (PlanarHom.ListMapMachines.fp_map _ _ _ fp_innerRowLength)

end SymPlGH.GHStatement
