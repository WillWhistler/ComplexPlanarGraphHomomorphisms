module

public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram
public import SymPlGH.Bridge.PottsBitizedSourceTablesProgram

/-!
# Source-paid vertex seeds from the official planar map word

This program composes the public-word parser with a
framed rotation-orbit scan. It emits each vertex orbit's least dart
once. The later ordered-port constructor can grow one cyclic port row
from each seed; that row traversal remains a separate machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_pottsSourceVertexRepresentativesProgram := natBitEncoding
abbrev NL_pottsSourceVertexRepresentativesProgram := listBitEncoding N_pottsSourceVertexRepresentativesProgram
private abbrev Rows := prodBitEncoding NL_pottsSourceVertexRepresentativesProgram NL_pottsSourceVertexRepresentativesProgram

/-- A standard TM2 reads the official map word and outputs all
canonical rotation-orbit starts as a framed natural list. -/
noncomputable def pottsSourceVertexRepresentativesProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL_pottsSourceVertexRepresentativesProgram :=
  numericVertexRepresentatives.comp
    ((projectFirst NL_pottsSourceVertexRepresentativesProgram NL_pottsSourceVertexRepresentativesProgram).comp pottsBitizedSourceTablesProgram)

/-- The representatives program computes one representative dart per vertex. -/
theorem pottsSourceVertexRepresentativesProgram_run
    (input : PlanarPottsInput) :
    pottsSourceVertexRepresentativesProgram.run input =
      numericVertexRepresentatives.run
        (numericSuccessorTable input.val.rotation) := by
  rfl

/-- The output is precisely the list of least numbered darts of the
source's rotation orbits. -/
theorem pottsSourceVertexRepresentativesProgram_correct
    (input : PlanarPottsInput) :
    pottsSourceVertexRepresentativesProgram.run input =
      ((List.finRange input.val.dartCount).filter
        (fun dart => decide
          (dart.val = (permutationOrbitId input.val.rotation dart).val))).map
            Fin.val := by
  rw [pottsSourceVertexRepresentativesProgram_run]
  exact numericVertexRepresentatives_mapCode input.val

end SymPlGH.Bridge
