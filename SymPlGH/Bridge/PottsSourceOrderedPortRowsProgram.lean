module

public import SymPlGH.Bridge.PottsSourceVertexRepresentativesProgram
public import SymPlGH.Bridge.PottsSourceInverseRotationProgram
public import SymPlGH.Bridge.PottsNumericOrderedPortRowProgram

/-!
# Source-paid ordered port rows of an official planar map

The public map word pays for its rotation table, its inverse table,
all canonical vertex seeds, and one bounded cyclic row per seed.
The output is a nested framed natural list. Its correspondence with
the `MapOrderedShapePresentation` permutation certificate requires a
separate orbit-list theorem; the physical writer and exact semantic
composition are established here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_pottsSourceOrderedPortRowsProgram := natBitEncoding
abbrev NL_pottsSourceOrderedPortRowsProgram := listBitEncoding N_pottsSourceOrderedPortRowsProgram
abbrev PottsSourceOrderedPortRowsProgram.NLL := listBitEncoding NL_pottsSourceOrderedPortRowsProgram
open PottsSourceOrderedPortRowsProgram

/-- Standard TM2 from an official public planar-map input to its
numeric ordered rotation-cycle rows. -/
noncomputable def pottsSourceOrderedPortRowsProgram :
    Program PlanarPottsInput (List (List ℕ))
      pottsInputBitEncoding NLL :=
  (retainedWordRow numericOrderedPortRow).comp
    (pottsSourceInverseRotationProgram.fanout
      pottsSourceVertexRepresentativesProgram)

end SymPlGH.Bridge
