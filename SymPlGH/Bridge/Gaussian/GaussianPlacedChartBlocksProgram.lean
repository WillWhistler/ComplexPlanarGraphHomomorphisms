module

public import SymPlGH.Bridge.RawEdgeSortRowProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Bridge.Gaussian.GaussianNumericPhysicalModeIndexProgram
public import SymPlGH.Bridge.Gaussian.GaussianBlockPfaffianEvaluator
public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalFockMaskExpansion
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed placement of all supplied Gaussian chart blocks

The public left-side port table yields a complete edge-sort row.
The same row is retained across the left and right vertex lists;
each vertex selects its fixed chart and prints records with physical
global mode indices. Left blocks precede right blocks, in public row
order. This constructs the local quadratic portion of a numeric
Gaussian packet without asserting that its Pfaffian contraction equals
the network contraction.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Bridge.SidePortSort
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Read the two proof-erased row lists from the byte-identical
flattening of a dependent raw code. -/
noncomputable def rawCodeFlatSidesProgram :
    Program RawCode (List FlatRow × List FlatRow)
      rawCodeBitEncoding flatSidesEncoding where
  run := fun code =>
    (projectSecond natBitEncoding flatSidesEncoding).run
      (flattenCode code)
  outputSize := PolynomialOutputSize.transport_encoding
    (inputMap := flattenCode)
    (function := fun code : RawCode =>
      (projectSecond natBitEncoding flatSidesEncoding).run
        (flattenCode code))
    flattenCode_encode_eq (fun _ => rfl)
    (projectSecond natBitEncoding flatSidesEncoding).outputSize
  polytime := PolytimeComputable.transport_encoding
    (inputMap := flattenCode)
    (function := fun code : RawCode =>
      (projectSecond natBitEncoding flatSidesEncoding).run
        (flattenCode code))
    flattenCode_encode_eq (fun _ => rfl)
    (projectSecond natBitEncoding flatSidesEncoding).polytime

/-- The flat sides program returns the flattened left rows and the flattened right rows. -/
@[simp] theorem rawCodeFlatSidesProgram_run (code : RawCode) :
    rawCodeFlatSidesProgram.run code =
      (code.left.map flattenRow,
        code.right.map flattenRow) := rfl

end SymPlGH.Bridge.Gaussian
