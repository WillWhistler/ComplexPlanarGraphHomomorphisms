module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyUniformFoldCap
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyInduced
public import SymPlGH.Bridge.Gadget.GadgetCanonicalHostMachine

/-!
# Source-paired canonical temporary Boolean CSP host

The physical input includes both the complete public incidence RawCode
and the official temporary extended-palette plane query. The
source-paired host constructor closes that query at polynomial cost,
retaining the source for dynamic copy-spider printing. The induced
embedding supplies the exact pair semantically; printing its temporary
query from a separate encoded CSP representation is a distinct input
construction obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)

noncomputable abbrev BooleanCSPFixedCopyInitialSourceHost.Copies :=
  booleanDirectCopySignatures problem numbering
open BooleanCSPFixedCopyInitialSourceHost
noncomputable abbrev BooleanCSPFixedCopyInitialSourceHost.Extended :=
  P.extend (Copies P problem numbering) []
noncomputable abbrev BooleanCSPFixedCopyInitialSourceHost.HostBits :=
  closedPalettePlaneCodeBitEncoding
    (P.palette.extend (Copies P problem numbering) [])
noncomputable abbrev BooleanCSPFixedCopyInitialSourceHost.PlaneBits :=
  planeInputBitEncoding (Extended P problem numbering)

/-- The public incidence word and official temporary plane query are
both physically present. The source equality certificate adds no bits. -/
abbrev BooleanCSPPrintedSourceTemporaryInput :=
  { pair : RawCode × PlaneInput (Extended P problem numbering) //
    pair.1 = numbering.rawCode problem }

/-- The bit encoding of `BooleanCSPPrintedSourceTemporaryInput P problem numbering`. -/
noncomputable def booleanCSPPrintedSourceTemporaryInputBitEncoding :
    BitEncoding (BooleanCSPPrintedSourceTemporaryInput P
      problem numbering) :=
  BitEncoding.restrict
    (prodBitEncoding rawCodeBitEncoding
      (PlaneBits P problem numbering))
    (fun pair => pair.1 = numbering.rawCode problem)

/-- The source word is unchanged while the official temporary query
is converted to its closed labelled planar host. -/
abbrev BooleanCSPPrintedSourceClosedHost :=
  { pair : RawCode × ClosedPalettePlaneCode
      (P.palette.extend (Copies P problem numbering) []) //
    pair.1 = numbering.rawCode problem }

/-- The bit encoding of `BooleanCSPPrintedSourceClosedHost P problem numbering`. -/
noncomputable def booleanCSPPrintedSourceClosedHostBitEncoding :
    BitEncoding (BooleanCSPPrintedSourceClosedHost P
      problem numbering) :=
  BitEncoding.restrict
    (prodBitEncoding rawCodeBitEncoding
      (HostBits P problem numbering))
    (fun pair => pair.1 = numbering.rawCode problem)

noncomputable def rawSourceCanonicalHostProgram :
    Program (RawCode × PlaneInput (Extended P problem numbering))
      (RawCode × ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) []))
      (prodBitEncoding rawCodeBitEncoding
        (PlaneBits P problem numbering))
      (prodBitEncoding rawCodeBitEncoding
        (HostBits P problem numbering)) :=
  (canonicalExtendedHostProgram P
    (Copies P problem numbering) []).mapSecond rawCodeBitEncoding

/-- Standard TM2 constructor from the two physically supplied words
to a source-paired certified closed temporary host. -/
noncomputable def booleanCSPPrintedSourceCanonicalHostProgram :
    Program (BooleanCSPPrintedSourceTemporaryInput P
      problem numbering)
      (BooleanCSPPrintedSourceClosedHost P
        problem numbering)
      (booleanCSPPrintedSourceTemporaryInputBitEncoding P
        problem numbering)
      (booleanCSPPrintedSourceClosedHostBitEncoding P
        problem numbering) := by
  let function := fun input :
      BooleanCSPPrintedSourceTemporaryInput P problem numbering =>
    (⟨(input.val.1,
      canonicalExtendedHost P (Copies P problem numbering) []
        input.val.2), input.property⟩ :
      BooleanCSPPrintedSourceClosedHost P problem numbering)
  let raw := rawSourceCanonicalHostProgram P problem numbering
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

end SymPlGH.Bridge
