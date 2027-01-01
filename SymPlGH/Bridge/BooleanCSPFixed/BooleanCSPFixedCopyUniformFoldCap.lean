module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyStructuralSourceBound
public import SymPlGH.Bridge.Gadget.GadgetGuardedFoldBound

/-!
# Uniform physical-source cap for the Boolean copy fold

The printed spider's structural cost is linear in the complete
incidence-source word. The guarded substitution bound is
polynomial in that cost, the initial host word, and the physically
framed driver length. This gives one monomial envelope with fixed
coefficient and exponent for every source and every prefix state.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Encoding
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold

variable (P : Presentation 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

private noncomputable abbrev Copies :=
  booleanDirectCopySignatures problem numbering
private noncomputable abbrev StateBits :=
  booleanCSPPrintedSourceAnchoredHostBitEncoding P problem numbering
private noncomputable abbrev AnchorBits :=
  positiveClosedPaletteHostBitEncoding P
    (Copies P problem numbering) []
private noncomputable abbrev ClosedBits :=
  closedPalettePlaneCodeBitEncoding
    (P.palette.extend (Copies P problem numbering) [])

/-- Fixed coefficient for the label-list factor of a current host.
The variable-count contribution is charged to the physical source. -/
def printedCopyHostLabelCoefficient : ℕ :=
  2 * (P.palette.left.length + P.palette.right.length + 7) + 5

/-- Fixed coefficient for the structural insertion cost. -/
def printedCopyHostShapeCoefficient
    (resource : BooleanFiniteCopyResource P.palette) : ℕ :=
  1000 * (4 * printedCopyStructuralSourceCoefficient
    P resource + 5) ^ 3 + 1

/-- Fixed degree-twelve coefficient bounding the generic guarded-host
coefficient after charging its input-dependent palette and gadgets to
the public incidence word. -/
def printedCopyGuardedHostCoefficient
    (resource : BooleanFiniteCopyResource P.palette) : ℕ :=
  2001 * (printedCopyHostLabelCoefficient P *
    printedCopyHostShapeCoefficient P resource + 1) ^ 3

/-- One fixed coefficient bounds every encoded fold prefix with a
degree-twenty-one monomial in the complete source, host, anchor, and
framed driver input word. -/
def printedCopyUniformFoldCoefficient
    (resource : BooleanFiniteCopyResource P.palette) : ℕ :=
  512 * printedCopyGuardedHostCoefficient P resource + 6

end SymPlGH.Bridge
