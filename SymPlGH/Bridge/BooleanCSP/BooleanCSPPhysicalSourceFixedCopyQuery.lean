module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalTemporaryTargetProgram
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopySourceDispatch
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPrintedResources
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyCircleFree
public import SymPlGH.Bridge.Gadget.GadgetFactorFoldExactResources
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryOfficialMachine
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Fixed-copy compiler from the physical base incidence source

The temporary query is constructed by a standard TM2 from the encoded
base incidence word and explicit right-palette labels. A planar rotation
certificate and the exact resource matches are proof fields. The subsequent
fixed-copy compiler receives its usual source-paired input, printed
by this program rather than supplied as a second physical query word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))
    (problem : WeightedInstance P.K 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

private abbrev LabelsBits :=
  prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding

end SymPlGH.Bridge
