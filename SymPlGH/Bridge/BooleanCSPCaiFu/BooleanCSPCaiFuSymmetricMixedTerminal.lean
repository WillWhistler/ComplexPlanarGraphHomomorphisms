module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedPresentationExtendListBackwardQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualMenu
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedProjectiveQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710ProjectiveMenu
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710ActualResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710NamedTargetCoverage
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarLabelEmbeddingProgram
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedPresentationExtendQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFirstContractionActual
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeTernaryBase
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourProbeActualBranch
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeFixedCopyMenu
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualUnaryPowers
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedZeroBranch
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryTerminalSymmetric
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTerminalSymmetricNonproduct
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalPublicPlanarPrinter

/-!
# The symmetric mixed source at Cai–Fu Theorem 3.11(A)

All three outcomes of the physical three-unary analysis give one
symmetric non-product ternary symbol whose full mixed planar CSP source
has a costed reduction to the original language. This is the precise
source to which the separate symmetric hardness theorem applies.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- A symmetric non-product ternary extension with an exact encoded
planar one-query reduction back to the fixed right language. -/
def CaiFuSymmetricMixedTerminal (P : Presentation 2) : Prop :=
  ∃ table : (Fin 3 → Fin 2) → P.K,
    SymPlGH.GHStatement.IsBinarySymmetric
      ({ arity := 3, table := table } :
        SymPlGH.Statement.Signature P.K 2) ∧
    ¬ FixedLanguageProductType P (caiFuOneTableLanguage table) ∧
    Nonempty (StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)))

end SymPlGH.Bridge
