module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryGramPowerQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMarkerExtendedResource
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedPresentationExtendQuery

/-!
# Conditional fixed-language compiler with a virtual right EQ₂

The right EQ₂ is appended as a temporary source label. Its fixed
copy-resource label is valid only in that extension. After the
marker-free CSP printer, an actual finite-order Gram power removes
the right EQ₂ with exact per-occurrence scalar correction. This
does not infer finite projective order from nonsingularity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

/-- Identity-byte source cast for a palette append, using the public
exact-value bit encoding at both ends of a query composition. -/
noncomputable def fixedCSPPresentationExtendForwardQueryValue
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (language : WeightedLanguage P.K 2) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (P.extend [] [sig]) language)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language)
      (fixedLanguageRawPlanarIncidenceCSPValue
        (P.extend [] [sig]) language) :=
  ({ transformProgram := fixedCSPPresentationExtendForwardProgram P sig language
     recoverProgram := projectSecond
       (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
       (valueBitEncoding P)
     correct := fun _ => by simp only [projectSecond_run]; rfl } :
    ProgramRecovery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (P.extend [] [sig]) language)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language)
      (fixedLanguageRawPlanarIncidenceCSPValue
        (P.extend [] [sig]) language)).toStructuredFiniteQuery 0

/-- A fixed-language planar CSP query using actual nonproduct binary
Gram data in place of a right EQ₂ label in the original palette.
The `resource` selects the appended EQ₂ inside the temporary palette;
its finite-order Gram realization is supplied separately. -/
noncomputable def fixedLanguageRawPlanarIncidenceFiniteQueryOfGramFiniteOrder
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageCopyRightResource language
      (P.extend [] [caiFuRightEqualitySignature]).palette)
    (copy : CaiFuNamedLeftCopyTwo P.palette)
    (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v)
    (markers : List Unit) (scalar : P.K) (hscalar : scalar ≠ 0)
    (hpower : (caiFuBinaryLeftGramMatrix P binary) ^
        (markers.length + 1) =
        scalar • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (signatureEncoding : (arity : ℕ) →
      BitEncoding (Signature P.K 2 arity)) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language)
      (planarHolantTarget P) := by
  let Q := P.extend [] [caiFuRightEqualitySignature]
  let cast := fixedCSPPresentationExtendForwardQueryValue P
    caiFuRightEqualitySignature language
  let printed := fixedLanguageRawPlanarIncidenceFiniteQueryWithoutMarker
    Q language resource signatureEncoding
  let removed := caiFuBinaryGramFiniteOrderEqualityQuery
    P copy right binary htable markers scalar hscalar hpower
  exact removed.comp (printed.comp cast)

end SymPlGH.Bridge
