module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityAppendedLiteralData
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawCodeRecovery
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedPresentationExtendQuery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Full-incidence raw CSP query eliminating an appended right EQ₂

The physical scanner pays for every selected occurrence. Recovery
recomputes its count from the original printed numeric row word and
divides by the corresponding power of two using the original right
RawCode rows as a unary exponent witness. Both programs have standard
TM2 and output-size certificates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev R_booleanCSPRightEqualityRawIncidenceFiniteQuery := RawInstance.complexityBitEncoding
abbrev C_booleanCSPRightEqualityRawIncidenceFiniteQuery := rawCodeBitEncoding
abbrev N_booleanCSPRightEqualityRawIncidenceFiniteQuery := natBitEncoding

/-- Recover the original planar code and independently recompute the
paid equality-fusion exponent from its ordered source constraint rows. -/
noncomputable def rightEqualityRecoveryParametersProgram
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra]))) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (languageOfList (old ++ [extra])))
      (RawCode × ℕ)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList (old ++ [extra])))
      (prodBitEncoding C_booleanCSPRightEqualityRawIncidenceFiniteQuery N_booleanCSPRightEqualityRawIncidenceFiniteQuery) := by
  let base := (Program.identity (prodBitEncoding R_booleanCSPRightEqualityRawIncidenceFiniteQuery C_booleanCSPRightEqualityRawIncidenceFiniteQuery)).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (languageOfList (old ++ [extra])))
  let numeric := (projectFirst R_booleanCSPRightEqualityRawIncidenceFiniteQuery C_booleanCSPRightEqualityRawIncidenceFiniteQuery).comp base
  let raw := (projectSecond R_booleanCSPRightEqualityRawIncidenceFiniteQuery C_booleanCSPRightEqualityRawIncidenceFiniteQuery).comp base
  let counted := (rightEqualitySourceCountProgram
    (languageOfList (old ++ [extra])) data).comp numeric
  let count := (projectSecond R_booleanCSPRightEqualityRawIncidenceFiniteQuery N_booleanCSPRightEqualityRawIncidenceFiniteQuery).comp counted
  exact raw.fanout count

/-- The recovery parameters program returns the geometry and the erasure count. -/
@[simp] theorem rightEqualityRecoveryParametersProgram_run
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra]))) :
    (rightEqualityRecoveryParametersProgram P old extra data).run input =
      (input.val.2,
        ((rightEqualitySourceCountProgram
          (languageOfList (old ++ [extra])) data).run
            input.val.1).2) := rfl

/-- The recovery machine reads the same original source code and
answer, recomputes the count, then uses the physical right-row word
to pay for the inverse power of two. -/
noncomputable def rightEqualityOriginalRecoveryProgram
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra]))) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (languageOfList (old ++ [extra])) × P.K)
      P.K
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (languageOfList (old ++ [extra])))
        (valueBitEncoding P))
      (valueBitEncoding P) := by
  let I := fixedLanguageRawPlanarIncidenceSourceBitEncoding P
    (languageOfList (old ++ [extra]))
  let source := projectFirst I (valueBitEncoding P)
  let answer := projectSecond I (valueBitEncoding P)
  let params := (rightEqualityRecoveryParametersProgram P old extra data).comp
    source
  exact (rightEqualityRawCodeRecoveryProgram P).comp
    (params.fanout answer)

/-- The original recovery program applies the raw code recovery. -/
@[simp] theorem rightEqualityOriginalRecoveryProgram_run
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra]))) (answer : P.K) :
    (rightEqualityOriginalRecoveryProgram P old extra data).run
      (input, answer) =
      (rightEqualityRawCodeRecoveryProgram P).run
        ((input.val.2,
          ((rightEqualitySourceCountProgram
            (languageOfList (old ++ [extra])) data).run
              input.val.1).2), answer) := rfl

/-- One paid exact query from the appended-language source to the
original full-incidence CSP source. The only geometric premises are
the two exact planar row-surgery laws. -/
noncomputable def rightEqualityOriginalRawIncidenceFiniteQueryOfPlane
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (hlabel : data.label.val = old.length)
    (hplane : RightEqualityPlaneSurgery P
      (languageOfList (old ++ [extra]))) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList (old ++ [extra])))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList old))
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList (old ++ [extra])))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList old)) := by
  let output := rightEqualityPhysicalOriginalSourceProgram P old extra
    data hlabel hplane
  let transform := (projectFirst
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
      (languageOfList old)) N_booleanCSPRightEqualityRawIncidenceFiniteQuery).comp output
  let recovery := rightEqualityOriginalRecoveryProgram P old extra data
  let result : ProgramRecovery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList (old ++ [extra])))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList old))
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList (old ++ [extra])))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList old)) := {
    transformProgram := transform
    recoverProgram := recovery
    correct := by
      intro input
      have hcount := rightEqualityPhysicalOriginalSourceProgram_count_eq_sourceCount
        P old extra data hlabel hplane input
      have hfit := rightEqualityPhysicalOriginalSourceProgram_count_le
        P old extra data hlabel hplane input
      have hvalue := rightEqualityPhysicalOriginalSourceProgram_value
        P old extra data hlabel hplane input
      have hrows := (input.rowCounts P (languageOfList (old ++ [extra]))).2
      change (rightEqualityRawCodeRecoveryProgram P).run
        ((input.val.2,
          ((rightEqualitySourceCountProgram
            (languageOfList (old ++ [extra])) data).run input.val.1).2),
          fixedLanguageRawPlanarIncidenceCSPValue P (languageOfList old)
            ((rightEqualityPhysicalOriginalSourceProgram P old extra data
              hlabel hplane).run input).1) =
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList (old ++ [extra])) input
      rw [← hcount]
      exact rightEqualityRawCodeRecoveryProgram_correct P input.val.2
        ((rightEqualityPhysicalOriginalSourceProgram P old extra data
          hlabel hplane).run input).2
        (fixedLanguageRawPlanarIncidenceCSPValue P (languageOfList old)
          ((rightEqualityPhysicalOriginalSourceProgram P old extra data
            hlabel hplane).run input).1)
        (fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList (old ++ [extra])) input)
        (by omega) hvalue }
  exact result.toStructuredFiniteQuery 0

/-- The exact public query starts from the complete incidence source
over the palette with one appended unit right EQ₂. The only remaining
source assumption is the pair of distinct/self planar surgery laws;
the literal equality table, label, all-occurrence scan, scalar and
field recovery are discharged here. -/
noncomputable def caiFuRightEqualityRawIncidenceFiniteQueryOfPlane
    (P : Presentation 2)
    (hplane : RightEqualityPlaneSurgery P
      (languageOfList
        (P.palette.right ++
          [caiFuRightEqualitySignature (F := P.K)]))) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (P.extend [] [caiFuRightEqualitySignature])
        (languageOfList
          (P.palette.right ++ [caiFuRightEqualitySignature])))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue
        (P.extend [] [caiFuRightEqualitySignature])
        (languageOfList
          (P.palette.right ++ [caiFuRightEqualitySignature])))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)) := by
  let sig := caiFuRightEqualitySignature (F := P.K)
  let L := languageOfList (P.palette.right ++ [sig])
  let backward := fixedCSPPresentationExtendBackwardProgram P sig L
  let initial : StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (P.extend [] [sig]) L)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P L)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue (P.extend [] [sig]) L)
      (fixedLanguageRawPlanarIncidenceCSPValue P L) :=
    ({ transformProgram := backward
       recoverProgram := projectSecond
         (fixedLanguageRawPlanarIncidenceSourceBitEncoding
           (P.extend [] [sig]) L) (valueBitEncoding P)
       correct := fun input => by
         change (input.val.1.denoteWeighted L
           (backward.run input).property.wellFormed).partitionFunction =
           (input.val.1.denoteWeighted L
             input.property.wellFormed).partitionFunction
         rfl } : ProgramRecovery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (P.extend [] [sig]) L)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P L)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue (P.extend [] [sig]) L)
      (fixedLanguageRawPlanarIncidenceCSPValue P L)).toStructuredFiniteQuery 0
  let data := caiFuAppendedRightEqualityLiteralData P P.palette.right
  let removal := rightEqualityOriginalRawIncidenceFiniteQueryOfPlane
    P P.palette.right sig data
      (caiFuAppendedRightEqualityLiteralData_label P P.palette.right)
      hplane
  exact removal.comp initial

end SymPlGH.Bridge
