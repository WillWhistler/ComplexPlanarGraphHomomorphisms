module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWBinaryDegree34Source
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryNamedFullRightEmbedding
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceAdaptiveHardness

/-!
# Degree-three/four binary source in the extended named presentation

The published GW source has one binary label and degree three/four
variable rows. The paid named-unary dressing printer runs over the
same raw source word but uses the presentation with the original right
rows and one adjoined binary. This bridge changes neither the numeric
word nor the planar incidence word; it certifies the fixed degree-four
predicate required by the printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The complete GW `{3,4}` binary source is also a degree-four
source for the leaf printer, independently of the extra host rows. -/
noncomputable def caiFuGWBinaryDegree34ToLeftDegree
    (P : Presentation 2) (M U : Fin 2 → Fin 2 → P.K)
    (input : CaiFuGWBinaryDegree34Source
      (caiFuGWBinarySinglePresentation P M)) :
    CaiFuLeftDegreeSource
      (P.extend [] [caiFuBinaryCoreSignature
        (fun bits : Fin 2 → Fin 2 => U (bits 0) (bits 1))])
      (matrixLanguage M) 4 := by
  have hvalid : RawPlanarIncidenceValid
      (caiFuGWBinarySinglePresentation P M)
      (matrixLanguage M) input.val.val := by
    exact Eq.mp
      (congrArg
        (fun language : WeightedLanguage P.K 2 =>
          RawPlanarIncidenceValid
            (caiFuGWBinarySinglePresentation P M)
            language input.val.val)
        (caiFuGWBinarySingle_language P M))
      input.val.property
  let extended : FixedLanguageRawPlanarIncidenceSource
      (P.extend [] [caiFuBinaryCoreSignature
        (fun bits : Fin 2 → Fin 2 => U (bits 0) (bits 1))])
      (matrixLanguage M) :=
    ⟨input.val.val, ⟨hvalid.wellFormed,
      hvalid.rotationAccepted,
      hvalid.codeMatches,
      hvalid.planar⟩⟩
  refine ⟨extended, ?_⟩
  change ∀ row ∈ input.val.val.2.left, row.ports.length ≤ 4
  intro row hrow
  have hrow' : row ∈
      (caiFuForwardIncidenceSource
        (caiFuGWBinarySinglePresentation P M) input.val).val.left := by
    change row ∈ input.val.val.2.left
    exact hrow
  rcases input.property row hrow' with hthree | hfour
  · exact hthree.le.trans (by decide)
  · exact hfour.le

/-- The encoded source conversion is a paid identity-byte cast. It
erases both old certificates, then checks the new planar validity and
the fixed degree-four bound over the identical raw pair. -/
noncomputable def caiFuGWBinaryDegree34ToLeftDegreeProgram
    (P : Presentation 2) (M U : Fin 2 → Fin 2 → P.K) :
    Program
      (CaiFuGWBinaryDegree34Source
        (caiFuGWBinarySinglePresentation P M))
      (CaiFuLeftDegreeSource
        (P.extend [] [caiFuBinaryCoreSignature
          (fun bits : Fin 2 → Fin 2 => U (bits 0) (bits 1))])
        (matrixLanguage M) 4)
      (caiFuGWBinaryDegree34SourceBitEncoding
        (caiFuGWBinarySinglePresentation P M))
      (caiFuLeftDegreeSourceBitEncoding
        (P.extend [] [caiFuBinaryCoreSignature
          (fun bits : Fin 2 → Fin 2 => U (bits 0) (bits 1))])
        (matrixLanguage M) 4) := by
  let single := caiFuGWBinarySinglePresentation P M
  let host := P.extend [] [caiFuBinaryCoreSignature
    (fun bits : Fin 2 → Fin 2 => U (bits 0) (bits 1))]
  let sourceLanguage := languageOfList single.palette.right
  let source := Program.eraseSubtype
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding single sourceLanguage)
    (fun input =>
      ∀ row ∈ (caiFuForwardIncidenceSource single input).val.left,
        row.ports.length = 3 ∨ row.ports.length = 4)
  let raw := Program.eraseSubtype
    (prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding)
    (RawPlanarIncidenceValid single sourceLanguage)
  let pair := raw.comp source
  let checked : Program
      (CaiFuGWBinaryDegree34Source single)
      (FixedLanguageRawPlanarIncidenceSource host (matrixLanguage M))
      (caiFuGWBinaryDegree34SourceBitEncoding single)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding host
        (matrixLanguage M)) :=
    pair.certifyOutput (by
      intro input
      change RawPlanarIncidenceValid host
        (matrixLanguage M) input.val.val
      exact (caiFuGWBinaryDegree34ToLeftDegree P M U input).val.property)
  exact checked.certifyOutput (by
    intro input
    change ∀ row ∈ input.val.val.2.left,
      row.ports.length ≤ 4
    exact (caiFuGWBinaryDegree34ToLeftDegree P M U input).property)

/-- The program to the left-degree source keeps the underlying instance. -/
@[simp] theorem caiFuGWBinaryDegree34ToLeftDegreeProgram_run_val
    (P : Presentation 2) (M U : Fin 2 → Fin 2 → P.K)
    (input : CaiFuGWBinaryDegree34Source
      (caiFuGWBinarySinglePresentation P M)) :
    ((caiFuGWBinaryDegree34ToLeftDegreeProgram P M U).run input).val.val =
      input.val.val := rfl

private theorem degree34_partitionFunction_eq_of_language_eq
    {K : Type} [Field K] (code : RawInstance)
    (first second : WeightedLanguage K 2)
    (hlang : first = second)
    (hfirst : code.WellFormed first.toIndexedArityFamily)
    (hsecond : code.WellFormed second.toIndexedArityFamily) :
    (code.denoteWeighted first hfirst).partitionFunction =
      (code.denoteWeighted second hsecond).partitionFunction := by
  subst second
  rfl

/-- The identity-byte presentation switch preserves the exact binary
source partition value, including repeated variables and nullaries. -/
theorem caiFuGWBinaryDegree34ToLeftDegree_value
    (P : Presentation 2) (M U : Fin 2 → Fin 2 → P.K)
    (input : CaiFuGWBinaryDegree34Source
      (caiFuGWBinarySinglePresentation P M)) :
    fixedLanguageRawPlanarIncidenceCSPValue
      (P.extend [] [caiFuBinaryCoreSignature
        (fun bits : Fin 2 → Fin 2 => U (bits 0) (bits 1))])
      (matrixLanguage M)
      (caiFuGWBinaryDegree34ToLeftDegree P M U input).val =
    fixedLanguageRawPlanarIncidenceCSPValue
      (caiFuGWBinarySinglePresentation P M)
      (languageOfList
        (caiFuGWBinarySinglePresentation P M).palette.right)
      input.val := by
  change (input.val.val.1.denoteWeighted (matrixLanguage M)
      (caiFuGWBinaryDegree34ToLeftDegree P M U input).val.property.wellFormed
      ).partitionFunction =
    (input.val.val.1.denoteWeighted
      (languageOfList
        (caiFuGWBinarySinglePresentation P M).palette.right)
      input.val.property.wellFormed).partitionFunction
  exact degree34_partitionFunction_eq_of_language_eq
    input.val.val.1 _ _
    (caiFuGWBinarySingle_language P M).symm _ _

/-- Paid one-query bridge from the exact `{3,4}` binary source to the
degree-four input of the named-unary leaf printer. -/
noncomputable def caiFuGWBinaryDegree34ToLeftDegreeFiniteQuery
    (P : Presentation 2) (M U : Fin 2 → Fin 2 → P.K) :
    StructuredFiniteQuery
      (caiFuGWBinaryDegree34SourceBitEncoding
        (caiFuGWBinarySinglePresentation P M))
      (caiFuLeftDegreeSourceBitEncoding
        (P.extend [] [caiFuBinaryCoreSignature
          (fun bits : Fin 2 → Fin 2 => U (bits 0) (bits 1))])
        (matrixLanguage M) 4)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuGWBinarySinglePresentation P M)
        (languageOfList
          (caiFuGWBinarySinglePresentation P M).palette.right)
        input.val)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue
        (P.extend [] [caiFuBinaryCoreSignature
          (fun bits : Fin 2 → Fin 2 => U (bits 0) (bits 1))])
        (matrixLanguage M) input.val) :=
  ({ transformProgram :=
       caiFuGWBinaryDegree34ToLeftDegreeProgram P M U
     recoverProgram := projectSecond
       (caiFuGWBinaryDegree34SourceBitEncoding
         (caiFuGWBinarySinglePresentation P M))
       (valueBitEncoding P)
     correct := fun input => by
       have hrun :
           (caiFuGWBinaryDegree34ToLeftDegreeProgram P M U).run input =
             caiFuGWBinaryDegree34ToLeftDegree P M U input := by
         apply Subtype.ext
         apply Subtype.ext
         exact caiFuGWBinaryDegree34ToLeftDegreeProgram_run_val
           P M U input
       simp only [projectSecond_run, hrun]
       exact caiFuGWBinaryDegree34ToLeftDegree_value P M U input } :
    ProgramRecovery
      (caiFuGWBinaryDegree34SourceBitEncoding
        (caiFuGWBinarySinglePresentation P M))
      (caiFuLeftDegreeSourceBitEncoding
        (P.extend [] [caiFuBinaryCoreSignature
          (fun bits : Fin 2 → Fin 2 => U (bits 0) (bits 1))])
        (matrixLanguage M) 4)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuGWBinarySinglePresentation P M)
        (languageOfList
          (caiFuGWBinarySinglePresentation P M).palette.right)
        input.val)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue
        (P.extend [] [caiFuBinaryCoreSignature
          (fun bits : Fin 2 → Fin 2 => U (bits 0) (bits 1))])
        (matrixLanguage M) input.val)).toStructuredFiniteQuery 0

/-- Complete one-query route from the exact GW degree-three/four
binary source, through paid named-unary dressing, to the bounded-copy
Holant with a scaled actual binary core. -/
noncomputable def caiFuGWBinaryDegree34BoundedActualFiniteQuery
    (P : Presentation 2) (x y z b : P.K)
    (right : CaiFuNamedRightProjectiveUnary P b)
    (power : Fin 3)
    (coreScalar : P.K) (hcore : coreScalar ≠ 0)
    (hactual :
      (fun ports : Fin 2 → Fin 2 =>
        coreScalar * caiFuSymmetricBinaryMatrix x y z
          (ports 0) (ports 1)) ∈
      actualBoundaryValues
        (caiFuBoundedCopyPresentation P 16).palette
        2 (fun _ => false)) :
    StructuredFiniteQuery
      (caiFuGWBinaryDegree34SourceBitEncoding
        (caiFuGWBinarySinglePresentation P
          (caiFuBinaryDressedMatrix x y z b power)))
      (planeInputBitEncoding (caiFuBoundedCopyPresentation P 16))
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuGWBinarySinglePresentation P
          (caiFuBinaryDressedMatrix x y z b power))
        (languageOfList
          (caiFuGWBinarySinglePresentation P
            (caiFuBinaryDressedMatrix x y z b power)).palette.right)
        input.val)
      (planarHolantTarget (caiFuBoundedCopyPresentation P 16)) := by
  let M := caiFuBinaryDressedMatrix x y z b power
  let U := caiFuSymmetricBinaryMatrix x y z
  let first := caiFuGWBinaryDegree34ToLeftDegreeFiniteQuery
    P M U
  let second := caiFuBinaryDressedBoundedActualFiniteQuery
    P x y z b right power coreScalar hcore hactual
  exact second.comp first

end SymPlGH.Bridge
