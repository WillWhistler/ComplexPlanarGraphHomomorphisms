module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguagePhysicalDispatch
public import SymPlGH.Bridge.StructuredChallengeFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Fixed-language physical Boolean CSP finite-query reduction

The source domain consists of checked weighted-language CSP codes with
explicit physical variable rotations. Its erased certificate includes
accepted rotation checks and planarity of the induced map. A named
hardness hypothesis below supplies public reductions into this
certified physical source domain; no hardness of bare CSP codes
is inferred from the query compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- The CSP value of a physical planar source. -/
noncomputable def fixedLanguagePhysicalCSPValue
    (input : FixedLanguagePhysicalPlanarSource P language) : P.K :=
  (input.val.1.denoteWeighted language
    (input.wellFormed P language)).partitionFunction

noncomputable def physicalQueryListProgram :
    Program (FixedLanguagePhysicalPlanarSource P language)
      (List (PlaneInput P))
      (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
      (listBitEncoding (planeInputBitEncoding P)) :=
  (singletonFramedList (planeInputBitEncoding P)).comp
    (fixedLanguagePhysicalOfficialQueryProgram P language resource
      signatureEncoding)

noncomputable def physicalAnswerProgram :
    Program (FixedLanguagePhysicalPlanarSource P language × List P.K)
      P.K
      (prodBitEncoding
        (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let source := fixedLanguagePhysicalPlanarSourceBitEncoding P language
  let values := listBitEncoding (valueBitEncoding P)
  let answers : Program _ (List P.K) _ values :=
    projectSecond source values
  let zero : Program _ ℕ _ natBitEncoding :=
    constant (prodBitEncoding source values) natBitEncoding 0
  exact (selectFramedListGetD (valueBitEncoding P) 0).comp
    (zero.fanout answers)

/-- The one-query reduction is costed under the exact physical source
encoding and the fixed presentation's coordinate value encoding. -/
noncomputable def fixedLanguagePhysicalFiniteQuery :
    StructuredFiniteQuery
      (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguagePhysicalCSPValue P language)
      (planarHolantTarget P) where
  toFiniteQuery := {
    queries := fun input =>
      [(fixedLanguagePhysicalOfficialQueryProgram P language resource
        signatureEncoding).run input]
    recover := fun _ answers => answers[0]?.getD 0
    correct := by
      intro input
      simpa [fixedLanguagePhysicalCSPValue] using
        (fixedLanguagePhysicalOfficialQueryProgram_value
          P language resource signatureEncoding input) }
  queryProgram := physicalQueryListProgram P language resource
    signatureEncoding
  recoveryProgram := physicalAnswerProgram P language
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

end SymPlGH.Bridge
