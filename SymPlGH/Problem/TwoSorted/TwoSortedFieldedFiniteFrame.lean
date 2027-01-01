module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedEvaluator
public import SymPlGH.Problem.Binary.BinaryUnaryCSPFiniteFrame
public import SymPlGH.Problem.AdaptivePublicInputParser

/-!
# The finite CSP frame of a fielded block

The mixed writer carries every unary occurrence and both
shore indicators. The checked finite-frame evaluator can read this
literal language and recover the original value in its presented field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement (FiniteDegreeWeightPalette binaryUnaryLanguage)
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open SymPlGH SymPlGH.Problem SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Bridge

variable {l r : ℕ} (P : Presentation l r)

abbrev TwoSortedFieldedFiniteFrame.labels := P.leftFields.length + P.rightFields.length + 2
open TwoSortedFieldedFiniteFrame

def allFields : Fin (labels P) → Fin (l+r) → P.field.K :=
  extendedUnaries P.fieldUnary (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
    (colourSide (leftColours := l) (rightColours := r)))

abbrev TwoSortedFieldedFiniteFrame.recordPalette :
    FiniteDegreeWeightPalette P.symmetricBlockPresentation
      (fun colour _ => allFields P ⟨0,by simp [labels]⟩ colour) (labels P) where
  unary := allFields P
  label := fun _ => ⟨0,by simp [labels]⟩
  agrees := fun _ _ => rfl

/-- The exact marked block together with its two actual shore
indicators, in the public mixed writer's label order. -/
abbrev fieldedFrameLanguage : WeightedLanguage P.field.K (l+r) :=
  binaryUnaryLanguage (recordPalette P)

abbrev TwoSortedFieldedFiniteFrame.Answer := (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

/-- The source-paid fielded graph compiler followed by Cai–Chen's
checked finite-frame evaluator, on one fixed coefficient field. -/
def fieldedFiniteFrameProgram
    (finite : (fieldedFrameLanguage P).FiniteFrameAt ((l+r)*(l+r)))
    (fallback : Fin (l+r)) :
    Program (FieldedInput P) P.field.K (fieldedInputBits P) (Answer P) := by
  let F := P.field.toMatrixValuePresentation (l+r)
  let charts := (recordPalette P).finiteFrameMixedProgram finite fallback
  let writer := fieldedMixedInputProgram P
  let translate : Program P.field.K P.field.K F.bitEncoding
      (valueBitEncoding P.field.toValueCodecPresentation) :=
    Program.ofPolytime _ _ id (coordinates_to_bitized_value_polytime F)
  exact (SymPlGH.GHStatement.ghPublicAnswerReader P.field).comp
    (translate.comp (charts.comp writer))

/-- The finite frame program computes the fielded value. -/
@[simp] theorem fieldedFiniteFrameProgram_run
    (finite : (fieldedFrameLanguage P).FiniteFrameAt ((l+r)*(l+r)))
    (fallback : Fin (l+r)) (input : FieldedInput P) :
    (fieldedFiniteFrameProgram P finite fallback).run input = fieldedValue P input := by
  change ((recordPalette P).finiteFrameMixedProgram finite fallback).run input.toFieldedMixedInput = _
  exact ((recordPalette P).finiteFrameMixedProgram_exact finite fallback input.toFieldedMixedInput).trans
    (fieldedMixedValue_eq_fieldedValue P input)

end SymPlGH.TwoSorted
