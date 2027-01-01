module

public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityInfinityCentralOracleProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidGuardedStepProgram
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Adaptive physical ellipsoid step from the normalized half-gap oracle

The oracle has three outcomes: acceptance, an inconsistent zero row,
or a central cut with a nonzero unit-infinity normal. Only the cut
outcome advances the guarded ellipsoid state and its completion
markers. The two terminal outcomes retain the state and remain
distinguishable in the returned status.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

set_option maxRecDepth 8192

abbrev RationalEllipsoidAdaptiveOracleStepProgram.Q := ratBitEncoding
open RationalEllipsoidAdaptiveOracleStepProgram
abbrev RationalEllipsoidAdaptiveOracleStepProgram.QL := listBitEncoding Q
abbrev RationalEllipsoidAdaptiveOracleStepProgram.QLL := listBitEncoding QL
abbrev RationalEllipsoidAdaptiveOracleStepProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidAdaptiveOracleStepProgram.Basic := prodBitEncoding QLL QL
abbrev RationalEllipsoidAdaptiveOracleStepProgram.Extra := prodBitEncoding QLL UL
abbrev RationalEllipsoidAdaptiveOracleStepProgram.Source := prodBitEncoding Basic Extra
abbrev RationalEllipsoidAdaptiveOracleStepProgram.Shape := prodBitEncoding QL QLL
abbrev RationalEllipsoidAdaptiveOracleStepProgram.State := prodBitEncoding Shape UL
abbrev RationalEllipsoidAdaptiveOracleStepProgram.Input := prodBitEncoding Source State
abbrev RationalEllipsoidAdaptiveOracleStepProgram.Row := prodBitEncoding QL Q
abbrev RationalEllipsoidAdaptiveOracleStepProgram.OptionalRow := optionBitEncoding Row
abbrev RationalEllipsoidAdaptiveOracleStepProgram.Status := optionBitEncoding (optionBitEncoding unitBitEncoding)

/-- One costed adaptive step. The status is `none` on acceptance,
`some none` on an inconsistent zero row, and `some (some ())` after
a physical guarded cut. -/
noncomputable def rationalEllipsoidAdaptiveOracleStepProgram :
    Program
      (((List (List ℚ) × List ℚ) ×
          (List (List ℚ) × List Unit)) ×
        ((List ℚ × List (List ℚ)) × List Unit))
      (Option (Option Unit) ×
        ((List ℚ × List (List ℚ)) × List Unit))
      Input (prodBitEncoding Status State) := by
  let source := projectFirst Source State
  let old := projectSecond Source State
  let shape := (projectFirst Shape UL).comp old
  let completed := (projectSecond Shape UL).comp old
  let center := (projectFirst QL QLL).comp shape
  let oracle :=
    rationalNormalizedFullInequalityInfinityCentralOracleProgram.comp
      (source.fanout center)
  let inner := (optionGetD OptionalRow none).comp oracle
  let cut := (optionGetD Row ([], 0)).comp inner
  let normal := (projectFirst QL Q).comp cut
  let nextShape := rationalEllipsoidGuardedStepProgram.comp
    (shape.fanout (normal.fanout completed))
  let one := constant Input UL [()]
  let nextCompleted := (appendFramedList unitBitEncoding).comp
    (completed.fanout one)
  let next := nextShape.fanout nextCompleted
  let isCut := (optionIsSome Row).comp inner
  let selected := (selectByBool State).comp
    (isCut.fanout (next.fanout old))
  let status :=
    (mapOptionProgram
      (mapOptionProgram
        (constant Row unitBitEncoding ()) ([], 0)) none).comp
      oracle
  exact status.fanout selected

/-- One adaptive step runs the central oracle at the centre and returns its outcome with the cut
    forgotten; when the oracle returns a cut, the guarded ellipsoid step is applied along it and
    one marker is appended to the completed list, and otherwise the centre, shape and completed
    list are unchanged. -/
@[simp] theorem rationalEllipsoidAdaptiveOracleStepProgram_run
    (source : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
    (center : List ℚ) (shape : List (List ℚ))
    (completed : List Unit) :
    let outcome :=
      rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (source, center)
    rationalEllipsoidAdaptiveOracleStepProgram.run
        (source, ((center, shape), completed)) =
      (outcome.map (fun inner => inner.map (fun _ => ())),
        match outcome with
        | some (some cut) =>
            (rationalEllipsoidGuardedStepProgram.run
              ((center, shape), (cut.1, completed)),
              completed ++ [()])
        | _ => ((center, shape), completed)) := by
  dsimp only
  cases h :
    rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
      (source, center) with
  | none =>
      simp [rationalEllipsoidAdaptiveOracleStepProgram, h]
  | some inner =>
      cases inner with
      | none =>
          simp [rationalEllipsoidAdaptiveOracleStepProgram, h]
      | some cut =>
          simp [rationalEllipsoidAdaptiveOracleStepProgram, h]

/-- The iteration form carries the printed system forward unchanged,
so the next step can query the same half-gap region. -/
noncomputable def rationalEllipsoidAdaptiveOracleStepRetainedProgram :
    Program
      (((List (List ℚ) × List ℚ) ×
          (List (List ℚ) × List Unit)) ×
        ((List ℚ × List (List ℚ)) × List Unit))
      (((List (List ℚ) × List ℚ) ×
          (List (List ℚ) × List Unit)) ×
        (Option (Option Unit) ×
          ((List ℚ × List (List ℚ)) × List Unit)))
      Input (prodBitEncoding Source (prodBitEncoding Status State)) :=
  (projectFirst Source State).fanout
    rationalEllipsoidAdaptiveOracleStepProgram

/-- The retained step keeps the source and performs one adaptive step. -/
@[simp] theorem rationalEllipsoidAdaptiveOracleStepRetainedProgram_run
    (source : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
    (state : (List ℚ × List (List ℚ)) × List Unit) :
    rationalEllipsoidAdaptiveOracleStepRetainedProgram.run
      (source, state) =
        (source,
          rationalEllipsoidAdaptiveOracleStepProgram.run
            (source, state)) := by
  simp [rationalEllipsoidAdaptiveOracleStepRetainedProgram]

end SymPlGH.Complexity.Structured
