module

public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleStepProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Capped adaptive ellipsoid oracle iteration

A physical list of unit markers bounds the number of oracle calls.
The status distinguishes accepted (`none`), inconsistent zero row
(`some none`), and still active after the cap (`some (some ())`).
Both terminal states are absorbing. The printed half-gap source is
retained in every state.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

set_option maxRecDepth 8192

open SymPlGH
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.Q := ratBitEncoding
open RationalEllipsoidAdaptiveOracleCappedFoldProgram
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.QL := listBitEncoding Q
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.QLL := listBitEncoding QL
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.Basic := prodBitEncoding QLL QL
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.Extra := prodBitEncoding QLL UL
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.Source := prodBitEncoding Basic Extra
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.Shape := prodBitEncoding QL QLL
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.EllipsoidState := prodBitEncoding Shape UL
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.Status := optionBitEncoding (optionBitEncoding unitBitEncoding)
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.IterationState :=
  prodBitEncoding Source (prodBitEncoding Status EllipsoidState)
abbrev RationalEllipsoidAdaptiveOracleCappedFoldProgram.TickInput := prodBitEncoding IterationState unitBitEncoding

/-- Framed encoding of the retained source, three-way status, and
ellipsoid state used throughout the adaptive fold. -/
abbrev rationalEllipsoidAdaptiveOracleIterationStateEncoding :=
  IterationState

/-- One clock tick queries the oracle only while the status is active.
Terminal statuses preserve the source and ellipsoid state. -/
noncomputable def rationalEllipsoidAdaptiveOracleTickProgram :
    Program
      (((((List (List ℚ) × List ℚ) ×
          (List (List ℚ) × List Unit)) ×
        (Option (Option Unit) ×
          ((List ℚ × List (List ℚ)) × List Unit))) × Unit))
      (((List (List ℚ) × List ℚ) ×
          (List (List ℚ) × List Unit)) ×
        (Option (Option Unit) ×
          ((List ℚ × List (List ℚ)) × List Unit)))
      TickInput IterationState := by
  let old := projectFirst IterationState unitBitEncoding
  let source :=
    (projectFirst Source (prodBitEncoding Status EllipsoidState)).comp old
  let payload :=
    (projectSecond Source (prodBitEncoding Status EllipsoidState)).comp old
  let status := (projectFirst Status EllipsoidState).comp payload
  let ellipsoid := (projectSecond Status EllipsoidState).comp payload
  let inner := (optionGetD (optionBitEncoding unitBitEncoding) none).comp status
  let active := (optionIsSome unitBitEncoding).comp inner
  let candidate := rationalEllipsoidAdaptiveOracleStepRetainedProgram.comp
    (source.fanout ellipsoid)
  exact (selectByBool IterationState).comp
    (active.fanout (candidate.fanout old))

/-- One tick performs an adaptive oracle step while the status is still active, and otherwise
    leaves the state unchanged. -/
@[simp] theorem rationalEllipsoidAdaptiveOracleTickProgram_run
    (source : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
    (status : Option (Option Unit))
    (state : (List ℚ × List (List ℚ)) × List Unit)
    (clock : Unit) :
    rationalEllipsoidAdaptiveOracleTickProgram.run
      ((source, (status, state)), clock) =
        if status = some (some ()) then
          (source,
            rationalEllipsoidAdaptiveOracleStepProgram.run
              (source, state))
        else (source, (status, state)) := by
  cases status with
  | none => simp [rationalEllipsoidAdaptiveOracleTickProgram]
  | some inner =>
      cases inner with
      | none => simp [rationalEllipsoidAdaptiveOracleTickProgram]
      | some clock =>
          cases clock
          simp [rationalEllipsoidAdaptiveOracleTickProgram]

/-- Pure repeated-step semantics for a physically supplied unary
iteration cap. An accepted or infeasible status absorbs all later
clock ticks. -/
noncomputable def rationalEllipsoidAdaptiveOracleIterate :
    List Unit →
      (((List (List ℚ) × List ℚ) ×
          (List (List ℚ) × List Unit)) ×
        (Option (Option Unit) ×
          ((List ℚ × List (List ℚ)) × List Unit))) →
      (((List (List ℚ) × List ℚ) ×
          (List (List ℚ) × List Unit)) ×
        (Option (Option Unit) ×
          ((List ℚ × List (List ℚ)) × List Unit)))
  | [], initial => initial
  | _ :: rest, initial =>
      rationalEllipsoidAdaptiveOracleIterate rest
        (if initial.2.1 = some (some ()) then
          (initial.1,
            rationalEllipsoidAdaptiveOracleStepProgram.run
              (initial.1, initial.2.2))
         else initial)

/-- The ordinary fold of clock ticks is exactly the repeated
three-outcome adaptive semantics. -/
theorem rationalEllipsoidAdaptiveOracleTick_foldWords
    (initial : ((List (List ℚ) × List ℚ) ×
        (List (List ℚ) × List Unit)) ×
      (Option (Option Unit) ×
        ((List ℚ × List (List ℚ)) × List Unit)))
    (clock : List Unit) :
    foldWords rationalEllipsoidAdaptiveOracleTickProgram.run
        (initial, clock) =
      rationalEllipsoidAdaptiveOracleIterate clock initial := by
  induction clock generalizing initial with
  | nil => rfl
  | cons tick rest ih =>
      change
        foldWords rationalEllipsoidAdaptiveOracleTickProgram.run
          (rationalEllipsoidAdaptiveOracleTickProgram.run
            (initial, tick), rest) = _
      rw [rationalEllipsoidAdaptiveOracleTickProgram_run]
      exact ih _

/-- The physical payload cap makes this adaptive fold a total
standard-TM2 program on all encoded inputs. The unit list is the
finite iteration cap; oversized states use the generic fixed reset. -/
noncomputable def rationalEllipsoidAdaptiveOracleCappedFold :
    Program
      ((ℕ × (((List (List ℚ) × List ℚ) ×
          (List (List ℚ) × List Unit)) ×
        (Option (Option Unit) ×
          ((List ℚ × List (List ℚ)) × List Unit)))) ×
        List Unit)
      (ℕ × (((List (List ℚ) × List ℚ) ×
          (List (List ℚ) × List Unit)) ×
        (Option (Option Unit) ×
          ((List ℚ × List (List ℚ)) × List Unit))))
      (inputEncoding
        (cappedThreadStateEncoding IterationState)
        unitBitEncoding)
      (cappedThreadStateEncoding IterationState) :=
  cappedThreadFold IterationState unitBitEncoding
    rationalEllipsoidAdaptiveOracleTickProgram
    ((([], []), ([], [])),
      (some (some ()), (([], []), [])))

/-- If every repeated-step prefix fits the printed unary payload
cap, the physical capped fold agrees with the exact repeated steps. -/
theorem rationalEllipsoidAdaptiveOracleCappedFold_exact_of_prefixBound
    (initial : ((List (List ℚ) × List ℚ) ×
        (List (List ℚ) × List Unit)) ×
      (Option (Option Unit) ×
        ((List ℚ × List (List ℚ)) × List Unit)))
    (clock : List Unit) (cap : ℕ)
    (hprefix : ∀ consumed remaining,
      clock = consumed ++ remaining →
      IterationState.size
        (rationalEllipsoidAdaptiveOracleIterate
          consumed initial) ≤ cap) :
    rationalEllipsoidAdaptiveOracleCappedFold.run
        ((cap, initial), clock) =
      (cap, rationalEllipsoidAdaptiveOracleIterate
        clock initial) := by
  apply (cappedThreadFold_run_of_prefixBound
    IterationState unitBitEncoding
    rationalEllipsoidAdaptiveOracleTickProgram
    ((([], []), ([], [])),
      (some (some ()), (([], []), [])))
    initial cap clock ?_).trans
  · simp only [rationalEllipsoidAdaptiveOracleTick_foldWords]
  · intro consumed remaining hsplit
    change IterationState.size
      (foldWords rationalEllipsoidAdaptiveOracleTickProgram.run
        (initial, consumed)) ≤ cap
    rw [rationalEllipsoidAdaptiveOracleTick_foldWords]
    exact hprefix consumed remaining hsplit

end SymPlGH.Complexity.Structured
