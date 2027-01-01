module

public import SymPlGH.Bridge.Rational.RationalNormalizedPhysicalSupportDecision
public import SymPlGH.Complexity.Structured.RationalNormalizedUnshiftProgram
public import SymPlGH.Complexity.Structured.RationalExplicitSupportAverageProgram
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Costed average of physical shifted-coordinate witnesses

The raw rational system and its column markers determine one canonical
source-relative threshold. Each present option at physical position
`j` is inverse-shifted at `j`; an absent option uses the supplied base
vector. The base and all slot vectors are averaged at equal weight.
Every traversal is paid for by physical option or base-vector frames.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev Q_rationalNormalizedShiftedWitnessAverageProgram := ratBitEncoding
abbrev QL_rationalNormalizedShiftedWitnessAverageProgram := listBitEncoding Q_rationalNormalizedShiftedWitnessAverageProgram
abbrev QLL_rationalNormalizedShiftedWitnessAverageProgram := listBitEncoding QL_rationalNormalizedShiftedWitnessAverageProgram
abbrev UL_rationalNormalizedShiftedWitnessAverageProgram := listBitEncoding unitBitEncoding
abbrev N_rationalNormalizedShiftedWitnessAverageProgram := natBitEncoding
abbrev System_rationalNormalizedShiftedWitnessAverageProgram := prodBitEncoding QLL_rationalNormalizedShiftedWitnessAverageProgram QL_rationalNormalizedShiftedWitnessAverageProgram
abbrev Raw_rationalNormalizedShiftedWitnessAverageProgram := prodBitEncoding System_rationalNormalizedShiftedWitnessAverageProgram UL_rationalNormalizedShiftedWitnessAverageProgram
abbrev RationalNormalizedShiftedWitnessAverageProgram.Context := prodBitEncoding Raw_rationalNormalizedShiftedWitnessAverageProgram QL_rationalNormalizedShiftedWitnessAverageProgram
open RationalNormalizedShiftedWitnessAverageProgram
abbrev RationalNormalizedShiftedWitnessAverageProgram.OptionalVector := optionBitEncoding QL_rationalNormalizedShiftedWitnessAverageProgram
abbrev OptionalVectors := listBitEncoding OptionalVector
abbrev Input_rationalNormalizedShiftedWitnessAverageProgram := prodBitEncoding Context OptionalVectors
abbrev Retained_rationalNormalizedShiftedWitnessAverageProgram := prodBitEncoding Q_rationalNormalizedShiftedWitnessAverageProgram QL_rationalNormalizedShiftedWitnessAverageProgram
abbrev Indexed_rationalNormalizedShiftedWitnessAverageProgram := prodBitEncoding N_rationalNormalizedShiftedWitnessAverageProgram OptionalVector
abbrev CellInput_rationalNormalizedShiftedWitnessAverageProgram := prodBitEncoding Retained_rationalNormalizedShiftedWitnessAverageProgram Indexed_rationalNormalizedShiftedWitnessAverageProgram

/-- Convert one optional shifted witness to an original-system
witness, or use the feasible base vector when the option is absent. -/
noncomputable def rationalNormalizedShiftedWitnessSlotProgram :
    Program ((ℚ × List ℚ) × (ℕ × Option (List ℚ)))
      (List ℚ) CellInput_rationalNormalizedShiftedWitnessAverageProgram QL_rationalNormalizedShiftedWitnessAverageProgram := by
  let retained := projectFirst Retained_rationalNormalizedShiftedWitnessAverageProgram Indexed_rationalNormalizedShiftedWitnessAverageProgram
  let indexed := projectSecond Retained_rationalNormalizedShiftedWitnessAverageProgram Indexed_rationalNormalizedShiftedWitnessAverageProgram
  let delta := (projectFirst Q_rationalNormalizedShiftedWitnessAverageProgram QL_rationalNormalizedShiftedWitnessAverageProgram).comp retained
  let base := (projectSecond Q_rationalNormalizedShiftedWitnessAverageProgram QL_rationalNormalizedShiftedWitnessAverageProgram).comp retained
  let index := (projectFirst N_rationalNormalizedShiftedWitnessAverageProgram OptionalVector).comp indexed
  let option := (projectSecond N_rationalNormalizedShiftedWitnessAverageProgram OptionalVector).comp indexed
  let present := (optionIsSome QL_rationalNormalizedShiftedWitnessAverageProgram).comp option
  let payload := (optionGetD QL_rationalNormalizedShiftedWitnessAverageProgram []).comp option
  let shifted := rationalNormalizedUnshiftProgram.comp
    ((delta.fanout index).fanout payload)
  exact (selectByBool QL_rationalNormalizedShiftedWitnessAverageProgram).comp
    (present.fanout (shifted.fanout base))

/-- The witness slot program computes one slot of the average. -/
@[simp] theorem rationalNormalizedShiftedWitnessSlotProgram_run
    (delta : ℚ) (base : List ℚ) (index : ℕ)
    (option : Option (List ℚ)) :
    rationalNormalizedShiftedWitnessSlotProgram.run
      ((delta, base), (index, option)) =
      (option.map fun y =>
        rationalNormalizedUnshiftProgram.run
          ((delta, index), y)).getD base := by
  cases option <;>
    simp [rationalNormalizedShiftedWitnessSlotProgram]

/-- Inverse-shift each present physical slot at the canonical source
gap, substitute the base for absent slots, and average all slots with
the base vector. -/
noncomputable def rationalNormalizedShiftedWitnessAverageProgram :
    Program ((((List (List ℚ) × List ℚ) × List Unit) ×
      List ℚ) × List (Option (List ℚ)))
      (List ℚ) Input_rationalNormalizedShiftedWitnessAverageProgram QL_rationalNormalizedShiftedWitnessAverageProgram := by
  let context := projectFirst Context OptionalVectors
  let options := projectSecond Context OptionalVectors
  let raw := (projectFirst Raw_rationalNormalizedShiftedWitnessAverageProgram QL_rationalNormalizedShiftedWitnessAverageProgram).comp context
  let base := (projectSecond Raw_rationalNormalizedShiftedWitnessAverageProgram QL_rationalNormalizedShiftedWitnessAverageProgram).comp context
  let system := (projectFirst System_rationalNormalizedShiftedWitnessAverageProgram UL_rationalNormalizedShiftedWitnessAverageProgram).comp raw
  let markers := (projectSecond System_rationalNormalizedShiftedWitnessAverageProgram UL_rationalNormalizedShiftedWitnessAverageProgram).comp raw
  let emptyRows := constant Input_rationalNormalizedShiftedWitnessAverageProgram QLL_rationalNormalizedShiftedWitnessAverageProgram []
  let delta := rationalNormalizedJoinedGapProgram.comp
    (system.fanout (emptyRows.fanout markers))
  let slotVectors :=
    (indexedRetainedWordRow
      rationalNormalizedShiftedWitnessSlotProgram).comp
        ((delta.fanout base).fanout options)
  exact rationalExplicitSupportAverageProgram.comp
    (base.fanout slotVectors)

/-- The witness average program averages the shifted witnesses. -/
@[simp] theorem rationalNormalizedShiftedWitnessAverageProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) (base : List ℚ)
    (options : List (Option (List ℚ))) :
    rationalNormalizedShiftedWitnessAverageProgram.run
      ((((rows, rhs), markers), base), options) =
      rationalExplicitSupportAverageProgram.run
        (base,
          options.mapIdx fun index option =>
            (option.map fun y =>
              rationalNormalizedUnshiftProgram.run
                ((rationalNormalizedJoinedGapProgram.run
                  ((rows, rhs), ([], markers)), index), y)).getD base) := by
  simp [rationalNormalizedShiftedWitnessAverageProgram]

end SymPlGH.Bridge
