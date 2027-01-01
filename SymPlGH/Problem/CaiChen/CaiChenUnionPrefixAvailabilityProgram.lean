module

public import SymPlGH.Problem.CaiChen.CaiChenPrefixExtensionProgram
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Prefix availability across a physical family of Mal'tsev frames

Each constituent frame is pinned to the requested ordered prefix by
the source-paid prefix-extension program. A framed-list map
tests every constituent, and a Boolean fold decides whether any
constituent has a complete extension. The constituent frames remain
explicit input resources.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

abbrev Row_caiChenUnionPrefixAvailabilityProgram (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
abbrev Rows_caiChenUnionPrefixAvailabilityProgram (d : ℕ) :=
  listBitEncoding (Row_caiChenUnionPrefixAvailabilityProgram d)
abbrev Markers_caiChenUnionPrefixAvailabilityProgram :=
  listBitEncoding unitBitEncoding
abbrev State_caiChenUnionPrefixAvailabilityProgram (d : ℕ) :=
  List Unit × List (List (Fin d))
abbrev CaiChenUnionPrefixAvailabilityProgram.StateEncoding (d : ℕ) :=
  prodBitEncoding Markers_caiChenUnionPrefixAvailabilityProgram (Rows_caiChenUnionPrefixAvailabilityProgram d)
open CaiChenUnionPrefixAvailabilityProgram
abbrev Input_caiChenUnionPrefixAvailabilityProgram (d : ℕ) :=
  prodBitEncoding (Row_caiChenUnionPrefixAvailabilityProgram d)
    (listBitEncoding (StateEncoding d))

/-- Test every supplied constituent frame, retaining the same
physical prefix throughout the framed-list sweep. -/
noncomputable def unionPrefixAvailabilityProgram
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List (Fin d) × List (State_caiChenUnionPrefixAvailabilityProgram d)) Bool
      (Input_caiChenUnionPrefixAvailabilityProgram d) boolBitEncoding := by
  let R := Row_caiChenUnionPrefixAvailabilityProgram d
  let S := StateEncoding d
  let client : Program
      (List (Fin d) × State_caiChenUnionPrefixAvailabilityProgram d) Bool
      (prodBitEncoding R S) boolBitEncoding :=
    (optionIsSome R).comp
      ((prefixExtensionProgram d fallback operation).comp
        (swapProduct R S))
  exact anyBoolFramedListProgram.comp
    (retainedWordRow client)

/-- The availability test checks whether some state admits the prefix. -/
@[simp] theorem unionPrefixAvailabilityProgram_run
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pre : List (Fin d))
    (states : List (State_caiChenUnionPrefixAvailabilityProgram d)) :
    (unionPrefixAvailabilityProgram d fallback
      operation).run (pre, states) =
      anyBoolFramedListProgram.run
        (states.map fun state =>
          ((prefixExtensionProgram d fallback
            operation).run (state, pre)).isSome) := by
  rfl

end SymPlGH.Problem.CaiChen
