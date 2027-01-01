module

public import SymPlGH.Source.Numeric.NumericInverseChargeBlocksProgram
public import SymPlGH.Complexity.Structured.NumericSelectedChild
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Source-paid signed charge word of a physical row prefix

The row prefix is selected by a supplied numeric count. Its selected
child identifiers are read from the physical pairing, vertex-ID,
selected-parent-dart and root tables. Their positive symbolic words
are read from the retained word table, reversed, marked inverse and
concatenated in physical row order.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericPrefixChargeWordProgram := natBitEncoding
abbrev LN_numericPrefixChargeWordProgram := listBitEncoding N_numericPrefixChargeWordProgram
abbrev NumericPrefixChargeWordProgram.LLN := listBitEncoding LN_numericPrefixChargeWordProgram
open NumericPrefixChargeWordProgram
abbrev NumericPrefixChargeWordProgram.B := boolBitEncoding
abbrev NumericPrefixChargeWordProgram.Pair := prodBitEncoding N_numericPrefixChargeWordProgram B
abbrev NumericPrefixChargeWordProgram.LP := listBitEncoding Pair
abbrev NumericPrefixChargeWordProgram.Context := (List ℕ × List ℕ) × (List ℕ × ℕ)
abbrev NumericPrefixChargeWordProgram.ContextEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPrefixChargeWordProgram LN_numericPrefixChargeWordProgram)
    (prodBitEncoding LN_numericPrefixChargeWordProgram N_numericPrefixChargeWordProgram)
abbrev NumericPrefixChargeWordProgram.Input :=
  (List (List ℕ) × Context) × (ℕ × List ℕ)
abbrev InputEncoding_numericPrefixChargeWordProgram :=
  prodBitEncoding (prodBitEncoding LLN ContextEncoding)
    (prodBitEncoding N_numericPrefixChargeWordProgram LN_numericPrefixChargeWordProgram)

/-- A standard-TM2 compiler for the signed symbolic charge word of
one physical front-row prefix. -/
noncomputable def numericPrefixChargeWordProgram :
    Program Input (List (ℕ × Bool)) InputEncoding_numericPrefixChargeWordProgram LP := by
  let head : Program _ _ InputEncoding_numericPrefixChargeWordProgram
      (prodBitEncoding LLN ContextEncoding) :=
    projectFirst (prodBitEncoding LLN ContextEncoding)
      (prodBitEncoding N_numericPrefixChargeWordProgram LN_numericPrefixChargeWordProgram)
  let tail : Program _ _ InputEncoding_numericPrefixChargeWordProgram
      (prodBitEncoding N_numericPrefixChargeWordProgram LN_numericPrefixChargeWordProgram) :=
    projectSecond (prodBitEncoding LLN ContextEncoding)
      (prodBitEncoding N_numericPrefixChargeWordProgram LN_numericPrefixChargeWordProgram)
  let table : Program _ _ InputEncoding_numericPrefixChargeWordProgram LLN :=
    (projectFirst LLN ContextEncoding).comp head
  let context : Program _ _ InputEncoding_numericPrefixChargeWordProgram ContextEncoding :=
    (projectSecond LLN ContextEncoding).comp head
  let frontPrefix : Program _ _ InputEncoding_numericPrefixChargeWordProgram LN_numericPrefixChargeWordProgram :=
    (takeFramedList N_numericPrefixChargeWordProgram).comp tail
  let children : Program _ _ InputEncoding_numericPrefixChargeWordProgram LN_numericPrefixChargeWordProgram :=
    numericSelectedChildrenOnRowProgram.comp
      (context.fanout frontPrefix)
  exact numericInverseChargeBlocksProgram.comp
    (table.fanout children)

/-- The prefix charge word concatenates the inverted reversed words of the selected children among
    the first darts of the front row. -/
@[simp] theorem numericPrefixChargeWordProgram_run
    (table : List (List ℕ)) (context : Context)
    (count : ℕ) (frontRow : List ℕ) :
    numericPrefixChargeWordProgram.run
      ((table, context), (count, frontRow)) =
      ((frontRow.take count).filterMap
        (fun dart => numericSelectedChildAt (context, dart))).flatMap
          (fun child =>
            (table.getD child []).reverse.map
              (fun letter => (letter, true))) := by
  simp [numericPrefixChargeWordProgram]

end SymPlGH.Source
