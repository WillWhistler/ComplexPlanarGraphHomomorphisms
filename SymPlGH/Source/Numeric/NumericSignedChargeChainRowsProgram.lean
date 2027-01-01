module

public import SymPlGH.Source.Numeric.NumericSignedChargeGateRowsProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Natural

/-!
# Complete source-paid signed charge chain rows

The numeric compiler prints an equality row for the initial chain
value, one left-gate row per signed letter in reverse order, and an
equality row for the final value. Fresh boundary variables occupy
the consecutive interval from `fresh` through
`fresh + word.length`. Every loop is paid by a supplied word or row.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericSignedChargeChainRowsProgram.N := natBitEncoding
open NumericSignedChargeChainRowsProgram
abbrev NumericSignedChargeChainRowsProgram.B := boolBitEncoding
abbrev NumericSignedChargeChainRowsProgram.LN := listBitEncoding N
abbrev NumericSignedChargeChainRowsProgram.T := prodBitEncoding N LN
abbrev LT_numericSignedChargeChainRowsProgram := listBitEncoding T
abbrev NumericSignedChargeChainRowsProgram.L := prodBitEncoding N B
abbrev NumericSignedChargeChainRowsProgram.LL := listBitEncoding L
abbrev NumericSignedChargeChainRowsProgram.R := prodBitEncoding LT_numericSignedChargeChainRowsProgram N
abbrev NumericSignedChargeChainRowsProgram.E := prodBitEncoding N (prodBitEncoding N N)
abbrev NumericSignedChargeChainRowsProgram.Tail := prodBitEncoding LL E
abbrev NumericSignedChargeChainRowsProgram.I := prodBitEncoding R Tail
abbrev NumericSignedChargeChainRowsProgram.Input :=
  (List (ℕ × List ℕ) × ℕ) ×
    (List (ℕ × Bool) × (ℕ × (ℕ × ℕ)))

/-- Print the two equality rows and every signed charge gate row as
canonical numeric constraint-occurrence fields. -/
noncomputable def numericSignedChargeChainRowsProgram :
    Program Input (List (ℕ × List ℕ)) I LT_numericSignedChargeChainRowsProgram := by
  let retained : Program _ _ I R :=
    projectFirst R Tail
  let tail : Program _ _ I Tail :=
    projectSecond R Tail
  let word : Program _ _ I LL :=
    (projectFirst LL E).comp tail
  let endpoints : Program _ _ I E :=
    (projectSecond LL E).comp tail
  let equalityLabel : Program _ _ I N :=
    (projectFirst N (prodBitEncoding N N)).comp endpoints
  let startTarget : Program _ _ I (prodBitEncoding N N) :=
    (projectSecond N (prodBitEncoding N N)).comp endpoints
  let start : Program _ _ I N :=
    (projectFirst N N).comp startTarget
  let target : Program _ _ I N :=
    (projectSecond N N).comp startTarget
  let fresh : Program _ _ I N :=
    (projectSecond LT_numericSignedChargeChainRowsProgram N).comp retained
  let wordLength : Program _ _ I N :=
    (lengthFramedList L).comp word
  let last : Program _ _ I N :=
    add.comp (fresh.fanout wordLength)
  let startScope : Program _ _ I LN :=
    (appendSingletonFramedList N).comp
      (((singletonFramedList N).comp start).fanout fresh)
  let endScope : Program _ _ I LN :=
    (appendSingletonFramedList N).comp
      (((singletonFramedList N).comp last).fanout target)
  let startRow : Program _ _ I T :=
    equalityLabel.fanout startScope
  let endRow : Program _ _ I T :=
    equalityLabel.fanout endScope
  let gates : Program _ _ I LT_numericSignedChargeChainRowsProgram :=
    numericSignedChargeGateRowsProgram.comp
      (retained.fanout word)
  let firstRows : Program _ _ I LT_numericSignedChargeChainRowsProgram :=
    (appendFramedList T).comp
      (((singletonFramedList T).comp startRow).fanout gates)
  exact (appendFramedList T).comp
    (firstRows.fanout
      ((singletonFramedList T).comp endRow))

/-- The chain rows are an equality from the start to the first fresh variable, one gate per
    reversed letter between consecutive fresh variables with orientation by the sign, and an
    equality to the target. -/
@[simp] theorem numericSignedChargeChainRowsProgram_run
    (templates : List (ℕ × List ℕ))
    (fresh equalityLabel start target : ℕ)
    (word : List (ℕ × Bool)) :
    numericSignedChargeChainRowsProgram.run
      ((templates, fresh),
        (word, (equalityLabel, (start, target)))) =
      (equalityLabel, [start, fresh]) ::
        (word.reverse.mapIdx fun index letter =>
          let template := templates.getD letter.1 (0, [])
          (template.1, template.2 ++
            if letter.2 then
              [fresh + index + 1, fresh + index]
            else
              [fresh + index, fresh + index + 1])) ++
        [(equalityLabel, [fresh + word.length, target])] := by
  simp [numericSignedChargeChainRowsProgram]

end SymPlGH.Source
