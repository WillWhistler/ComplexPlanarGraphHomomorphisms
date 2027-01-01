module

public import SymPlGH.Source.Numeric.NumericSignedChargeGateRowProgram
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Indexed source-paid gate rows for a signed word

The complete signed word is reversed, then a physical indexed-row
host supplies one generated boundary index per letter. The retained
template table and fresh-variable base determine each raw numeric
gate occurrence. The list traversal is paid by word frames.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericSignedChargeGateRowsProgram.N := natBitEncoding
open NumericSignedChargeGateRowsProgram
abbrev NumericSignedChargeGateRowsProgram.B := boolBitEncoding
abbrev NumericSignedChargeGateRowsProgram.LN := listBitEncoding N
abbrev NumericSignedChargeGateRowsProgram.T := prodBitEncoding N LN
abbrev LT_numericSignedChargeGateRowsProgram := listBitEncoding T
abbrev NumericSignedChargeGateRowsProgram.L := prodBitEncoding N B
abbrev NumericSignedChargeGateRowsProgram.LL := listBitEncoding L
abbrev NumericSignedChargeGateRowsProgram.R := prodBitEncoding LT_numericSignedChargeGateRowsProgram N

/-- Print the raw numeric gate occurrences in the left-multiplying
order of a supplied signed word. -/
noncomputable def numericSignedChargeGateRowsProgram :
    Program ((List (ℕ × List ℕ) × ℕ) × List (ℕ × Bool))
      (List (ℕ × List ℕ))
      (prodBitEncoding R LL) LT_numericSignedChargeGateRowsProgram := by
  let retained : Program _ _ (prodBitEncoding R LL) R :=
    projectFirst R LL
  let word : Program _ _ (prodBitEncoding R LL) LL :=
    projectSecond R LL
  let reversed : Program _ _ (prodBitEncoding R LL) LL :=
    (reverseFramedList L).comp word
  exact (indexedRetainedWordRow
    numericSignedChargeGateRowProgram).comp
      (retained.fanout reversed)

/-- The gate rows program writes one gate row per letter of the reversed word. -/
@[simp] theorem numericSignedChargeGateRowsProgram_run
    (templates : List (ℕ × List ℕ)) (fresh : ℕ)
    (word : List (ℕ × Bool)) :
    numericSignedChargeGateRowsProgram.run
      ((templates, fresh), word) =
      word.reverse.mapIdx fun index letter =>
        let template := templates.getD letter.1 (0, [])
        (template.1, template.2 ++
          if letter.2 then
            [fresh + index + 1, fresh + index]
          else
            [fresh + index, fresh + index + 1]) := by
  simp [numericSignedChargeGateRowsProgram,
    List.mapIdx_eq_ofFn]

end SymPlGH.Source
