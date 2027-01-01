module

/-!
# Shared notations of `SymPlGH/Evaluation/Ordinary/Palette`

Notations that several files of `SymPlGH/Evaluation/Ordinary/Palette` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Ordinary.Palette.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place
where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Ordinary.Palette.Notation.αA

set_option hygiene false in
/-- `αA` abbreviates `(Word.letter (some CompiledLetter.even : PLetter L.period))`. -/
scoped notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

end SymPlGH.Evaluation.Ordinary.Palette.Notation.αA

namespace SymPlGH.Evaluation.Ordinary.Palette.Notation.bS

set_option hygiene false in
/-- `bS` abbreviates a term built from `neutralExtrasHB`. -/
scoped notation "bS" => neutralExtrasHB P words Kc hG char G hZ (stateNeutralObj P words Kc hG char G hsa)
  (stateNeutralObj_homogeneous hsa)

end SymPlGH.Evaluation.Ordinary.Palette.Notation.bS

namespace SymPlGH.Evaluation.Ordinary.Palette.Notation.tS

set_option hygiene false in
/-- `tS` abbreviates a term built from `stateCutExtrasHB_transparent`. -/
scoped notation "tS" => stateCutExtrasHB_transparent P words Kc hG char G τ hZ hJ
  (stateNeutralObj P words Kc hG char G hsa) (stateNeutralObj_homogeneous hsa)

end SymPlGH.Evaluation.Ordinary.Palette.Notation.tS

namespace SymPlGH.Evaluation.Ordinary.Palette.Notation.bN

set_option hygiene false in
open scoped «bS» «tS» in
/-- `bN` abbreviates `readingCutHB Kf passageUnitary N S (bS) (tS)`. -/
scoped notation "bN" => readingCutHB Kf passageUnitary N S (bS) (tS)

end SymPlGH.Evaluation.Ordinary.Palette.Notation.bN
