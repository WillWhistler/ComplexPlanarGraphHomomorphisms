module

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Turned`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Turned` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation`; a file opens with `open scoped` exactly the ones
it uses, at the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.ρB_B_etc

set_option hygiene false in
/-- `rB b` abbreviates `wordRd laws (p b)`. -/
scoped notation "rB" b:max => wordRd laws (p b)

set_option hygiene false in
/-- `vB b` abbreviates `wordRd laws (oadj laws (q b))`. -/
scoped notation "vB" b:max => wordRd laws (oadj laws (q b))

set_option hygiene false in
/-- `λB b` abbreviates `algLeftAct (midEnd laws d hdd).leftAct (wordRd laws (F b))`. -/
scoped notation "λB" b:max => algLeftAct (midEnd laws d hdd).leftAct (wordRd laws (F b))

set_option hygiene false in
/-- `ρB b` abbreviates `algRightAct (midEnd laws d hdd).rightAct (wordRd laws (F b))`. -/
scoped notation "ρB" b:max => algRightAct (midEnd laws d hdd).rightAct (wordRd laws (F b))

end SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.ρB_B_etc

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.bw

set_option hygiene false in
/-- `bw` abbreviates `[d, R.dual d, d, R.dual d]`. -/
scoped notation "bw" => [d, R.dual d, d, R.dual d]

end SymPlGH.Evaluation.Odd.Record.RecordDatum.Notation.bw
