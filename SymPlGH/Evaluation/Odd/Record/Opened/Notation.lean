module

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Opened`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Opened` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at
the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.cw_opened

set_option hygiene false in
/-- `cw` abbreviates a term built from `chargeWord`. -/
scoped notation "cw" => chargeWord (FramedCyclicPresentation.localPalette D period) period
  (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)

end SymPlGH.Evaluation.Odd.Record.Notation.cw_opened

namespace SymPlGH.Evaluation.Odd.Record.Notation.chL

set_option hygiene false in
/-- `chL` abbreviates a term built from `chargeLetter`. -/
scoped notation "chL" => chargeLetter (FramedCyclicPresentation.localPalette D period) period
  (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)

end SymPlGH.Evaluation.Odd.Record.Notation.chL
