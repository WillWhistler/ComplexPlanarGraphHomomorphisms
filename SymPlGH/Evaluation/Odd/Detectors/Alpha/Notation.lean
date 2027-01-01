module

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Detectors/Alpha`

Notations that several files of `SymPlGH/Evaluation/Odd/Detectors/Alpha` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation`; a file opens with `open scoped` exactly the ones it
uses, at the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation.FL

set_option hygiene false in
/-- `FL` abbreviates `liftFamily real ru X hru fix hut law`. -/
scoped notation "FL" => liftFamily real ru X hru fix hut law

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation.FL

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation.XsL

set_option hygiene false in
/-- `XsL` abbreviates `liftXs real ru X hru fix hut law`. -/
scoped notation "XsL" => liftXs real ru X hru fix hut law

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation.XsL

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation.RL

set_option hygiene false in
/-- `RL` abbreviates `liftDetectorRanges real ru X hru fix hut law symm`. -/
scoped notation "RL" => liftDetectorRanges real ru X hru fix hut law symm

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation.RL

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation.E

set_option hygiene false in
/-- `E` abbreviates `Mat_.embedding (AWords (lobj X))`. -/
scoped notation "E" => Mat_.embedding (AWords (lobj X))

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation.E
