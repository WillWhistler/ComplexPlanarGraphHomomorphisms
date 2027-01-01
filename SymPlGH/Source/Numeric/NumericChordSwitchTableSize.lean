module

public import SymPlGH.Source.Numeric.NumericChordSwitchRoundProgram
public import Mathlib.Tactic.Linarith

/-!
# Size of the printed pairing on a fixed shape

All complete mate tables on the same shape have the same row lengths.
Each stored index stays below the corresponding finite carrier size.
A monomial in the initial bit length therefore bounds every printed
pairing reached by an addressed switch.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev LN := listBitEncoding N
private abbrev LLN := listBitEncoding LN
private abbrev Tables := numericChordSwitchTablesBits

end SymPlGH.Source
