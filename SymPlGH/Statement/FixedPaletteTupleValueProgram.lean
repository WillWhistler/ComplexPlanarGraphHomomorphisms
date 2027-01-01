module

public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Costed lookup of a fixed palette value at a physical tuple

The key is a signature label and a list of numeric domain labels.
Every table entry is compiled from the fixed palette into the machine.
The key list includes all tuples of each signature's arity, including
the unique empty tuple at arity zero. A malformed key returns zero.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

abbrev FixedPaletteTupleValueProgram.N := natBitEncoding
open FixedPaletteTupleValueProgram
abbrev FixedPaletteTupleValueProgram.LN := listBitEncoding N
abbrev FixedPaletteTupleValueProgram.Key := prodBitEncoding N LN

/-- All numeric keys in a fixed palette shore. -/
noncomputable def paletteTupleKeys (side : List (Signature P.K d)) :
    List (ℕ × List ℕ) :=
  (List.finRange side.length).flatMap fun label =>
    (Finset.univ : Finset (Fin (side.get label).arity → Fin d)).toList.map
      fun tuple => (label.val, List.ofFn fun port => (tuple port).val)

/-- The exact palette value at a represented numeric tuple. The
existential reconstruction is evaluated only while compiling the
fixed finite table, not by the runtime machine. -/
noncomputable def paletteTupleValue
    (side : List (Signature P.K d))
    (label : ℕ) (tuple : List ℕ) : P.K :=
  if hlabel : label < side.length then
    let signature := side.get ⟨label, hlabel⟩
    if htuple : ∃ states : Fin signature.arity → Fin d,
        List.ofFn (fun port => (states port).val) = tuple then
      signature.table (Classical.choose htuple)
    else 0
  else 0

/-- A fixed table search on a source-paid key. -/
noncomputable def Presentation.paletteTupleValueProgram
    (side : List (Signature P.K d)) :
    Program (ℕ × List ℕ) P.K Key P.bitEncoding :=
  fixedFiniteValueTableProgram Key P.bitEncoding
    (paletteTupleKeys P side)
    (fun key => paletteTupleValue P side key.1 key.2) 0

end SymPlGH.Statement
