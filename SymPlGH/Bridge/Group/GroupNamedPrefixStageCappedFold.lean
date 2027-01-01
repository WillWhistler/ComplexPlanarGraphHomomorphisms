module

public import SymPlGH.Bridge.Group.GroupNamedPrefixStageClientActual
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Capped source-paid prefix-record stage fold

The fixed named stage client consumes one unary index per proper
physical prefix. A supplied unary cap bounds each complete gadget
code. The generic capped host has polynomial runtime for every input;
on actual prefixes within the cap, it returns the exact actual
prefix-record circuit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

namespace GroupNamedActualRecordCore

variable {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)

end GroupNamedActualRecordCore

end SymPlGH.Bridge
