module

public import SymPlGH.Even.Direct.Network

/-!
# The macro size of a drawing

See Lemma 14.23. The macro
size of a drawing counts its nodes and their ports (`Macro.macroSize`). A move adds boundedly many of them for every
physical node and decoder it passes, and a fusion replaces the nodes and the internal ports of its disk by one owner
on the boundary, which lowers it; so the macro size is counted apart from the measure of the state, whose growth by a
fusion it bounds.
-/

@[expose] public section

namespace SymPlGH.Record.Direct

/-- **The macro size of a drawing**: its nodes and their ports. -/
def Macro.macroSize (m : Macro) : ℕ := m.2.2.length + (m.2.2.map fun v => v.2.length).sum

end SymPlGH.Record.Direct
