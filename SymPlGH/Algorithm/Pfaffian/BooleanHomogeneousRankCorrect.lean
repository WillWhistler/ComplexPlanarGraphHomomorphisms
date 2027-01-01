module

public import SymPlGH.Algorithm.Pfaffian.BooleanHomogeneousBasisProgram
public import SymPlGH.Algorithm.Pfaffian.BooleanGramFieldSemantics
public import SymPlGH.Algorithm.Pfaffian.BooleanParityRowSystemFreeAssignmentEquiv
public import SymPlGH.Complexity.Structured.BooleanAlternatingPivot

/-!
# Homogeneous Boolean pivot count and matrix rank

The parity solver's free columns count the kernel of a `ZMod 2` matrix.
Cardinality of finite vector spaces then identifies its occupied pivot
slots with the field-matrix rank.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

noncomputable section

noncomputable instance : AddCommGroup (ZMod 2) :=
  (ZMod.instField 2).toDivisionRing.toAddCommGroup

end
end SymPlGH.Algorithm.Pfaffian
