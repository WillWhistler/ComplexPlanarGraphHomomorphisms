module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagPhysicalNumbering
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeTupleTable
public import SymPlGH.Bridge.Rational.RationalNetworkFlagCupSolverFinite
public import SymPlGH.Diagram.CodeRawBackedEncoding
public import SymPlGH.Core.Finite.FiniteNetworkPairComplex
public import Mathlib.Tactic
/-!
# Physical source and packet bounds for the flag cup LP

The input word carries a closed numeric shape, one physical marker per
label, and one reduced-domain tuple record `(vertex, local labels)` per
allowed tuple. The word does not contain semantic `Fintype.equivFin`
indices. The numbered cup packet has explicit lengths and polynomial
combinatorial bounds; a dense admissible-triangle printer and its
standard-TM2 cost certificate are not part of this file.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Core SymPlGH.Diagram

variable {v wires n labels corners : ℕ}

/-- The input's tuple list is the reduced domain: each record names
its occurrence and gives labels in that occurrence's ordered port
order. A zero label count is represented by an empty marker list. -/
abbrev FiniteNetworkFlagRawInput :=
  ShapeCode × (List Unit × List (ℕ × List ℕ))

/-- Self-delimiting physical bits of the closed shape, label markers,
and reduced tuple records. -/
def finiteNetworkFlagRawInputEncoding :
    BitEncoding FiniteNetworkFlagRawInput :=
  prodBitEncoding ShapeCode.rawBackedBitEncoding
    (prodBitEncoding (listBitEncoding unitBitEncoding)
      (listBitEncoding (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding))))

/-- The exact source word shape produced from a typed finite tuple
table. Only labels of the tuple's own occurrence are printed. -/
def finiteNetworkFlagRawOfTable
    {code : ShapeCode} {hwell : code.WellFormed}
    {hclosed : code.boundaryCount = 0}
    (T : FiniteNetworkClosedShapeTupleTable
      code hwell hclosed n labels) :
    FiniteNetworkFlagRawInput :=
  (code,
    (List.replicate labels (),
      List.ofFn fun tuple : Fin n =>
        ((T.tupleOccurrence tuple).val,
          List.ofFn fun port : Fin
              (code.arity (T.tupleOccurrence tuple)) =>
            (T.portLabel (T.tupleOccurrence tuple) port tuple).val)))

/-- The raw table has one entry per label. -/
@[simp] theorem finiteNetworkFlagRawOfTable_labelCount
    {code : ShapeCode} {hwell : code.WellFormed}
    {hclosed : code.boundaryCount = 0}
    (T : FiniteNetworkClosedShapeTupleTable
      code hwell hclosed n labels) :
    (finiteNetworkFlagRawOfTable T).2.1.length = labels := by
  simp [finiteNetworkFlagRawOfTable]

/-- The raw table has one entry per tuple. -/
@[simp] theorem finiteNetworkFlagRawOfTable_tupleCount
    {code : ShapeCode} {hwell : code.WellFormed}
    {hclosed : code.boundaryCount = 0}
    (T : FiniteNetworkClosedShapeTupleTable
      code hwell hclosed n labels) :
    (finiteNetworkFlagRawOfTable T).2.2.length = n := by
  simp [finiteNetworkFlagRawOfTable]

end SymPlGH.Bridge
