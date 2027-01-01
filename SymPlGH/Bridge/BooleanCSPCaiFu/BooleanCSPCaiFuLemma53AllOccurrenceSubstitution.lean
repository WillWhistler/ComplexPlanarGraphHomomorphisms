module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53TwoMarkedDiagonal
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTwoPinDoubleDisequality
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredAdjacentPath
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedEQcResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53OrderedTables
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution

/-!
# Paid all-occurrence removal of the two Lemma 5.3 mates

For a fixed bounded parity palette, the actual physical middle and
nonadjacent pair flips supply both ordered four-port tables. The
generic fixed-palette substitution compiler replaces every occurrence
of each mate, in two costed planar query stages. The bound is fixed
for this theorem; no input-dependent finite palette is asserted.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact

noncomputable section

variable (P : Presentation 2) (maxArity : ℕ)
variable (hmax : 2 ≤ maxArity)

abbrev boundedPresentation : Presentation 2 :=
  caiFuBoundedEQcPresentation (caiFuLemma53TwoMarked P) maxArity

/-- The signature of the table with its middle pair flipped. -/
def caiFuLemma53MiddleSignature (table : (Fin 4 → Fin 2) → P.K) :
    Statement.Signature P.K 2 :=
  caiFuFourTableSignature (caiFuFourMiddlePairFlippedTable 1 table)

/-- The signature of the table with its second pair flipped. -/
def caiFuLemma53SecondSignature (table : (Fin 4 → Fin 2) → P.K) :
    Statement.Signature P.K 2 :=
  caiFuFourTableSignature (caiFuFourSecondPairFlippedTable 1 table)

/-- The exact source presentation names both selected mates in order,
after the genuine right EQ₂ and δ11 marks. -/
def caiFuLemma53TwoMatesPresentation
    (table : (Fin 4 → Fin 2) → P.K) : Presentation 2 :=
  ((boundedPresentation P maxArity).extend []
    [caiFuLemma53MiddleSignature P table]).extend []
    [caiFuLemma53SecondSignature P table]

end

end SymPlGH.Bridge
