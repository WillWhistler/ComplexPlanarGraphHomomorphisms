module

public import SymPlGH.Problem.Native.NativePassageLedgerProgram

/-!
# Match the costed passage tape to the literal signed words

The two shore controls and the fixed letter menu certify their field
units once. Every printed successor row then uses exactly its own
earlier operands.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Complexity.TM2ThreadedListFold

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "T" => NativePassageFactors E

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}

variable (left : CheckerboardEncoderControl R false lc embed) (right : CheckerboardEncoderControl R true rc embed)
  (evaluate : ScalarLedger G k →* P.field.Kˣ) (leftUnit rightUnit : ScalarLedger G k)
  (leftRead : evaluate leftUnit = left.wireScale) (rightRead : evaluate rightUnit = right.wireScale)
  (letter : ℕ → NativeSourceOneSegment source one) (menu : List (NativePassageFactors (ScalarLedger G k)))
  (reads : ∀ a : ℕ, NativePassageFactors.map evaluate (menu[a]?.getD (1,(leftUnit,rightUnit))) =
    (letter a).fieldFactors)

end SymPlGH.Record
