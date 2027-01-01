module

public import SymPlGH.Problem.Native.NativeWhiteBigonPaidPassage
public import SymPlGH.Statement.ScalarLedgerBitBounds

/-!
# Pay the paired white-bigon passage in the field ledger

The original packet projector and the two original reverse
passage coefficients are read at their live word address.
The two physical host projectors have their fixed coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The projector, left reverse passage and right reverse passage
factors, in that order, of the same original signed word. -/
abbrev WhiteBigonWordFactors (G : Type) [CommGroup G] (k : ℕ) :=
  ScalarLedger G k × (ScalarLedger G k × ScalarLedger G k)

/-- The bit encoding of `WhiteBigonWordFactors G k`. -/
abbrev whiteBigonWordFactorsBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (WhiteBigonWordFactors G k) :=
  prodBitEncoding (scalarLedgerBits G k) (prodBitEncoding (scalarLedgerBits G k) (scalarLedgerBits G k))

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "Input" => WhiteBigonWordFactors G k
local notation "I" => whiteBigonWordFactorsBits G k

/-- Compute the native host payment without expanding any
power in the value field. -/
def whiteBigonNativePaymentProgram (mirror : E →* E) (left right : E) : Program Input E I L :=
  let word := projectFirst L (prodBitEncoding L L)
  let gates := projectSecond L (prodBitEncoding L L)
  let first := (projectFirst L L).comp gates
  let second := (projectSecond L L).comp gates
  let l := constant I L left
  let r := constant I L right
  (ledgerHomProgram mirror).comp (fixedLedgerProduct I [word,l,r,l,second,first,r])

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {C X T : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
  {lc rc : C ↪ Fin l ⊕ Fin r}
  {source : T → PlacedCheckerboardSource R false true lc rc embed} {a b : T}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

end SymPlGH.Record
