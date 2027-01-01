module

public import SymPlGH.Statement.ScalarLedgerPrograms
public import SymPlGH.Complexity.Structured.IntegerListSum

/-!
# Multiply a framed list of scalar ledgers

Read the fixed torsion phase by a finite state fold. Sum each signed
exponent with binary integer addition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.UnitEquation

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "T" => CommGroup.torsion G
local notation "P" => finiteTypeBitEncoding T
local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "W" => integerVectorEncoding k

def phaseMultiply : Program (T × T) T (prodBitEncoding P P) P :=
  ofFiniteDomain (prodBitEncoding P P) P fun ab => ab.1 * ab.2

theorem phase_prefix_size :
    IntermediateStateSizeBound P P (phaseMultiply (G := G)).run
      (monomialMajorant (∑ t : T, (P).size t) 0) := by
  intro phase entries consumed remaining split
  simp only [monomialMajorant_eval,pow_zero,mul_one]
  exact finiteTypeBitEncoding_size_le_uniform T _

def phaseListProduct : Program (List T) T (listBitEncoding P) P :=
  (threadedListFold P P phaseMultiply (∑ t : T, (P).size t) 0 phase_prefix_size).comp
    ((constant (listBitEncoding P) P 1).fanout (Program.identity (listBitEncoding P)))

/-- Keep exponents in their signed integer encoding throughout. -/
def scalarLedgerListProductProgram : Program (List E) E (listBitEncoding L) L := by
  let phases := phaseListProduct.comp (mapFramedList (projectFirst P (W)))
  let exponents := vectorFixedIntegerPrograms (listBitEncoding L) k fun i =>
    integerListSum.comp (mapFramedList ((integerVectorGet k i).comp (projectSecond P (W))))
  exact phases.fanout exponents

end SymPlGH.UnitEquation
