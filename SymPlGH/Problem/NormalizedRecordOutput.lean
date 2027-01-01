module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixOutputSize
public import SymPlGH.Statement.FieldSizedLedgerValue
public import SymPlGH.Statement.FieldLedgerEquality
public import SymPlGH.Problem.ProbeCompressedRead
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
/-!
# Recover the graph value from its normalized record sum

The ordinary correction and normalized sum multiply the phase of
the reference ledger. The original graph pays for the remaining
free powers in the final output.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.UnitEquation SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped NumberField Matrix Classical

noncomputable section

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {d k q : ℕ} {Input : Type}
variable (P : SymPlGH.Statement.Presentation d) (bits : BitEncoding Input)

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k

/-- The program scaling the record ledger. -/
def scaledRecordLedgerProgram (evaluate : E →* P.Kˣ)
    (base : Program Input E bits L)
    (correction sum : Program Input P.K bits P.bitEncoding) :
    Program Input (FieldLedgerValue P k) bits (P.fieldLedgerValueBits k) := by
  let reference := (probeLedgerAsFieldProgram P evaluate).comp ((optionSome L).comp base)
  let free := projectFirst (integerVectorEncoding k) P.bitEncoding
  let constantFactor := projectSecond (integerVectorEncoding k) P.bitEncoding
  let ordinary := P.multiplicationProgram.comp (correction.fanout sum)
  let scaled := P.multiplicationProgram.comp (ordinary.fanout (constantFactor.comp reference))
  exact (free.comp reference).fanout scaled

/-- The scaled record ledger program denotes the correction times the sum times the evaluated base
    unit. -/
theorem scaledRecordLedgerProgram_exact (evaluate : E →* P.Kˣ)
    (base : Program Input E bits L) (correction sum : Program Input P.K bits P.bitEncoding) (i : Input) :
    FieldLedgerValue.denote P (fun j => evaluate (ledgerUnitGenerator j))
      ((scaledRecordLedgerProgram P bits evaluate base correction sum).run i) =
      correction.run i * (sum.run i * (evaluate (base.run i) : P.K)) := by
  let reference := (probeLedgerAsFieldProgram P evaluate).run (some (base.run i))
  have exactReference := probeLedgerAsFieldProgram_exact P evaluate (some (base.run i))
  change FieldLedgerValue.denote P (fun j => evaluate (ledgerUnitGenerator j)) reference =
    (evaluate (base.run i) : P.K) at exactReference
  change FieldLedgerValue.denote P (fun j => evaluate (ledgerUnitGenerator j))
    (reference.1, correction.run i * sum.run i * reference.2) = _
  rw [← exactReference]
  simp only [FieldLedgerValue.denote, mul_assoc]

end
end SymPlGH.TwoSorted
