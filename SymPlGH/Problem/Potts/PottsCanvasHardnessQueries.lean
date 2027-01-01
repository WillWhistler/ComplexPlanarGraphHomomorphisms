module

public import SymPlGH.Problem.Potts.PottsCanvasRawBatch
public import PlanarHom.CountingPositiveOneInThreeHardness
public import PlanarHom.CountingNorProgramHardness

/-!
# Public Potts canvas queries from counting sources

The parsimonious NOR compiler produces a valid positive one-in-three
formula on every program. Composing that compiler with the costed canvas
batch writer yields public plane GH queries for every source word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.ParsimoniousNorOneInThree

private def formulaOfProgram
    (p : PlanarHom.CountingNorProgram.Program) :
    {f : NumericFormula // NumericValid f} :=
  ⟨PlanarHom.NorExactOne.compile p,
    PlanarHom.NorExactOne.compile_valid p⟩

private theorem fp_formulaOfProgram :
    FP PlanarHom.CountingNorProgram.encoding
      (formulaEncoding.restrict NumericValid)
      formulaOfProgram := by
  apply PlanarHom.NorExactOne.fp_compile.transportOutput
  intro p
  rfl

/-- The public typed query batch for a materialized NOR program. -/
def pottsProgramPublicQueries
    (p : PlanarHom.CountingNorProgram.Program) :
    List PlanarCounting.Statement.PlaneGraphInput :=
  publicCanvasQueries
    (PlanarHom.NorExactOne.compile p)
    (PlanarHom.NorExactOne.compile_valid p)

/-- The public Potts canvas queries are polynomial-time computable. -/
theorem fp_pottsProgramPublicQueries :
    FP PlanarHom.CountingNorProgram.encoding
      publicInputBits.list pottsProgramPublicQueries := by
  exact (fp_formulaOfProgram.comp fp_publicCanvasQueries).congr
    (fun _ => rfl)

/-- For each polynomial-time accepting-path machine, every raw source
word yields a polynomial-time list of public plane Potts queries. -/
def pottsCountingSourceQueries
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine)
    (input : Bits) :
    List PlanarCounting.Statement.PlaneGraphInput :=
  pottsProgramPublicQueries
    (PlanarHom.CountingNorProgram.compile M input)

/-- Computing the Potts canvas queries for a polynomial machine is in polynomial time. -/
theorem fp_pottsCountingSourceQueries
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine) :
    FP BitEncoding.bits publicInputBits.list
      (pottsCountingSourceQueries M) := by
  exact (PlanarHom.CountingNorProgram.fp_compile M).comp
    fp_pottsProgramPublicQueries

end SymPlGH.GHStatement
