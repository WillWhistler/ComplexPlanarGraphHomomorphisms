module

public import SymPlGH.Problem.ParallelValue
public import SymPlGH.Problem.ParallelBatch
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Problem.RankOneTensorRelabel
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.OrderOfElement
public import PlanarHom.ConstantMachines
public import PlanarHom.LocalProgramBridge

/-!
# A paid public query for the primary bundle

Use the positive CRT exponent on each original edge. It kills the
odd character factor and preserves the Hadamard factor at its
original colour projections. Twin phases and the common scalar
keep their exact powered field values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement PlanarHom.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

/-- A fixed number of parallel copies is a one-query reduction
from the exact entrywise power, with the unchanged field encoding. -/
def edgePowerPublicFiniteQuery {q : ℕ} (P : Presentation q) (copies : ℕ) :
    StructuredFiniteQuery publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value (P.edgePower copies)) (value P) := by
  let input := publicInputBits.toFinEncoding
  let valueBits := (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
  have make : FP publicInputBits publicInputBits (fun x => x.parallel copies) :=
    ((fp_const publicInputBits BitEncoding.unaryNat copies).pair (fp_id publicInputBits)).comp fp_parallel
  let query : ProgramRecovery input input valueBits valueBits (value (P.edgePower copies)) (value P) := {
    transformProgram := make.toLocalProgram input (fun _ => rfl)
    recoverProgram := projectSecond input valueBits
    correct := by
      intro x
      rw [projectSecond_run]
      change value P (x.parallel copies) = value (P.edgePower copies) x
      exact value_parallel_edges P x copies }
  exact query.toStructuredFiniteQuery 0

end SymPlGH.GHStatement

namespace SymPlGH.TwoSorted.Presentation

open SymPlGH.GHStatement (edgePowerPublicFiniteQuery isTuringHard_of_publicFiniteQuery value
  value_eq_of_matrix_relabel IsTuringHard)
open PlanarHom.Complexity SymPlGH.Reduction.Exact
open scoped Matrix

variable {l r : ℕ} (B : Presentation l r)

end SymPlGH.TwoSorted.Presentation
