module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivUniformPairCodeProgram
public import SymPlGH.Complexity.Structured.FramedUnaryIndices

/-!
# Joint-cost positive-moment query row

An actual framed candidate-node list pays for the number of queried
positive moments. Its unary indices `0,...,r-1` feed the single
uniform copied-pair program, so the emitted queries evaluate matrix
powers `1,...,r` in exactly the candidate list's order.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity.Structured

/-- Query one copied equality pair for each physical candidate
frame. The candidate values are only schedule markers here; their
field arithmetic belongs to the candidate producer and recovery. -/
noncomputable def uniformPositiveMomentQueryRow
    {α : Type} (encoding : BitEncoding α) :
    Program (TwoEquivCode × List α) (List TwoEquivCode)
      (prodBitEncoding twoEquivCodeBitEncoding
        (listBitEncoding encoding))
      (listBitEncoding twoEquivCodeBitEncoding) := by
  let source := projectFirst twoEquivCodeBitEncoding
    (listBitEncoding encoding)
  let nodes := projectSecond twoEquivCodeBitEncoding
    (listBitEncoding encoding)
  let exponents := (framedUnaryIndices encoding).comp nodes
  exact (retainedWordRow
    checkedUniformThickenedPairCodeProgram).comp
      (source.fanout exponents)

/-- The moment query row lists one query per node. -/
@[simp] theorem uniformPositiveMomentQueryRow_run
    {α : Type} (encoding : BitEncoding α)
    (input : TwoEquivCode) (nodes : List α) :
    (uniformPositiveMomentQueryRow encoding).run
        (input, nodes) =
      (List.range nodes.length).map
        (fun t => checkedThickenedPairCode t input) := by
  simp [uniformPositiveMomentQueryRow]

end SymPlGH.Problem.GraphMatrix
