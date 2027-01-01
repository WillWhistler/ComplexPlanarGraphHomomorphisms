module

public import SymPlGH.Problem.Matching.MatchingGraphNumericPortSuccessor

/-!
# Certified right-edge flag lookup

The matching graph numbers right edge row `i` and its ordered port `j`
as dart `2i+j`. Looking up an edge label in the right numeric port table
therefore yields its graph dart number. Valid matching codes have right-row
arity two, making the local port index exactly the flag bit.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev MatchingGraphNumericRightFlag.N := natBitEncoding
open MatchingGraphNumericRightFlag
abbrev MatchingGraphNumericRightFlag.pairN := prodBitEncoding N N
abbrev MatchingGraphNumericRightFlag.portRecordEncoding := prodBitEncoding N pairN
abbrev MatchingGraphNumericRightFlag.numericRowsEncoding :=
  listBitEncoding numericRowBitEncoding
abbrev MatchingGraphNumericRightFlag.flagInputEncoding :=
  prodBitEncoding numericRowsEncoding N

/-- Numeric dart number carried by one edge on the right side. -/
def numericRightFlagOfEdge
    (right : List NumericRow) (edge : ℕ) : ℕ :=
  let position := numericPortLookup edge
    (numericPortTable right)
  2 * position.2.1 + position.2.2

/-- Standard polynomial-time TM2 that finds a right edge label and prints
the corresponding numbered graph dart. -/
noncomputable def numericRightFlagOfEdgeProgram :
    Program (List NumericRow × ℕ) ℕ
      flagInputEncoding N := by
  let right : Program _ _ flagInputEncoding
      numericRowsEncoding :=
    projectFirst numericRowsEncoding N
  let edge : Program _ _ flagInputEncoding N :=
    projectSecond numericRowsEncoding N
  let table : Program _ _ flagInputEncoding
      (listBitEncoding portRecordEncoding) :=
    numericPortTableProgram.comp right
  let position : Program _ _ flagInputEncoding
      portRecordEncoding :=
    numericPortLookupProgram.comp
      (edge.fanout table)
  let indices : Program _ _ flagInputEncoding pairN :=
    (projectSecond N pairN).comp position
  let row : Program _ _ flagInputEncoding N :=
    (projectFirst N N).comp indices
  let port : Program _ _ flagInputEncoding N :=
    (projectSecond N N).comp indices
  let twiceRow : Program _ _ flagInputEncoding N :=
    add.comp (row.fanout row)
  exact add.comp (twiceRow.fanout port)

/-- Running `numericRightFlagOfEdgeProgram` on `(right, edge)` returns `numericRightFlagOfEdge
    right edge`. -/
@[simp] theorem numericRightFlagOfEdgeProgram_run
    (right : List NumericRow) (edge : ℕ) :
    numericRightFlagOfEdgeProgram.run
        (right, edge) =
      numericRightFlagOfEdge right edge := by
  simp [numericRightFlagOfEdgeProgram,
    numericRightFlagOfEdge,
    numericPortTableProgram_run]
  omega

/-- On a well-formed matching code, the numeric right-edge lookup is the
same numbered dart as the proof-side right-port flag equivalence. -/
theorem numericRightFlagOfEdge_rawCode
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (edge : Fin code.edgeCount) :
    numericRightFlagOfEdge
        (code.right.map Row.toNumeric) edge.val =
      (finProdFinEquiv
        ((rightFlagPortEquiv degrees weights code hcode).symm
          ((SymPlGH.Bridge.sidePortEquiv code.right
            hcode.2.2.2).symm edge))).val := by
  let position :=
    (SymPlGH.Bridge.sidePortEquiv code.right
      hcode.2.2.2).symm edge
  have hedge :
      SymPlGH.Bridge.edgeAt code.right position =
        edge := by
    exact (SymPlGH.Bridge.sidePortEquiv code.right
      hcode.2.2.2).apply_symm_apply edge
  have hlookup := numericPortLookup_rawRows
    code.right hcode.2.2.2 position
  rw [hedge] at hlookup
  simp only [numericRightFlagOfEdge, hlookup]
  change 2 * position.1.val + position.2.val =
    (finProdFinEquiv
      ((rightFlagPortEquiv degrees weights code hcode).symm
        position)).val
  rcases position with ⟨row, port⟩
  simp [rightFlagPortEquiv,
    Equiv.sigmaEquivProdOfEquiv,
    Equiv.sigmaCongrRight, finCongr,
    finProdFinEquiv]
  omega

end SymPlGH.Problem.Matching
