module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedChargeSubgroup
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedTotalRouting
public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedPlaneInput
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Printing the disjoint union with a fixed right input

The fixed graph supplies a fixed list of binary endpoint additions.
The runtime graph's unary shore counts pay for their own new counts
and are converted to binary before shifting the appended endpoints.
The mark rows are concatenated on each shore in their original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev TwoSortedCompletedUnionWriter.UnaryBits := unaryNatBitEncoding
open TwoSortedCompletedUnionWriter
abbrev TwoSortedCompletedUnionWriter.NatBits := natBitEncoding
abbrev TwoSortedCompletedUnionWriter.EdgeBits := prodBitEncoding NatBits NatBits
abbrev TwoSortedCompletedUnionWriter.EdgesBits := listBitEncoding EdgeBits
abbrev TwoSortedCompletedUnionWriter.RowBits := listBitEncoding NatBits
abbrev TwoSortedCompletedUnionWriter.RowsBits := listBitEncoding RowBits
abbrev TwoSortedCompletedUnionWriter.MarkPairBits := prodBitEncoding RowsBits RowsBits

/-- Each fixed edge uses the runtime shore counts as offsets. The old
edge list is the unchanged prefix of the new list. -/
def GraphCode.disjointUnionFixedRightEdgeRowsProgram (witness : GraphCode) :
    Program GraphCode (List (ℕ × ℕ)) graphNumericEncoding EdgesBits := by
  let left := unaryToBinary.comp GraphCode.leftCountProgram
  let right := unaryToBinary.comp GraphCode.rightCountProgram
  let shift (edge : ℕ × ℕ) : Program GraphCode (ℕ × ℕ) graphNumericEncoding EdgeBits :=
    (add.comp (left.fanout (constant graphNumericEncoding NatBits edge.1))).fanout
      (add.comp (right.fanout (constant graphNumericEncoding NatBits edge.2)))
  let suffix := listFixedPrograms graphNumericEncoding EdgeBits (witness.edges.map shift)
  exact (appendFramedList EdgeBits).comp (GraphCode.edgeRowsProgram.fanout suffix)

/-- Running `witness.disjointUnionFixedRightEdgeRowsProgram` on `g` returns `(g.disjointUnion
    witness).edges`. -/
@[simp] theorem GraphCode.disjointUnionFixedRightEdgeRowsProgram_run (g witness : GraphCode) :
    (witness.disjointUnionFixedRightEdgeRowsProgram).run g = (g.disjointUnion witness).edges := by
  simp [GraphCode.disjointUnionFixedRightEdgeRowsProgram, List.map_map, Function.comp_def]
  rfl

/-- Print the numeric graph with shifted endpoints and both enlarged
unary shore counts. -/
def GraphCode.disjointUnionFixedRightNumericProgram (witness : GraphCode) :
    Program GraphCode GraphCode graphNumericEncoding graphNumericEncoding := by
  let left := addUnary.comp (GraphCode.leftCountProgram.fanout
    (constant graphNumericEncoding UnaryBits witness.leftVertices))
  let right := addUnary.comp (GraphCode.rightCountProgram.fanout
    (constant graphNumericEncoding UnaryBits witness.rightVertices))
  let record := left.fanout (right.fanout witness.disjointUnionFixedRightEdgeRowsProgram)
  exact Program.ofPolytime _ _ (fun g => g.disjointUnion witness) (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (raw := record.polytime)
    · intro g
      rfl
    · intro g
      change (prodBitEncoding UnaryBits (prodBitEncoding UnaryBits EdgesBits)).encode
        (left.run g, (right.run g, witness.disjointUnionFixedRightEdgeRowsProgram.run g)) = _
      simp only [left, right, Program.comp_run, Program.fanout_run, GraphCode.leftCountProgram_run,
        GraphCode.rightCountProgram_run, constant_run, addUnary_run,
        GraphCode.disjointUnionFixedRightEdgeRowsProgram_run]
      rfl)

/-- Running `witness.disjointUnionFixedRightNumericProgram` on `g` returns `g.disjointUnion
    witness`. -/
@[simp] theorem GraphCode.disjointUnionFixedRightNumericProgram_run (g witness : GraphCode) :
    witness.disjointUnionFixedRightNumericProgram.run g = g.disjointUnion witness := rfl

/-- The directed record construction prints a valid plane graph when
both records represent plane inputs. The plane proof adds no bits. -/
def PlaneInput.disjointUnionFixedRightProgram (witness : PlaneInput) :
    Program PlaneInput PlaneInput publicInputBits publicInputBits :=
  Program.ofPolytime _ _ (fun input => input.disjointUnion witness) (by
    let raw := GraphCode.numericToPublicProgram.comp
      (witness.val.disjointUnionFixedRightNumericProgram.comp PlaneInput.publicToNumericProgram)
    apply PolytimeComputable.transport_encoding (inputMap := id) (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl)

/-- Running `witness.disjointUnionFixedRightProgram` on `input` returns `input.disjointUnion
    witness`. -/
@[simp] theorem PlaneInput.disjointUnionFixedRightProgram_run (input witness : PlaneInput) :
    witness.disjointUnionFixedRightProgram.run input = input.disjointUnion witness := rfl

private theorem appended_mark_rows {m n labels : ℕ}
    (first : Fin m → List (Fin labels)) (second : Fin n → List (Fin labels)) :
    List.ofFn (fun v : Fin (m + n) =>
      ((Fin.addCases (motive := fun _ => List (Fin labels)) first second v).map Fin.val)) =
    List.ofFn (fun v => (first v).map Fin.val) ++ List.ofFn (fun v => (second v).map Fin.val) := by
  have left (v : Fin m) :
      Fin.addCases (motive := fun _ => List (Fin labels)) first second
        (Fin.castLE (Nat.le_add_right m n) v) = first v :=
    Fin.addCases_left v
  rw [List.ofFn_add]
  simp only [left, Fin.addCases_right]

/-- The public records of both mark families concatenate in order. -/
theorem FieldedInput.publicRecord_disjointUnion {c d : ℕ} {P : Presentation c d}
    (input witness : FieldedInput P) :
    (input.disjointUnion witness).publicRecord =
      (input.graph.disjointUnion witness.graph,
        (input.publicRecord.2.1 ++ witness.publicRecord.2.1,
          input.publicRecord.2.2 ++ witness.publicRecord.2.2)) :=
  Prod.ext rfl (Prod.ext (appended_mark_rows input.leftMarks witness.leftMarks)
    (appended_mark_rows input.rightMarks witness.rightMarks))

def disjointUnionFixedRightRecordProgram (witness : PlaneInput × (MarkRows × MarkRows)) :
    Program (PlaneInput × (MarkRows × MarkRows)) (PlaneInput × (MarkRows × MarkRows))
      canonicalRecordBits canonicalRecordBits := by
  let graph := projectFirst publicInputBits MarkPairBits
  let marks := projectSecond publicInputBits MarkPairBits
  let left := (projectFirst RowsBits RowsBits).comp marks
  let right := (projectSecond RowsBits RowsBits).comp marks
  let outputGraph := witness.1.disjointUnionFixedRightProgram.comp graph
  let outputLeft := (appendFramedList RowBits).comp
    (left.fanout (constant canonicalRecordBits RowsBits witness.2.1))
  let outputRight := (appendFramedList RowBits).comp
    (right.fanout (constant canonicalRecordBits RowsBits witness.2.2))
  exact outputGraph.fanout (outputLeft.fanout outputRight)

@[simp] theorem disjointUnionFixedRightRecordProgram_run
    (input witness : PlaneInput × (MarkRows × MarkRows)) :
    (disjointUnionFixedRightRecordProgram witness).run input =
      (input.1.disjointUnion witness.1, (input.2.1 ++ witness.2.1, input.2.2 ++ witness.2.2)) :=
  rfl

/-- Parse the input's canonical record, concatenate the fixed witness,
and write the official fielded word with all original marks. -/
def FieldedInput.disjointUnionFixedRightProgram {c d : ℕ} {P : Presentation c d}
    (witness : FieldedInput P) :
    Program (FieldedInput P) (FieldedInput P) (fieldedInputBits P) (fieldedInputBits P) := by
  let record := (disjointUnionFixedRightRecordProgram witness.publicRecord).comp
    (fieldedCanonicalRecordProgram P)
  let certified := (record.transport
      (fun input => (input.disjointUnion witness).publicRecord) (by
        intro input
        change (disjointUnionFixedRightRecordProgram witness.publicRecord).run
          ((fieldedCanonicalRecordProgram P).run input) = _
        rw [fieldedCanonicalRecordProgram_run, disjointUnionFixedRightRecordProgram_run]
        exact (input.publicRecord_disjointUnion witness).symm))
    |>.certifyOutput (fun input => (input.disjointUnion witness).publicRecord_valid)
  exact ((certifiedRecordToFieldedProgram P).comp certified).transport
    (fun input => input.disjointUnion witness) (fun input => by
      apply FieldedInput.publicRecord_injective P
      rw [Program.comp_run, certifiedRecordToFieldedProgram_run,
        CertifiedFieldedRecord.toFieldedInput_publicRecord]
      rfl)

/-- Running `witness.disjointUnionFixedRightProgram` on `input` returns `input.disjointUnion
    witness`. -/
@[simp] theorem FieldedInput.disjointUnionFixedRightProgram_run {c d : ℕ} {P : Presentation c d}
    (input witness : FieldedInput P) :
    witness.disjointUnionFixedRightProgram.run input = input.disjointUnion witness := rfl

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

set_option backward.proofsInPublic true in
/-- Append a precomputed completed input at standard TM2 cost. The
residue certificate adds no bits, including for isolated vertices. -/
def disjointUnionFixedRightProgram (witness : D.CompletedInput) :
    Program D.CompletedInput D.CompletedInput
      (singleResidueBits D.completedPalette) (singleResidueBits D.completedPalette) := by
  let fielded := (witness.val.disjointUnionFixedRightProgram).restrictInput
    (predicate := D.completedPalette.SingleLaw)
  let certified := fielded.certifyOutput (fun input => by
    change D.completedPalette.SingleLaw (input.val.disjointUnion witness.val)
    exact (D.disjointUnion input witness).property)
  exact certified.transport (fun input => D.disjointUnion input witness)
    (fun input => Subtype.ext rfl)

/-- Running `D.disjointUnionFixedRightProgram` on `input` returns `D.disjointUnion input witness`. -/
@[simp] theorem disjointUnionFixedRightProgram_run (input witness : D.CompletedInput) :
    (D.disjointUnionFixedRightProgram witness).run input = D.disjointUnion input witness := rfl

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
