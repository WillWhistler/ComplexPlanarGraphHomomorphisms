module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseUpperIndexedRows
public import SymPlGH.Complexity.Structured.BooleanFullPhaseBranchShrink

/-!
# Evaluate a physical full-phase packet at one Boolean word

The full polar table and unary phase row are physically framed. The
upper-triangular pair records are generated from the matrix's row
frames and sent to the indexed mod-four phase evaluator.
The program is total on malformed lengths and rows.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Mod-four phase of a physical full-phase packet at a supplied
Boolean assignment word. -/
def booleanFullPhaseAt
    (packet : BooleanFullPhaseBranchInput)
    (assignment : List Bool) : Fin 4 :=
  indexedBooleanPhase
    ((assignment, packet.2), booleanUpperIndexedRows packet.1)

/-- Standard-TM2 evaluator for one physical full-phase packet and
one physically framed assignment word. -/
noncomputable def booleanFullPhaseAtProgram :
    Program (BooleanFullPhaseBranchInput × List Bool) (Fin 4)
      (prodBitEncoding booleanFullPhaseBranchInputEncoding
        (listBitEncoding boolBitEncoding)) phase4BitEncoding := by
  let packet := projectFirst booleanFullPhaseBranchInputEncoding
    (listBitEncoding boolBitEncoding)
  let assignment := projectSecond booleanFullPhaseBranchInputEncoding
    (listBitEncoding boolBitEncoding)
  let matrix :=
    (projectFirst booleanMatrixEncoding
      (listBitEncoding phase4BitEncoding)).comp packet
  let unary :=
    (projectSecond booleanMatrixEncoding
      (listBitEncoding phase4BitEncoding)).comp packet
  let pairs := booleanUpperIndexedRowsProgram.comp matrix
  exact indexedBooleanPhaseProgram.comp
    ((assignment.fanout unary).fanout pairs)

/-- The evaluation program computes the phase of the full-phase packet at the given Boolean
    assignment. -/
@[simp] theorem booleanFullPhaseAtProgram_run
    (packet : BooleanFullPhaseBranchInput)
    (assignment : List Bool) :
    booleanFullPhaseAtProgram.run (packet, assignment) =
      booleanFullPhaseAt packet assignment := by
  simp [booleanFullPhaseAtProgram, booleanFullPhaseAt,
    indexedBooleanPhaseProgram_run,
    booleanUpperIndexedRowsProgram_run]

/-- On a canonical square packet, the costed program computes the
declared unary and upper-triangular polar polynomial modulo four. -/
theorem booleanFullPhaseAtProgram_ofFn
    {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (assignment : Fin n → Bool) :
    ((booleanFullPhaseAtProgram.run
      ((booleanMatrixOfFn matrix, List.ofFn phases),
        List.ofFn assignment)).val : ZMod 4) =
      (∑ i : Fin n,
        if assignment i then ((phases i).val : ZMod 4) else 0) +
      (∑ pair ∈
        (Finset.univ.filter
          (fun pair : Fin n × Fin n => pair.1 < pair.2)),
        if assignment pair.1 && assignment pair.2 &&
            matrix pair.1 pair.2 then (2 : ZMod 4) else 0) := by
  rw [booleanFullPhaseAtProgram_run]
  simp only [booleanFullPhaseAt, booleanUpperIndexedRows_ofFn]
  exact indexedBooleanPhase_upperTriangle assignment phases matrix

end SymPlGH.Complexity.Structured
