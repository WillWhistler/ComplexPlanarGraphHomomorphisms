module

public import SymPlGH.Statement.FieldQuadraticPairValueRowProgram

/-!
# Costed field rows for a bounded cyclic quadratic block

One generator phase and its self-pairing determine a normalized
quadratic phase on a cyclic block. For a construction-time fixed
order, the standard TM2 prints every field value in canonical
coordinate order using fixed unary powers and field multiplication.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Generator phase and self-pairing in the fixed presented field. -/
abbrev QuadraticCyclicFieldData (P : Presentation d) :=
  P.K × P.K

noncomputable abbrev FieldQuadraticCyclicValueRowProgram.Two (P : Presentation d) :=
  prodBitEncoding P.bitEncoding P.bitEncoding
open FieldQuadraticCyclicValueRowProgram

/-- Exact cyclic quadratic value at a nonnegative coefficient. -/
def quadraticCyclicFieldValue
    (data : QuadraticCyclicFieldData P) (coefficient : ℕ) : P.K :=
  data.1 ^ coefficient * data.2 ^ (coefficient.choose 2)

/-- One fixed coefficient's field value. -/
noncomputable def Presentation.fieldQuadraticCyclicEntryProgram
    (coefficient : ℕ) :
    Program (QuadraticCyclicFieldData P) P.K
      (Two P) P.bitEncoding := by
  let E := P.bitEncoding
  let first := (P.fieldFixedPowerProgram coefficient).comp
    (projectFirst E E)
  let diagonal :=
    (P.fieldFixedPowerProgram (coefficient.choose 2)).comp
      (projectSecond E E)
  exact P.multiplicationProgram.comp
    (first.fanout diagonal)

/-- Running `P.fieldQuadraticCyclicEntryProgram` on `data` returns `quadraticCyclicFieldValue P
    data coefficient`. -/
@[simp] theorem Presentation.fieldQuadraticCyclicEntryProgram_run
    (coefficient : ℕ) (data : QuadraticCyclicFieldData P) :
    (P.fieldQuadraticCyclicEntryProgram coefficient).run data =
      quadraticCyclicFieldValue P data coefficient := by
  simp [fieldQuadraticCyclicEntryProgram,
    quadraticCyclicFieldValue]

/-- Complete canonical cyclic field row. -/
def quadraticCyclicFieldValueRow
    (m : ℕ) (data : QuadraticCyclicFieldData P) :
    List P.K :=
  (List.finRange m).map fun i =>
    quadraticCyclicFieldValue P data i.val

/-- A fixed finite list of field entry programs prints the whole
cyclic block row. -/
noncomputable def Presentation.fieldQuadraticCyclicValueRowProgram
    (m : ℕ) :
    Program (QuadraticCyclicFieldData P) (List P.K)
      (Two P) (listBitEncoding P.bitEncoding) :=
  listFixedPrograms (Two P) P.bitEncoding
    ((List.finRange m).map fun i =>
      P.fieldQuadraticCyclicEntryProgram i.val)

/-- Running `P.fieldQuadraticCyclicValueRowProgram` on `data` returns `quadraticCyclicFieldValueRow
    P m data`. -/
@[simp] theorem Presentation.fieldQuadraticCyclicValueRowProgram_run
    (m : ℕ) (data : QuadraticCyclicFieldData P) :
    (P.fieldQuadraticCyclicValueRowProgram m).run data =
      quadraticCyclicFieldValueRow P m data := by
  simp [fieldQuadraticCyclicValueRowProgram,
    quadraticCyclicFieldValueRow,
    List.map_map, Function.comp_def]

/-- The cyclic value row has `m` entries. -/
@[simp] theorem quadraticCyclicFieldValueRow_length
    (m : ℕ) (data : QuadraticCyclicFieldData P) :
    (quadraticCyclicFieldValueRow P m data).length = m := by
  simp [quadraticCyclicFieldValueRow]

end SymPlGH.Statement
