module

public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Costed field rows for a bounded two-generator quadratic block

Five exact field values specify a quadratic phase on two generators:
their two normalized values, two self-pairings, and cross-pairing.
For a construction-time fixed block order, this standard TM2 prints
the complete row in first-generator-major order. Every exponent is
bounded by that fixed order and implemented by a marker-driven field
power. No block decomposition is asserted here.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Generator phases followed by the two diagonal pairings and the
cross pairing. -/
abbrev QuadraticPairFieldData (P : Presentation d) :=
  P.K × (P.K × (P.K × (P.K × P.K)))

noncomputable abbrev Five (P : Presentation d) :=
  let E := P.bitEncoding
  prodBitEncoding E (prodBitEncoding E
    (prodBitEncoding E (prodBitEncoding E E)))

/-- The exact field formula for one pair of coefficients. -/
def quadraticPairFieldValue
    (data : QuadraticPairFieldData P)
    (a b : ℕ) : P.K :=
  (data.1 ^ a * data.2.2.1 ^ (a.choose 2)) *
    (data.2.1 ^ b * data.2.2.2.1 ^ (b.choose 2)) *
      data.2.2.2.2 ^ (a * b)

/-- A fixed exponent is paid for by a fixed unary marker row. -/
noncomputable def Presentation.fieldFixedPowerProgram
    (exponent : ℕ) :
    Program P.K P.K P.bitEncoding P.bitEncoding := by
  let E := P.bitEncoding
  let markers : Program P.K (List Unit) E
      (listBitEncoding unitBitEncoding) :=
    constant E (listBitEncoding unitBitEncoding)
      (List.replicate exponent ())
  exact P.fieldPowerMarkersProgram.comp
    ((Program.identity E).fanout markers)

/-- Running `P.fieldFixedPowerProgram` on `value` returns `value ^ exponent`. -/
@[simp] theorem Presentation.fieldFixedPowerProgram_run
    (exponent : ℕ) (value : P.K) :
    (P.fieldFixedPowerProgram exponent).run value =
      value ^ exponent := by
  simp [fieldFixedPowerProgram]

/-- One field row entry from five physically framed field values. -/
noncomputable def Presentation.fieldQuadraticPairEntryProgram
    (a b : ℕ) :
    Program (QuadraticPairFieldData P) P.K
      (Five P) P.bitEncoding := by
  let E := P.bitEncoding
  let D4 := prodBitEncoding E E
  let D3 := prodBitEncoding E D4
  let D2 := prodBitEncoding E D3
  let I := Five P
  let q₁ : Program _ P.K I E := projectFirst E D2
  let rest₁ : Program _ (P.K × (P.K × (P.K × P.K)))
      I D2 := projectSecond E D2
  let q₂ : Program _ P.K I E :=
    (projectFirst E D3).comp rest₁
  let rest₂ : Program _ (P.K × (P.K × P.K)) I D3 :=
    (projectSecond E D3).comp rest₁
  let b₁₁ : Program _ P.K I E :=
    (projectFirst E D4).comp rest₂
  let rest₃ : Program _ (P.K × P.K) I D4 :=
    (projectSecond E D4).comp rest₂
  let b₂₂ : Program _ P.K I E :=
    (projectFirst E E).comp rest₃
  let b₁₂ : Program _ P.K I E :=
    (projectSecond E E).comp rest₃
  let first := P.multiplicationProgram.comp
    (((P.fieldFixedPowerProgram a).comp q₁).fanout
      ((P.fieldFixedPowerProgram (a.choose 2)).comp b₁₁))
  let second := P.multiplicationProgram.comp
    (((P.fieldFixedPowerProgram b).comp q₂).fanout
      ((P.fieldFixedPowerProgram (b.choose 2)).comp b₂₂))
  let cross := (P.fieldFixedPowerProgram (a * b)).comp b₁₂
  exact P.multiplicationProgram.comp
    ((P.multiplicationProgram.comp
      (first.fanout second)).fanout cross)

/-- Running `P.fieldQuadraticPairEntryProgram` on `data` returns `quadraticPairFieldValue P data a
    b`. -/
@[simp] theorem Presentation.fieldQuadraticPairEntryProgram_run
    (a b : ℕ) (data : QuadraticPairFieldData P) :
    (P.fieldQuadraticPairEntryProgram a b).run data =
      quadraticPairFieldValue P data a b := by
  simp [fieldQuadraticPairEntryProgram,
    quadraticPairFieldValue]

/-- Complete first-generator-major field row. -/
def quadraticPairFieldValueRow
    (m : ℕ) (data : QuadraticPairFieldData P) :
    List P.K :=
  (List.finRange m).flatMap fun a =>
    (List.finRange m).map fun b =>
      quadraticPairFieldValue P data a.val b.val

/-- The construction-time fixed finite program list prints every
entry of the bounded two-generator block. -/
noncomputable def Presentation.fieldQuadraticPairValueRowProgram
    (m : ℕ) :
    Program (QuadraticPairFieldData P) (List P.K)
      (Five P) (listBitEncoding P.bitEncoding) :=
  listFixedPrograms (Five P) P.bitEncoding
    ((List.finRange m).flatMap fun a =>
      (List.finRange m).map fun b =>
        P.fieldQuadraticPairEntryProgram a.val b.val)

/-- Running `P.fieldQuadraticPairValueRowProgram` on `data` returns `quadraticPairFieldValueRow P m
    data`. -/
@[simp] theorem Presentation.fieldQuadraticPairValueRowProgram_run
    (m : ℕ) (data : QuadraticPairFieldData P) :
    (P.fieldQuadraticPairValueRowProgram m).run data =
      quadraticPairFieldValueRow P m data := by
  simp [fieldQuadraticPairValueRowProgram,
    quadraticPairFieldValueRow,
    List.map_flatMap, List.map_map,
    Function.comp_def]

/-- The pair value row has `m * m` entries. -/
@[simp] theorem quadraticPairFieldValueRow_length
    (m : ℕ) (data : QuadraticPairFieldData P) :
    (quadraticPairFieldValueRow P m data).length = m * m := by
  simp [quadraticPairFieldValueRow,
    List.length_flatMap]

end SymPlGH.Statement
