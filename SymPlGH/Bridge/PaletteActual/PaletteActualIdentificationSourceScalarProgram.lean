module

public import SymPlGH.Bridge.PaletteActual.PaletteActualIdentificationNumericRouteLength
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPScalarProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedSubtraction

/-!
# Source-paid exact scalar for a repeated-variable constraint

The only runtime input is the public target width and the physical
occurrence-label row. The checked numeric fold supplies each route
table. A second standard TM2 counts the adjacent crossings, while
bounded unary subtraction counts removed arguments. Two fixed-field
powers then produce the precise projective correction scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev PaletteActualIdentificationSourceScalarProgram.N := natBitEncoding
open PaletteActualIdentificationSourceScalarProgram
abbrev PaletteActualIdentificationSourceScalarProgram.L := listBitEncoding N
abbrev PaletteActualIdentificationSourceScalarProgram.Input := prodBitEncoding N L

/-- Standard-TM2 exact-field scalar evaluator for the fixed-resource
identification schedule printed from an occurrence map. -/
noncomputable def numericIdentificationSourceScalarProgram
    {d : ℕ} (P : Presentation d)
    (routeUnit curlUnit : P.Kˣ) :
    Program (ℕ × List ℕ) P.K Input P.bitEncoding := by
  let target : Program _ _ Input N := projectFirst N L
  let row : Program _ _ Input L := projectSecond N L
  let width := (framedListLengthUnary N).comp row
  let curls := boundedUnarySubtract.comp (target.fanout width)
  let routes := numericIdentificationSourcePaidRouteLengthProgram
  exact (fixedIdentificationScalarProgram P routeUnit curlUnit).comp
    (routes.fanout curls)

/-- The identification scalar program computes the scalar of the identification route. -/
@[simp] theorem numericIdentificationSourceScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (routeUnit curlUnit : P.Kˣ)
    (target : ℕ) (row : List ℕ) :
    (numericIdentificationSourceScalarProgram P
      routeUnit curlUnit).run (target, row) =
      (routeUnit : P.K) ^
          numericIdentificationSourcePaidRouteLengthProgram.run
            (target, row) *
        (curlUnit : P.K) ^ (row.length - target) := by
  simp [numericIdentificationSourceScalarProgram]

end SymPlGH.Bridge
