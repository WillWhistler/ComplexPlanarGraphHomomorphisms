module

public import SymPlGH.Bridge.PaletteActual.PaletteActualIdentificationScalar
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Exact-field program for the fixed identification scalar

Once a public shrinking transcript supplies the route-word and curl
counts in unary, the two fixed projective units are exponentiated by
standard-TM2 programs of the supplied exact field presentation. This
program has no gadget code, candidate search, or variable field
element in its input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Evaluate the two fixed unit powers from their unary public
exponents in the supplied exact field presentation. -/
noncomputable def fixedIdentificationScalarProgram
    {d : ℕ} (P : Presentation d)
    (routeUnit curlUnit : P.Kˣ) :
    Program (ℕ × ℕ) P.K
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
      P.bitEncoding := by
  let U := unaryNatBitEncoding
  let Input := prodBitEncoding U U
  let routes : Program _ _ Input U := projectFirst U U
  let curls : Program _ _ Input U := projectSecond U U
  let routeBase : Program _ _ Input P.bitEncoding :=
    constant Input P.bitEncoding (routeUnit : P.K)
  let curlBase : Program _ _ Input P.bitEncoding :=
    constant Input P.bitEncoding (curlUnit : P.K)
  let routePower := P.fieldPowerMarkersProgram.comp
    (routeBase.fanout (unaryMarkers.comp routes))
  let curlPower := P.fieldPowerMarkersProgram.comp
    (curlBase.fanout (unaryMarkers.comp curls))
  exact P.multiplicationProgram.comp
    (routePower.fanout curlPower)

/-- The identification scalar is the product of the route and curl units to their counts. -/
@[simp] theorem fixedIdentificationScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (routeUnit curlUnit : P.Kˣ)
    (routeCount curlCount : ℕ) :
    (fixedIdentificationScalarProgram P routeUnit curlUnit).run
        (routeCount, curlCount) =
      (routeUnit : P.K) ^ routeCount *
        (curlUnit : P.K) ^ curlCount := by
  simp [fixedIdentificationScalarProgram, unaryMarkers]

end SymPlGH.Bridge
