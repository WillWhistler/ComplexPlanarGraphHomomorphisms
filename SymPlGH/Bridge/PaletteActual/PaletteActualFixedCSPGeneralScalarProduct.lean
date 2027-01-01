module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPGeneralScalarRow
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Exact recoverable scalar for a general positive-width CSP word

The scalar corrections of all repeated-scope and distinct-scope
constraints are multiplied in the fixed presented field by a
standard TM2. The result is nonzero independently of the signature
tables and equals the scalar product of the actual semantic word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The polynomial-time program sending `source` to `((publicGeneralInstanceScalarRowProgram P L
    routeUnit curlUnit).run source).prod`. -/
noncomputable def publicGeneralInstanceScalarProductProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (routeUnit curlUnit : P.Kˣ) :
    Program (PublicGeneralInstanceInput L) P.K
      (publicGeneralInstanceInputBitEncoding L) P.bitEncoding :=
  P.fieldListProduct.comp
    (publicGeneralInstanceScalarRowProgram P L
      routeUnit curlUnit)

/-- The scalar product program multiplies the scalars of all canonical inputs. -/
@[simp] theorem publicGeneralInstanceScalarProductProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (routeUnit curlUnit : P.Kˣ)
    (source : PublicGeneralInstanceInput L) :
    (publicGeneralInstanceScalarProductProgram P L
      routeUnit curlUnit).run source =
      ((publicGeneralInstanceScalarRowProgram P L
        routeUnit curlUnit).run source).prod := by
  simp [publicGeneralInstanceScalarProductProgram]

end SymPlGH.Bridge
