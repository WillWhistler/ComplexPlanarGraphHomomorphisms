module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportPacketCompiler
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportFieldCoordinates
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportPrintedColumns
public import SymPlGH.Bridge.Boolean.BooleanFullPhaseAffinePacketRepresented

/-!
# Field meaning of the source-paid Boolean coset

The offset and generator words printed from a successful support
basis are the affine field-two map used to reparametrize the checked
CSP partition sum. This bridge identifies the physical word
coordinates; it makes no additional support or planarity assumption.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped BigOperators

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis)

/-- The printed zero-parameter solution is the affine offset on the
source's declared variable coordinates. -/
theorem FixedLanguageAffineSupportPhaseTables.printedOffset_eq :
    booleanWordVector code.variableCount
      (booleanCosetOfBasis basis).1 =
        tables.freeOffset P language code hwell basis hresult := by
  funext vertex
  change boolToF2
      ((boolBasisBackSubstituteFree basis
        (List.replicate (boolBasisFreeCount basis) false)).getD
          vertex.val false) =
    boolBasisFieldOffset basis
      (tables.basisIndex P language code hwell basis hresult vertex)
  rw [boolBasisFieldOffset_apply]
  rfl

/-- Each printed generator is the matching one-hot column of the
semantic source support map. -/
theorem FixedLanguageAffineSupportPhaseTables.printedGenerator_eq
    (coordinate : Fin (boolBasisFreeCount basis)) :
    booleanWordVector code.variableCount
      (((booleanCosetOfBasis basis).2[coordinate.val]?).getD []) =
      tables.freeLinearMap P language code hwell basis hresult
        (Pi.single coordinate 1) := by
  funext vertex
  change boolToF2
      (((booleanCosetOfBasis basis).2.getD coordinate.val []).getD
        vertex.val false) =
    boolBasisFieldLinear basis (Pi.single coordinate 1)
      (tables.basisIndex P language code hwell basis hresult vertex)
  rw [boolBasisFieldLinear_single_eq_printedGenerator]
  rfl

/-- Summing the printed columns gives the source support's entire
linear map, with the physical generator count identified with the
free-column count of the checked basis. -/
theorem FixedLanguageAffineSupportPhaseTables.printedLinearMap_eq
    (free : Fin (booleanCosetOfBasis basis).2.length → ZMod 2) :
    booleanWordGeneratorLinearMap code.variableCount
      (booleanCosetOfBasis basis).2 free =
    tables.freeLinearMap P language code hwell basis hresult
      (fun coordinate =>
        free ((finCongr
          (booleanCosetOfBasis_generators_length basis)).symm
            coordinate)) := by
  let generators := (booleanCosetOfBasis basis).2
  let e : Fin generators.length ≃ Fin (boolBasisFreeCount basis) :=
    finCongr (booleanCosetOfBasis_generators_length basis)
  funext vertex
  dsimp only [booleanWordGeneratorLinearMap,
    FixedLanguageAffineSupportPhaseTables.freeLinearMap,
    boolBasisFieldLinear]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply]
  change (∑ coordinate : Fin (booleanCosetOfBasis basis).2.length,
      free coordinate •
        booleanWordVector code.variableCount
          (booleanCosetOfBasis basis).2[coordinate.val] vertex) =
    ∑ coordinate : Fin (boolBasisFreeCount basis),
      free ((finCongr
        (booleanCosetOfBasis_generators_length basis)).symm
          coordinate) *
        (boolBasisFieldCoordinate basis
            (tables.basisIndex P language code hwell basis hresult
              vertex) (Pi.single coordinate 1) +
          boolBasisFieldOffset basis
            (tables.basisIndex P language code hwell basis hresult
              vertex))
  apply Finset.sum_equiv e (by simp)
  intro coordinate _
  have hvalue : (e coordinate).val = coordinate.val := rfl
  have hgen := tables.printedGenerator_eq P language code hwell basis
    hresult (e coordinate)
  have hlookup :
      generators[coordinate.val] =
        ((generators[(e coordinate).val]?).getD []) := by
    rw [hvalue]
    simp
  rw [e.symm_apply_apply]
  rw [← boolBasisFieldLinear_single]
  have hpoint :
      booleanWordVector code.variableCount
          ((generators[(e coordinate).val]?).getD []) vertex =
        boolBasisFieldLinear basis (Pi.single (e coordinate) 1)
          (tables.basisIndex P language code hwell basis hresult
            vertex) := congrFun hgen vertex
  rw [← hpoint]
  simpa only [smul_eq_mul] using
    congrArg (fun word : List Bool =>
      free coordinate *
        booleanWordVector code.variableCount word vertex) hlookup

end SymPlGH.Bridge
