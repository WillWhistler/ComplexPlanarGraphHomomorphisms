module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportFreeValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportLinearCoordinates

/-!
# Field-two coordinates of supported source assignments

The support eliminator's basis has the source variable width. Thus
the Boolean solution printed from free bits is the same affine
field-two vector used for quadratic pullback, coordinate by
coordinate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open FiniteNetworkCyclicSmith
open scoped Classical

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- Successful source-paid elimination keeps one basis slot per
declared variable. -/
theorem FixedLanguageAffineSupportPhaseTables.elimination_basis_length
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis) :
    basis.length = code.variableCount := by
  apply boolBasisAddRows_result_length code.variableCount
    ((fixedAffineSupportAllRowsProgram P language tables).run code)
    (fixedAffineSupportAllRowsProgram_width P language tables code)
  rw [← fixedAffineSupportEliminationProgram_checked
    P language tables code hwell]
  exact hresult

/-- Convert one declared source vertex to the corresponding basis
coordinate. -/
def FixedLanguageAffineSupportPhaseTables.basisIndex
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis)
    (vertex : Fin code.variableCount) : Fin basis.length :=
  ⟨vertex.val, by
    rw [tables.elimination_basis_length P language code hwell
      basis hresult]
    exact vertex.isLt⟩

/-- A supported assignment from free field coordinates has exactly
the affine back-substitution value at every variable. -/
theorem FixedLanguageAffineSupportPhaseTables.freeAssignment_fieldCoordinate
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis)
    (free : Fin (boolBasisFreeCount basis) → ZMod 2)
    (vertex : Fin code.variableCount) :
    (if tables.freeAssignment P language code hwell basis hresult
          (fun coordinate => boolOfZModTwo (free coordinate)) vertex = 1
      then (1 : ZMod 2) else 0) =
    boolBasisFieldCoordinate basis
      (tables.basisIndex P language code hwell basis hresult vertex)
      free := by
  have hbits := tables.freeAssignment_bits P language code hwell
    basis hresult (fun coordinate => boolOfZModTwo (free coordinate))
  have hindex := congrArg
    (fun values : List Bool => values[vertex.val]?.getD false) hbits
  have hfield := congrArg boolParityValue hindex
  by_cases h : tables.freeAssignment P language code hwell basis
      hresult (fun coordinate => boolOfZModTwo (free coordinate))
        vertex = 1
  · simpa [h, boolBasisFieldCoordinate, boolListOfZModVector,
      FixedLanguageAffineSupportPhaseTables.basisIndex] using hfield
  · simpa [h, boolBasisFieldCoordinate, boolListOfZModVector,
      FixedLanguageAffineSupportPhaseTables.basisIndex] using hfield

/-- Affine translation vector on the source's declared variable
space. -/
noncomputable def FixedLanguageAffineSupportPhaseTables.freeOffset
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis) :
    Fin code.variableCount → ZMod 2 :=
  fun vertex => boolBasisFieldOffset basis
    (tables.basisIndex P language code hwell basis hresult vertex)

/-- Linear part of source back substitution, transported from basis
slots to declared variable indices. -/
noncomputable def FixedLanguageAffineSupportPhaseTables.freeLinearMap
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis) :
    (Fin (boolBasisFreeCount basis) → ZMod 2) →ₗ[ZMod 2]
      (Fin code.variableCount → ZMod 2) where
  toFun free vertex := boolBasisFieldLinear basis free
    (tables.basisIndex P language code hwell basis hresult vertex)
  map_add' first second := by
    funext vertex
    simp
  map_smul' scalar free := by
    funext vertex
    simp

/-- The source's supported assignments are exactly the affine
pullback coordinates of its free parameters. -/
theorem FixedLanguageAffineSupportPhaseTables.freeAssignment_affine
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis)
    (free : Fin (boolBasisFreeCount basis) → ZMod 2) :
    (fun vertex : Fin code.variableCount =>
      if tables.freeAssignment P language code hwell basis hresult
          (fun coordinate => boolOfZModTwo (free coordinate)) vertex = 1
      then (1 : ZMod 2) else 0) =
    tables.freeOffset P language code hwell basis hresult +
      tables.freeLinearMap P language code hwell basis hresult free := by
  funext vertex
  rw [tables.freeAssignment_fieldCoordinate P language code hwell
    basis hresult free vertex]
  exact congrFun
    (boolBasisFieldCoordinate_eq_offset_add_linear basis free)
    (tables.basisIndex P language code hwell basis hresult vertex)

end SymPlGH.Bridge
