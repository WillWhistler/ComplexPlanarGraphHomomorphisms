module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeM13PhysicalValue
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterSourceProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterCircleFree

@[expose] public section

attribute [local simp] Function.swap

/-!
# Paid cubic gadget 13 starter

The physical two-port diagram is a width-one operator.  Its operator
matrix has the transpose convention imposed by the ordered bottom/top
ports.  The paid right starter turns that physical power back into the
literal top/bottom M13 power and appends the named right generator.
-/

namespace SymPlGH.Bridge

open SymPlGH.Diagram.OrderedGadget
open scoped Matrix

variable {K : Type} [Field K]

/-- The `M13` operator has the transposed entries of Kowalczyk's matrix `M13`. -/
theorem guoWilliamsThreeM13ActualOperator_matrix
    (a b : K) (row column : Fin 2) :
    (guoWilliamsThreeM13ActualOperator a b).val.operatorMatrix
      ![row] ![column] =
      kowalczykDegreeThreeM13 a b column row := by
  have hboundary : operatorAssignment 1 ![row] ![column] =
      ![column,row] := by
    funext port
    fin_cases port <;> rfl
  calc
    _ = (kowalczykDegreeThreeM13Gadget a b).evaluate
          (operatorAssignment 1 ![row] ![column]) := rfl
    _ = (kowalczykDegreeThreeM13Gadget a b).evaluate
          ![column,row] := by rw [hboundary]
    _ = (kowalczykDegreeThreeM13ActualBoundary a b).sourceValue
          ![column,row] := rfl
    _ = _ := by
      rw [kowalczykDegreeThreeM13ActualBoundary_value,
        kowalczykDegreeThreeM13SpinNetwork_matrix]

/-- The operator matrix of the `M13` operator is the transpose of `M13`. -/
theorem guoWilliamsThreeM13ActualOperator_transpose
    (a b : K) :
    (show Matrix (Fin 2) (Fin 2) K from
      fun row column =>
        (guoWilliamsThreeM13ActualOperator a b).val.operatorMatrix
          ![row] ![column]) =
      (kowalczykDegreeThreeM13 a b)ᵀ := by
  ext row column
  exact guoWilliamsThreeM13ActualOperator_matrix a b row column

/-- The paid literal right-shore starter gives the M13 transition power
followed by the right binary generator. -/
theorem guoWilliamsThreeM13RightStarterPowerProgram_value
    (a b : K)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (markers : List Unit) (u v : Fin 2) :
    ((actualWidthOneRightStarterPowerProgram
        (guoWilliamsF2Palette a b)
        (guoWilliamsF2GeneratorBoundary a b) signatureEncoding
        (guoWilliamsThreeM13ActualOperator a b)).run
      markers).toFormalBoundary.sourceValue ![u,v] =
      ((kowalczykDegreeThreeM13 a b ^ markers.length) *
        guoWilliamsGenerator a b) u v := by
  rw [actualWidthOneRightStarterPowerProgram_value]
  have hpow :
      (show Matrix (Fin 2) (Fin 2) K from
        fun row column =>
          ((guoWilliamsThreeM13ActualOperator a b).val.operatorMatrix ^
            markers.length) ![column] ![row]) =
        kowalczykDegreeThreeM13 a b ^ markers.length := by
    calc
      _ = (show Matrix (Fin 2) (Fin 2) K from
          fun row column =>
            ((guoWilliamsThreeM13ActualOperator a b).val.operatorMatrix ^
              markers.length) ![row] ![column])ᵀ := rfl
      _ = ((show Matrix (Fin 2) (Fin 2) K from
          fun row column =>
            (guoWilliamsThreeM13ActualOperator a b).val.operatorMatrix
              ![row] ![column]) ^ markers.length)ᵀ := by
            rw [guoWilliams_widthOne_matrix_pow]
      _ = _ := by
        rw [Matrix.transpose_pow,
          guoWilliamsThreeM13ActualOperator_transpose,
          Matrix.transpose_transpose]
  rw [hpow, guoWilliamsGeneratorBoundary_rightMatrix]

/-- The `M13` right starter power boundary has no closed circles. -/
theorem guoWilliamsThreeM13RightStarterPowerProgram_circles_zero
    (a b : K)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (markers : List Unit) :
    ((actualWidthOneRightStarterPowerProgram
        (guoWilliamsF2Palette a b)
        (guoWilliamsF2GeneratorBoundary a b) signatureEncoding
        (guoWilliamsThreeM13ActualOperator a b)).run
      markers).val.shape.circles = 0 := by
  rw [actualWidthOneRightStarterPowerProgram_circles,
    actualFixedPowerWidthOneProgram_circles,
    show (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles = 0 from rfl,
    guoWilliamsThreeM13ActualOperator_circles_zero]
  simp

end SymPlGH.Bridge
