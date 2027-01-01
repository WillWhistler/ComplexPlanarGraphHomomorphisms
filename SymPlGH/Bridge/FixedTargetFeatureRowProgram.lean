module

public import SymPlGH.Bridge.FixedTargetFeatureProgram
public import SymPlGH.Bridge.BoundedFeatureCoordinateOrder
public import SymPlGH.Core.PositiveMatrixWordCoordinateHeight
public import SymPlGH.Core.BoundedMonomialFeatures
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed target-feature row

The fixed target's full bounded-feature row is needed by the compact
interpolation search. The unary source degree pays for the list of
canonical exponent rows and for the powers in each exact-field
feature. The printed row stays in that canonical feature order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Lift the single target-feature machine across a physical row of
binary exponent rows, retaining the unary degree unchanged. -/
noncomputable def fixedTargetFeatureRowProgram
    {d : ℕ} (P : Presentation d)
    (B : Matrix X X P.K) :
    Program (ℕ × List (List ℕ)) (List P.K)
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding (listBitEncoding natBitEncoding)))
      (listBitEncoding P.bitEncoding) :=
  retainedWordRow
    ((canonicalFixedTargetFeatureProgram P B).comp
      (swapProduct unaryNatBitEncoding
        (listBitEncoding natBitEncoding)))

/-- The feature row program computes the target features of bounded exponents. -/
theorem fixedTargetFeatureRowProgram_run_bounded
    {d : ℕ} (P : Presentation d)
    (B : Matrix X X P.K)
    (n : ℕ)
    (features : List (BoundedMonomialExponent (X × X) n)) :
    (fixedTargetFeatureRowProgram P B).run
        (n, features.map (boundedExponentBinaryCoordinates n)) =
      features.map fun e =>
        boundedMonomialFeatureVector (X × X) P.K n
          (matrixCoordinates B) e := by
  simp only [fixedTargetFeatureRowProgram,
    retainedWordRow_run, List.map_map,
    Program.comp_run, swapProduct_run]
  apply List.map_congr_left
  intro e _
  exact canonicalFixedTargetFeatureProgram_run P B n e

/-- Print the complete target feature row at the canonical
source-paid bounded-exponent order. -/
noncomputable def canonicalFixedTargetFeatureRowProgram
    {d : ℕ} (P : Presentation d)
    (B : Matrix X X P.K) :
    Program ℕ (List P.K)
      unaryNatBitEncoding (listBitEncoding P.bitEncoding) :=
  (fixedTargetFeatureRowProgram P B).comp
    ((Program.identity unaryNatBitEncoding).fanout
      (boundedFeatureCoordinateOrderProgram (C := X × X)))

/-- The target feature row program computes the bounded-feature row of the fixed target. -/
theorem canonicalFixedTargetFeatureRowProgram_run
    {d : ℕ} (P : Presentation d)
    (B : Matrix X X P.K) (n : ℕ) :
    (canonicalFixedTargetFeatureRowProgram P B).run n =
      (boundedFeatureCoordinateOrder (C := X × X) n).map
        fun e => boundedMonomialFeatureVector (X × X) P.K n
          (matrixCoordinates B) e := by
  simp only [canonicalFixedTargetFeatureRowProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run]
  rw [← boundedFeatureCoordinateOrder_binaryRows]
  exact fixedTargetFeatureRowProgram_run_bounded P B n
    (boundedFeatureCoordinateOrder (C := X × X) n)

end SymPlGH.Bridge
