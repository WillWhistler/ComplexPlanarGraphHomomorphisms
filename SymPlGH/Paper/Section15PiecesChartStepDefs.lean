module

public import SymPlGH.Paper.Section15PiecesChartWordPassNatural
public import SymPlGH.Paper.Section15PiecesChartGramColumns

/-!
# The first action and partial closure for the Gram of a string
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

variable {U H Y W X : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
  [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

/-- Place a family of slices in consecutive columns. -/
def chartSliceArray (B : H → Matrix Y Y ℂ) : Matrix Y (H × Y) ℂ :=
  Matrix.of fun i j => B j.1 i j.2

/-- Lift the passage through the first letter beside the numbering. -/
def chartStepPass (U : Type) [DecidableEq U] (P : Matrix (Y × W) (W × Y) ℂ) :
    Matrix ((U × Y) × W) ((U × W) × Y) ℂ :=
  ((1 : Matrix U U ℂ) ⊗ₖ P).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

/-- The first action with the tail bundle passed through the doubled wire. -/
def chartStepAct (U : Type) [DecidableEq U] (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ) :
    Matrix ((U × Y) × W) (((U × H) × W) × Y) ℂ :=
  Matrix.of fun i j => if i.1.1 = j.1.1.1 then
    (B j.1.1.2 * passageBlock P i.2 j.1.2) i.1.2 j.2 else 0

/-- Place a matrix behind the first wire. -/
def chartStepAfter (c : Matrix (Y × U) (U × Y) ℂ) (G : Matrix (U × X) (U × X) ℂ) :
    Matrix ((U × Y) × X) ((U × Y) × X) ℂ :=
  (cᴴ ⊗ₖ (1 : Matrix X X ℂ)) *
    ((1 : Matrix Y Y ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
    (c ⊗ₖ (1 : Matrix X X ℂ))

/-- Close the letter after an operator acting on the first wire with a remaining bundle. -/
def chartStepClose (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ)
    (G : Matrix ((U × Y) × W) ((U × Y) × W) ℂ) : Matrix ((U × H) × W) ((U × H) × W) ℂ :=
  ptrR ((chartStepAct U B P)ᴴ * G * chartStepAct U B P)

/-- The string slices in the splitting before the final reindexing. -/
def chartStepSlices (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ)
    (C : W → Matrix X X ℂ) (h : H × W) : Matrix (Y × X) (Y × X) ℂ :=
  ∑ w, (B h.1 * passageBlock P w h.2) ⊗ₖ C w

end SymPlGH.Paper.Section15Steps

