module

public import SymPlGH.Paper.Section15PiecesChartExpansion
public import SymPlGH.Paper.Section15PiecesCrossing
public import SymPlGH.Paper.Section15PiecesNumberedExchange

/-!
# The mixed product law of the numbered chart
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker
open SymPlGH.Even.Record (PassReaderNatural)

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
  [Fintype H] [DecidableEq H]

/-- A slice followed on the input side by left multiplication can be put
back in the standard order using the inverse passage through the slice indices. -/
theorem passedSlice_exchange (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A) (Q : RefPassage Λ H ℂ)
    (B : H → Matrix Y Y ℂ) (hnat : PassReaderNatural P.c Q.c B) (h : H) (n : Λ) :
    passedSlice P (B h) * (leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ i, ∑ j, Q.cinv (i,j) (h,n) •
        ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * passedSlice P (B j)) :=
  numbered_exchange_of_entries A hA hmu P hL hU (fun j => passedSlice P (B j))
    (fun j => passedSlice_rightLinear A P (B j)) B Q.cinv (passedSlice_entry P Q B hnat)
    (fun j => passedSlice_unitCols A P hU (B j)) h n

end SymPlGH.Paper.Section15Steps

