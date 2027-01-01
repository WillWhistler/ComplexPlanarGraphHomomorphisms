module

public import SymPlGH.Problem.Native.NativeSingletonCommonWord
public import SymPlGH.Problem.SingletonSquareColours

/-!
# Cancellation of the actual right-word envelope and its mate
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "K" => P.field.K

variable (conj : P.field.K →+* P.field.K) (chart : FieldReaderClassChart conj (leftSquareRows P) q)
    (singleton : chart.width = 1) (positive : 0 < q)
    (compatible : ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))

end SymPlGH.TwoSorted.FieldReaderCycle
