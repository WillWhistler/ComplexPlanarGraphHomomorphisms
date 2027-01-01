module

public import SymPlGH.Problem.Paid.PaidChargedSchurReader
public import SymPlGH.Problem.DoubleDiamondPinching
public import SymPlGH.Problem.ProfileTraceEquality
public import SymPlGH.Problem.UniformNeutralQuotient

@[expose] public section

attribute [local simp] Function.swap

/-!
# The charged path on a uniform physical cover

Each of the two private vertices contributes its original fibre
count. The two exposed phases survive the sandwich with opposite
signs and cancel exactly against its transposed parallel copy.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TypedIncidence
open Matrix
open scoped Classical Matrix BigOperators ComplexOrder

variable {q colours : ℕ} {K : Type} [Field K]

local notation "C" => Fin colours

end SymPlGH.TwoSorted
