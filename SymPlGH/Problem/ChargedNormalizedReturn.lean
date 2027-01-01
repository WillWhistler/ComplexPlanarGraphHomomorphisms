module

public import SymPlGH.Problem.Actual.ActualBinaryEndpointLoops
public import SymPlGH.Problem.Twin.TwinChargedQuotient

@[expose] public section

attribute [local simp] Function.swap

/-!
# Normalizing a charged return by endpoint loops

Two opposite copies of the charged Gram cancel their boundary
amplitudes. Inverse diagonal loops divide by the Gram diagonal on
each shore, cancelling the fixed fibre denominator.
-/

noncomputable section

namespace SymPlGH.GHStatement.TwinSplitDatum

open scoped Matrix

variable {q m : ℕ} {P : Presentation q} (D : TwinSplitDatum P m)

/-- The symmetric diagonal normalization of a class Gram table. -/
def normalizedClassReturn (G : Matrix (Fin m) (Fin m) P.field.K) :
    Matrix (Fin m) (Fin m) P.field.K :=
  fun c d => (G c d * G d c) / (G c c * G d d)

end SymPlGH.GHStatement.TwinSplitDatum
