module

public import SymPlGH.Core.FrobeniusRegularRepresentationTrace
public import SymPlGH.Core.FrobeniusUnitRegularTrace

/-!
# The metric of the supported regular representation

The physical pairing is exactly the Hilbert–Schmidt
pairing of the compressed regular operators. Consequently
in adjoint-compatible split coordinates each block carries
its size as the trace weight.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {X H : Type*} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
variable {m : Matrix X (X × X) ℂ} (P : Matrix X X ℂ) {η : Matrix X Unit ℂ}
variable (E : Matrix X H ℂ) (iso : Eᴴ * E = 1) (range : E * Eᴴ = P)
variable (output : P * m = m)
variable (left_input : m * (P ⊗ₖ (1 : Matrix X X ℂ)) = m)

local notation "A" => frobeniusRegularMatrixAlgebra m E P iso range output left_input
local notation "readPoint" => frobeniusRegularEval P E iso range output left_input η

/-- The unit functional is the ordinary trace of the
represented regular operator. -/
theorem frobeniusRegularEval_unitTrace
    (right_input : m * ((1 : Matrix X X ℂ) ⊗ₖ P) = m)
    (laws : SpecialDaggerFrobeniusMatrix m η P)
    (keepUnit : P * η = η) (unitNorm : (ηᴴ * η) () () = P.trace)
    (T : A) :
    (ηᴴ * (readPoint T).val) () () = (T : Matrix H H ℂ).trace := by
  have adjP : Pᴴ = P := by rw [← range, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have reg := frobeniusUnitValue_eq_leftTrace laws adjP output left_input right_input keepUnit
    unitNorm (readPoint T).val (readPoint T).property
  rw [reg]
  have hT : IntertwinesRightProduct m (extendSupportedOperator E T) := T.property
  have act := hT.eq_leftAction laws.leftUnit (extendSupportedOperator_supported E P iso range T).2
  change (frobeniusLeftAction m (extendSupportedOperator E T * η)).trace = _
  rw [← act, extendSupportedOperator, Matrix.trace_mul_comm, ← Matrix.mul_assoc, iso, Matrix.one_mul]

/-- Unit evaluation identifies the actual physical Hilbert
form with the Hilbert–Schmidt pairing in the regular matrix model. -/
theorem frobeniusRegularEval_pairing_trace
    (right_input : m * ((1 : Matrix X X ℂ) ⊗ₖ P) = m)
    (laws : SpecialDaggerFrobeniusMatrix m η P)
    (keepUnit : P * η = η) (unitNorm : (ηᴴ * η) () () = P.trace)
    (T U : A) :
    ((readPoint T).valᴴ * (readPoint U).val) () () =
      ((T : Matrix H H ℂ)ᴴ * (U : Matrix H H ℂ)).trace := by
  let adjoint : A := ⟨(T : Matrix H H ℂ)ᴴ,
    frobeniusRegularMatrixAlgebra_adjoint_mem E P iso range output left_input laws T.property⟩
  have value := congrArg (fun M : Matrix Unit Unit ℂ => M () ())
    (frobeniusRegularEval_pairing P E iso range output left_input laws T U)
  exact value.trans (frobeniusRegularEval_unitTrace P E iso range output left_input
    right_input laws keepUnit unitNorm (adjoint * U))

end SymPlGH.CopyPartition
