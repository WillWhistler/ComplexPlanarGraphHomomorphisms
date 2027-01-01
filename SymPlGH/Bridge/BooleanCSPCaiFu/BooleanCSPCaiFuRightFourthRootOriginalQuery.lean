module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityRightHadamardUnary
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityBasisQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightUnarySubstitution

/-!
# Original-palette query for the transformed right unary

An actual right unary over the original palette realizes a normalized
projective unary with a nonzero physical scalar. First remove that
adjoined unary by the paid gadget substitution, then change back from
the Boolean Hadamard basis without changing the planar code word.
The source retains the transformed original palette and its one
transformed appended row; no transformed pin is asserted to be a
named original-palette symbol.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The appended row in the transformed source is an exact one pin
when the original projective weight is `-1`. -/
theorem caiFuHadamardProjectiveRight_pin_one
    (P : Presentation 2) [CharZero P.K] (state : Fin 2) :
    (Holographic.rightSignature
      (caiFuHadamardMatrix (F := P.K))
      (caiFuProjectiveUnarySignature (-1 : P.K))).table ![state] =
      if state = 1 then 1 else 0 := by
  rw [caiFuProjectiveRightUnary_hadamard_table]
  fin_cases state <;> norm_num

end SymPlGH.Bridge
