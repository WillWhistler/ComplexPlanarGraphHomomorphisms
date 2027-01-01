module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryHadamardParityCharacterization
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineFourthPower

/-!
# The exceptional unary in the planar Boolean CSP argument

The construction uses the unary `[1,t]` with `t` nonzero and
not a root of unity. The concrete hypotheses needed to exclude the
affine and Hadamard-matchgate classes at arity one are just `t ≠ 0`
and `t⁴ ≠ 1`. The affine exclusion uses the Cai–Fu polynomial
representation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable (P : Presentation 2)

/-- The one-symbol Boolean language consisting of `[1,t]`. -/
def unaryRatioLanguage (t : P.K) : WeightedLanguage P.K 2 where
  signatureCount := 1
  arity := fun _ => 1
  signature := fun _ assignment =>
    if assignment 0 = 0 then 1 else t

/-- The exact unary table as a two-entry vector. -/
def unaryRatioVector (t : P.K) (x : Fin 2) : P.K :=
  if x = 0 then 1 else t

/-- The unary ratio vector is one at `0`. -/
@[simp] theorem unaryRatioVector_zero (t : P.K) :
    unaryRatioVector P t 0 = 1 := by
  simp [unaryRatioVector]

/-- The unary ratio vector is `t` at `1`. -/
@[simp] theorem unaryRatioVector_one (t : P.K) :
    unaryRatioVector P t 1 = t := by
  simp [unaryRatioVector]

end SymPlGH.Bridge
