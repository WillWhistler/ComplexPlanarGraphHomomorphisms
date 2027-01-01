module

public import SymPlGH.Encoding.Basic
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun

/-!
# Standard bit-machine endpoint

Polynomial-time claims use mathlib's explicit multi-stack Turing-machine
model and project-owned Boolean-string encodings. `PolytimeComputable` is the
exact-function endpoint (FP-style); `InP` asks for a Boolean decider with an
encoded polynomial-time machine and a semantic correctness proof.

These definitions intentionally do not identify algebraic operation count
with bit complexity. Later evaluator theorems must reach this surface after
proving representation-height and primitive bit-cost bounds.
-/

@[expose] public section

namespace SymPlGH.Complexity

/-- An exact function has a polynomial-time bit implementation when an
explicit standard TM2 witness computes it under the selected encodings. -/
def PolytimeComputable {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) : Prop :=
  Nonempty
    (Turing.TM2ComputableInPolyTime inputEncoding.encode
      outputEncoding.encode function)

/-- Alias emphasising the conventional function-class reading. -/
abbrev InFP {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) : Prop :=
  PolytimeComputable inputEncoding outputEncoding function

/-- The identity function is polynomial-time under every finite-alphabet
encoding. -/
theorem identity_polytime {Input : Type}
    (inputEncoding : BitEncoding Input) :
    PolytimeComputable inputEncoding inputEncoding id :=
  ⟨Turing.idComputableInPolyTime inputEncoding.encode⟩

end SymPlGH.Complexity
