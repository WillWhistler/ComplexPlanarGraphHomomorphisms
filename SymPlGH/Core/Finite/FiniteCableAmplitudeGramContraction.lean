module

public import Mathlib

/-!
# Finite contraction for the group-copy amplitude Gram

This is the scalar algebra behind the first Gram gadget.
The cable alphabet is finite with a supplied binary operation. The two mark tables
can contain zeros and arbitrary phases; no positivity assumption is
needed for the contraction identity.

The code here says nothing about whether the corresponding tensor
network has an actual planar embedding. That is a separate physical
resource.
-/

@[expose] public section

namespace SymPlGH.Core

variable {F A : Type*} [Field F] [Fintype A] [DecidableEq A]

/-- Copy one cable state to the original and conjugate mark effects. -/
def cableAmplitudeContraction
    (copy : A → A → A → F) (mark conjugateMark : A → F)
    (state : A) : F :=
  ∑ first : A, ∑ second : A,
    copy state first second * mark first * conjugateMark second

/-- The finite table contraction of one uniform state, one copy,
two multiplications, and two unary amplitude effects. The variables
are kept explicit to match the physical gluing theorem. -/
def cableGramContraction
    (uniform : A → F) (copy multiply : A → A → A → F)
    (amplitude : A → F) (left right : A) : F :=
  ∑ state : A, ∑ first : A, ∑ second : A,
    ∑ firstOutput : A, ∑ secondOutput : A,
      uniform state * copy state first second *
        multiply first left firstOutput *
        multiply second right secondOutput *
        amplitude firstOutput * amplitude secondOutput

end SymPlGH.Core
