module

public import SymPlGH.Evaluation.Frames.RegularProjection

/-!
# The regular projections of two codes pass every carrier

The projection of the frame onto its regular summand is natural for the
passage of every carrier ("crossings extend to words by cabling"). For two codes `s`, `t` of a
`CodeFamily`, the tensor product of their regular projections is natural for the successive cabled
passages of the two frames through a carrier (`CodeFamily.cable_regular_pair`), from the one-code
law `cable_regular` and `MatrixPassNatural.kronecker`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **Two-code cable law**: the tensor product of the regular projections of `s` on `n + 2` slots
and of `t` on `m + 2` slots is natural for the successive cabled passages through a carrier. -/
theorem cable_regular_pair {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (s t : σ)
    (n m : ℕ) :
    MatrixPassNatural
      (successiveCablePassage (orderedCablePassage (P.pass s) (n + 2))
        (orderedCablePassage (P.pass t) (m + 2)))
      (successiveCablePassage (orderedCablePassage (P.pass s) (n + 2))
        (orderedCablePassage (P.pass t) (m + 2)))
      (F.regularProjection s n ⊗ₖ F.regularProjection t m) :=
  MatrixPassNatural.kronecker (F.cable_regular s P n) (F.cable_regular t P m)

end CodeFamily

end SymPlGH.Evaluation.Frames
