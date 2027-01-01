module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.NormalizedKrausChannel
public import SymPlGH.Core.Finite.FiniteAnchoredChannelReturns
public import SymPlGH.Core.KrausChannelSpatial
public import SymPlGH.Core.LeftKrausHostTransport

/-!
# Atomic coordinates of an anchored checkerboard return

When the initial expectation has a code atom presentation, the
weighted return is the implementing unitary on the uniform atom.
Zero entries of the weighted return also vanish in the unitary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix ChannelProjection
open scoped Matrix Classical ComplexOrder

variable {C X G : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype X] [DecidableEq X] [Fintype G]

/-- Store the atom matrices in the input-output order of the
adjacent Gram factor. -/
def checkerboardCodeAtomFactor (P : G → Matrix C C ℂ) : Matrix (C × C) G ℂ :=
  Matrix.of fun p g => P g p.2 p.1

variable {H : Matrix C C ℂ} {pass : Matrix (X × C) (C × X) ℂ} {V : Matrix X C ℂ}

variable (hadamard : H.IsHadamard) (blocks : CheckerboardBlockProjections pass)
variable {P : G → Matrix C C ℂ} {W : Matrix C C ℂ}

include hadamard blocks

end SymPlGH.CopyPartition
