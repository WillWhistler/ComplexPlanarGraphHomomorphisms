module

public import SymPlGH.Core.HadamardClassReaderBasis
public import SymPlGH.Core.Physical.PhysicalRegularCodeReader

/-!
# Reading a neutral carrier in a Hadamard class chart

The neutral code passage has zero blocks between distinct
carrier classes. Within each class its entries come from
the Hadamard row-pair projectors. Reading one output at the
chosen code point gives the classwise column projections.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {D L : Type*} [Fintype D] [DecidableEq D] [DecidableEq L]

/-- The neutral passage matrix in the indicated class coordinates. -/
def hadamardClassCodePassage (K : L → Matrix D D ℂ) :
    Matrix ((D × L) × D) (D × (D × L)) ℂ :=
  Matrix.of fun ⟨⟨x, l⟩, e⟩ ⟨j, y, k⟩ =>
    if l = k then
      (Fintype.card D : ℂ)⁻¹ * (K l x e * star (K l y e)) *
        star (K l x j * star (K l y j))
    else 0

variable [Fintype L]

end SymPlGH.CopyPartition
