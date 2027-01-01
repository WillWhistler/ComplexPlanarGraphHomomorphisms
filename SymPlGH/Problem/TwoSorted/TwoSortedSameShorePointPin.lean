module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleResiduePalette
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionOpenSignature
public import SymPlGH.Problem.TwoSorted.TwoSortedShoreTypedPhysicalSum
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# A coordinate mark on a same-shore kernel

The literal mark selects an exact-field column of the open table.
For a pump with the full-diagonal Ising modulus equations, the pinned
unary has different squared moduli at the base colour and its flip.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom
open PlanarCounting.Statement

noncomputable section

namespace ShoreTyped

variable {I E : Type} [Fintype I] [Fintype E] {G : TwoTerminal I E}
variable {l r : ℕ}

end ShoreTyped

variable {l r : ℕ} {P : Presentation r l}

/-- A named grade-zero right mark whose sole nonzero entry is at `y₀`. -/
structure LiteralRightCoordinatePoint (R : ResiduePalette P)
    (mark : Fin P.rightFields.length) (y₀ : Fin l) (scale : P.field.K) : Prop where
  grade_zero : R.right_grade mark = 0
  scale_ne_zero : scale ≠ 0
  table : ∀ y, P.rightFields.get mark y = if y = y₀ then scale else 0

end
end SymPlGH.TwoSorted
