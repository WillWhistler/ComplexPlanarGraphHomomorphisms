module

public import SymPlGH.Core.Code.CodeDiagramMatrices
public import SymPlGH.Core.OrderedCablePassageUnitarity

/-!
# A unitary code passage is natural on the generated Hom spaces

The four seed equations suffice for the ordered passage of a
carrier through the diagram category. The ordered passage is
unitary at each width, so the generator check also propagates
through adjoints. The equation is linear in the inserted diagram.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CodeDiagramSeed

open CopyPartition
open scoped Matrix

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]
variable {A : Type} [Fintype A] [DecidableEq A]
variable (P : Matrix (A × I) (I × A) ℂ)

/-- Naturality of each generating code label for the successive
right-to-left passage of the given carrier. -/
structure NaturalSeed : Prop where
  mul : MatrixPassNatural (orderedCablePassage P 2) (orderedCablePassage P 1) S.mul
  unit : MatrixPassNatural (orderedCablePassage P 0) (orderedCablePassage P 1) S.unit
  vacuum : MatrixPassNatural (orderedCablePassage P 0) (orderedCablePassage P 1) S.vacuum
  exchange : MatrixPassNatural (orderedCablePassage P 2) (orderedCablePassage P 2) S.exchange

/-- The two-wire exchange read using the two single-wire basis labels. -/
def exchangePassage : Matrix (I × I) (I × I) ℂ :=
  let one : I ≃ CodeWordIndex I 1 := (Equiv.funUnique (Fin 1) I).symm
  let two := (one.prodCongr one).trans (Fin.appendEquiv 1 1)
  S.exchange.submatrix two two

end SymPlGH.CodeDiagramSeed
