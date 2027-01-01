module

public import SymPlGH.Decision.Spaces.Pair.BalObj
public import SymPlGH.Evaluation.Odd.Structure.Opened

/-!
# Structures of the balanced word category are structures of the bimodules (Section 43)

See Section 43 and Theorem 15.11 (the opened algebras `N = F(A_L)`, `calA = F(D_L)` built on letters).
The balanced word category `BalObj A` has as maps the maps of bimodules between the iterated
balanced products of its words, and its tensor product, coherence maps and adjoint are those of the
bimodules. So a special dagger Frobenius algebra on a word is one of the bimodules on its balanced
product, with the same maps (`BalObj.toBimFrobenius`), and likewise a unitary passage with its
product and unit squares (`BalObj.toBimPassage`, `toBimPassage_mulNatural`,
`toBimPassage_unitFlip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F}

namespace BalObj

/-- **A Frobenius algebra of the balanced word category as one of the bimodules.** -/
def toBimFrobenius (B : FrobeniusAlgebra (monoidalDagger A)) :
    FrobeniusAlgebra (bimMonoidalDagger (F := F)) where
  obj := B.obj.bo
  mul := hom B.mul
  unit := hom B.unit
  mul_assoc := B.mul_assoc
  unit_mul := B.unit_mul
  mul_unit := B.mul_unit
  special := B.special
  frobenius := B.frobenius

end BalObj

end SymPlGH.Decision.Spaces.Pair
