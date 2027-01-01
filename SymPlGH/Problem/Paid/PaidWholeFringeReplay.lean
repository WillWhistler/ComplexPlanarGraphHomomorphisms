module

public import SymPlGH.Problem.Native.NativeOwnerPaidExpansion
public import SymPlGH.Core.Native.NativeWholeFringeReplay

/-!
# Pay for a whole-word fringe replay

The original cap and cup are used as whole marked maps.
The replay uses the left and right decoder once each, and
retains the exact field payment for the ordered recipe.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut

open SymPlGH.NativeOwner
open SymPlGH.FixedReference
open CategoryTheory MonoidalCategory ExactPairing

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ}

local notation "E" => MarkedOwnerCut.Category R embed

variable {U W Wd L Right Host : MarkedOwnerCut.Category R embed} [ExactPairing W Wd]

set_option backward.isDefEq.respectTransparency.types false in
/-- The left decoder and the original passage are followed by
the cap on the two adjacent ends of the old word. -/
def PaidObject.replayFringeCap (u : PaidObject U) (w : PaidObject W) (dual : PaidObject Wd)
    (l : PaidObject L) {F : U ⟶ L} {passage : L ⊗ W ⟶ W ⊗ L}
    (decoder : u.Pay l F) (move : (l.tensor w).Pay (w.tensor l) passage)
    (cap : (dual.tensor w).Pay (PaidObject.empty (R := R) (embed := embed)) (ε_ W Wd)) :
    (dual.tensor (u.tensor w)).Pay l (replayFringe F passage) := by
  change (dual.tensor (u.tensor w)).Pay l
    (Wd ◁ ((F ▷ W) ≫ passage) ≫ (α_ Wd W L).inv ≫ (ε_ W Wd) ▷ L ≫ (λ_ L).hom)
  let carry := (decoder.tensor w.identity).comp move
  simpa only [id_tensorHom,tensorHom_id,Category.assoc,carry] using
    (dual.identity.tensor carry).comp ((dual.assocInv w l).comp ((cap.tensor l.identity).comp l.leftUnit))

end SymPlGH.TwoSorted.MarkedOwnerCut
