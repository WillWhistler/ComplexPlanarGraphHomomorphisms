module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLegPoints

/-!
# The maps with code legs of the atoms of the compiled expression

A reader is a single controlled tensor with columns given by these operators; each code port is routed to this
region along its path in the tree, crossing each physical edge by its passage (Lemma 17.27).

Every atom of the compiled expression with references carries a ray-realized map with free code legs
(`atomLegMap`) whose fibre decomposes at the opened points (`atomLeg_decomp`):
* a coupon, with no leg, its generated map (`legDecomp_noLeg`);
* a reader, with one leg, its controlled tensor `R : x → κ ⊗ x` followed by the passage of the code
  past its letter, read along the components of its fibre at the opened points
  (`legDecomp_codeLeft`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open scoped Kronecker

namespace CodeLegs

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ} {C : CodeFibre Φ D}

end CodeLegs

namespace Ribbon

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {n : ℕ} {S : CouponSignature n}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) (σ' : Fin n → ι)
  -- the generated maps of the coupons
  (gC : ∀ a : RefAtom (withReaders S),
    Mat F.dim (ofList (someL σ') ((withReaders S).input a.1)) (ofList (someL σ') ((withReaders S).output a.1)))
  (hgC : ∀ a, RReal (gC a))
  -- the controlled tensors of the readers and the passages of the code past their letters
  (rd : ∀ a : RefAtom (withReaders S),
    Mat F.dim (ofList (someL σ') ((withReaders S).input a.1)) (.tensor codeLetter (ofList (someL σ') ((withReaders S).output a.1))))
  (hrd : ∀ a, RReal (rd a))
  (pass : ∀ a : RefAtom (withReaders S),
    Mat F.dim (.tensor codeLetter (ofList (someL σ') ((withReaders S).output a.1)))
      (.tensor (ofList (someL σ') ((withReaders S).output a.1)) codeLetter))
  (hpass : ∀ a, RReal (pass a))

/-- The inverse right unitor is real. -/
theorem rReal_unitR (Y : Word (Option ι)) :
    RReal (ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit).symm : Mat F.dim Y (.tensor Y .empty)) :=
  (RReal.of_diagram (F := F) (.adjoint (.unitR Y))).congr (ofEquiv_adj _)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
