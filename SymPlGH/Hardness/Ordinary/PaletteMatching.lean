module

public import SymPlGH.Hardness.Ordinary.AtomRestrict
public import SymPlGH.Hardness.Ordinary.HolantQuotientAccess

/-!
# The lifted palette of a quotient

A palette `P` on `m` colours is lifted to `D` colours through a map
`κ' : Fin D → Fin m` and tied to blocks: each signature is the pullback of a
signature of `P` (left signatures scaled by `w⁻¹` per argument) and vanishes
unless all its arguments share a block (`liftedPalette`). Restricted to the
colours of one block, the lifted palette is the pullback palette of `P`
through the restriction of `κ'` (`restrictPresentation_lifted`). Hence access
of the block of the lifted palette (`atomPaletteAccess_restrict`) gives
access of `P` when `κ'` has fibres of `w` colours on the block
(`atomPaletteAccess_of_lifted`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Quotient

open SymPlGH.Statement
open scoped Classical

variable {D d' m : ℕ} {C B : Type} {K : Type} [Field K]

/-- A signature tied to blocks: zero unless all arguments share a block. -/
def tiedSignature (blockOf : C → B) (colour : Fin D → C) (σ : SymPlGH.Statement.Signature K D) :
    SymPlGH.Statement.Signature K D :=
  ⟨σ.arity, fun x => if ∀ p q, blockOf (colour (x p)) = blockOf (colour (x q)) then σ.table x else 0⟩

/-- **The lifted palette**: pullbacks through `κ'`, left signatures scaled by
`w⁻¹` per argument, tied to blocks. -/
def liftedPalette (κ' : Fin D → Fin m) (w : K) (blockOf : C → B) (colour : Fin D → C)
    (pal : Palette K m) : Palette K D :=
  ⟨pal.left.map fun σ => tiedSignature blockOf colour (pullbackSignature κ' w⁻¹ σ),
    pal.right.map fun σ => tiedSignature blockOf colour (pullbackSignature κ' 1 σ)⟩

/-- The presentation of the lifted palette. -/
def liftedPresentation (P : SymPlGH.Statement.Presentation m) (κ' : Fin D → Fin m) (w : ℕ)
    (blockOf : C → B) (colour : Fin D → C) : SymPlGH.Statement.Presentation D where
  K := P.K
  field := P.field
  algebra := P.algebra
  dimension := P.dimension
  coordinates := P.coordinates
  intoQbar := P.intoQbar
  palette := liftedPalette κ' (w : P.K) blockOf colour P.palette

end SymPlGH.Hardness.Ordinary.Quotient
