module

public import SymPlGH.Evaluation.Ordinary.Palette.StateOpeningDatum
public import SymPlGH.Evaluation.Ordinary.Record.PhysWordGen

/-!
# The opening datum at the palette of the physical record tables

See Lemmas 17.27, 17.16 and 17.9. The collected words of the physical record tables are the blocks
of trivial total probe charge
(`PhysBlock`), so each of them has trivial total probe charge on the aggregate probe (`physWords_neutral`). This is
the hypothesis of `stateOpening_elim` at the palette of the physical record tables (`physPaletteData`,
`physWords`): every proposition that holds for all opening data of that palette holds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.GHStatement (Presentation)
open SymPlGH.Evaluation.Parity (liftMoment)
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData probeLineBlock_neutral)

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

/-- **The collected words of the physical record tables have trivial total probe charge** (Lemma 17.9):
the hypothesis `hneutral` of `stateOpening_elim` at the palette of the physical record tables. -/
theorem physWords_neutral (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    ((physWords Lf hdiag scale frt hr₀ hrh₀ hW₀ w).map
      (lineProbeCharge Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag
        (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).scale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).frt
        (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).odd₀ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).lt₀
        (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).live₀)).prod = 1 :=
  probeLineBlock_neutral (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) w

end SymPlGH.Evaluation.Ordinary.TypedRecord
