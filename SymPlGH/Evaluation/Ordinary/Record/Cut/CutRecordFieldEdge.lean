module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAssembly

/-!
# A record field with the edge roles, and the controlled projectors of the cut palette data

See Section 17.

The record field of the unit tags exists (`nonempty_physRecordField_cover`, the unit tags being algebraic), and the
role of every edge coupon has its parity (`exists_physRecordField_edgeParity`). The controlled projectors of the palette
data read at a chart are the controlled projectors of the chart at its scales (`cutPd_RQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity ZChart)
open PlanarCounting.Statement SymPlGH.GHStatement

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- **A record field of the unit tags whose edge roles have their parity** (Lemma 17.27). -/
theorem exists_physRecordField_edgeParity :
    ∃ Rf : PhysRecordField P (physCover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) ∅),
      ∀ o, RoleParity (physRoleOf (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf
        ((physRoles (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf).coupon (.edge o))) := by
  obtain ⟨Rf⟩ := nonempty_physRecordField_cover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) ∅
    PhysTagsC.unit_algebraic fun z hz => absurd hz (Finset.notMem_empty z)
  exact ⟨Rf, fun o => by rw [physRoles_roleOf_coupon]; exact trivial⟩

variable [NeZero Lf.period]

/-- **The controlled projectors of the palette data at a chart** are the controlled projectors of the chart at its
scales. -/
theorem cutPd_RQ
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hZproj : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (cCopy cCounit cA cX cV : ℂ) (sc : CompiledLetter Lf.period → ℂ)
    (x : Fin (Fintype.card (CompiledLetter Lf.period))) :
    (cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj cCopy cCounit cA cX cV sc).RQ x =
      cutRQc _ _ Z cA cX cV ((compiledLetterIdx Lf.period).symm x) :=
  rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
