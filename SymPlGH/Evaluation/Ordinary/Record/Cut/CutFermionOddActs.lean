module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBlockLinkX
public import SymPlGH.Evaluation.Ordinary.Palette.StateXOddPoints

/-!
# The actions of points from any object on the odd letters at the cut

See Lemmas 17.16 and 17.19. Let `z : W → A` be a point of the strand
from an object, read in the range of `A`. In the ranges of the letters, the left action of the point through the
left action `actLX` of the assembly is the conjugate of the left action of `z` on the odd strand (`lmulW_actLX`), and
its right action through `actRX` is the conjugate of the split's right action (`rmulW_actRX`). For `W = 𝟙` these are
`pointLMul_actLX` and `pointRMul_actRX`. The odd points of the neutral part at the cut, which are maps from the
fermion, act this way.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter leftActX splitActX leftReadX splitReadX leftActXW
  splitActXW)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

/-- **In the ranges of the letters, the left action of a point from an object on an odd letter is the conjugate of
the left action of the point on the odd strand.** -/
theorem lmulW_actLX (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (o : Bool) {W : DaggerKaroubi d.toComplexDagger}
    (z : W ⟶ R.w αA) :
    ((z ≫ cutOutEven pd R _ cutL_even_eq) ▷ (cutReadingB pd R).w (.letter (cutL (.odd o)))) ≫
        ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actLX pd o) =
      (W ◁ cutInclTo pd R _ _ (cutL_eq (.odd o))) ≫ leftActXW _ _ R o z ≫ cutOutFrom pd R _ _ (cutL_eq (.odd o)) := by
  have hoi := cutOutEven_inclTo pd R _ cutL_even_eq
  rw [G_actLX pd R T Rf o, Iso.inv_hom_id_assoc, conjAt21_eq, comp_whiskerRight, Category.assoc,
    ← Category.assoc (cutOutEven pd R _ cutL_even_eq ▷ _), whiskerRight_comp_tensorHom, hoi, id_tensorHom,
    ← whisker_exchange_assoc]
  unfold leftActXW
  simp only [Category.assoc]

/-- **In the ranges of the letters, the right action of a point from an object on an odd letter is the conjugate of
the split's right action of the point on the odd strand.** -/
theorem rmulW_actRX (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (o : Bool) {W : DaggerKaroubi d.toComplexDagger}
    (z : W ⟶ R.w αA) :
    ((cutReadingB pd R).w (.letter (cutL (.odd o))) ◁ (z ≫ cutOutEven pd R _ cutL_even_eq)) ≫
        ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actRX pd o) =
      (cutInclTo pd R _ _ (cutL_eq (.odd o)) ▷ W) ≫ splitActXW _ _ R o z ≫ cutOutFrom pd R _ _ (cutL_eq (.odd o)) := by
  have hoi := cutOutEven_inclTo pd R _ cutL_even_eq
  rw [G_actRX pd R T Rf o, Iso.inv_hom_id_assoc, adjoint_conjAt12_eq, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← Category.assoc (_ ◁ cutOutEven pd R _ cutL_even_eq), whiskerLeft_comp_tensorHom, hoi,
    tensorHom_id, whisker_exchange_assoc]
  unfold splitActXW
  simp only [Category.assoc]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
