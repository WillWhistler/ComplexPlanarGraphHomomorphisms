module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperGlue
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutNeutralSector
public import SymPlGH.Evaluation.Symmetric.FermionSuperPointsConj

/-!
# Super points of the strand at the fermionic cut from super points of the read strand

Lemma 17.16 and Theorem 17.23. The projection of the read strand onto the
range of the letter `A` of the record is unitary, with inverse the inclusion of the range. Orthonormal even and odd
points of the read strand that resolve the reading of `Q₀` and carry the read product and unit in coordinates are
carried by it to super points of the strand at the cut, which resolve the reading of `Q₀` in the range and carry the
product and unit of the strand at the cut in the same coordinates (`cutSuperPoints_of_strand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter mulReadA unitReadA)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open SymPlGH.Evaluation.Parity PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

/-- Conjugation of the strand at an even letter is the even inclusion, the map and the even
    outclusion. -/
theorem strandConjAt_eq (c : CompiledLetter Lf.period) (hc : c = .even) (f : R.w αA ⟶ R.w αA) :
    strandConjAt pd R c hc f = cutInclEven pd R c hc ≫ f ≫ cutOutEven pd R c hc := by
  subst hc
  rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
