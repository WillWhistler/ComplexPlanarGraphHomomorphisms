module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutStrandProduct
public import SymPlGH.Evaluation.Ordinary.ReadingProductLaws

/-!
# The Frobenius law of the product of the strand at the cut

Lemma 17.16 (the restricted COPY product of `N`), Lemmas 17.16 and 17.27.

The product of the strand read in the range of a compiled letter equal to `A` satisfies the Frobenius law
(`mulCutAt_frobenius`): the inclusion of the range is a unitary isomorphism, and the read product of the strand is
Frobenius (`Palette.mulReadA_frobenius`, `frobenius_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette StateMatrixUnits lmulA rmulA mulReadA
  unitReadA)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **The product of the strand at the cut satisfies the Frobenius law.** -/
theorem mulCutAt_frobenius (c : CompiledLetter Lf.period) (hc : c = .even) :
    (_ ◁ (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd c hc)) ≫ (α_ _ _ _).inv ≫
        (mulCutAt pd Rd c hc ▷ _) =
      mulCutAt pd Rd c hc ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd c hc) := by
  subst hc
  exact frobenius_transport (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutOut_incl (pd := pd) (Rd := Rd) .even)
    (adjoint_cutIncl (pd := pd) (Rd := Rd) .even) _ (Palette.mulReadA_frobenius _ _ Rd)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
