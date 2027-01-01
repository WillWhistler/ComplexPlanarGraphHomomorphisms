module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineFields
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplAlg

/-!
# Algebraic implementers of the line gates at the cut

Section 17 (the
implementer has algebraic entries), Lemma 17.27.

The operator at a position of a word with the units conjugated by an implementer is the combination of the operators
of the units by the conjugation coefficients (`cutShape_unitConjF`). So a unit law of a gate at a pair of labels is a
linear law in these coefficients; with algebraic units and an algebraic gate it holds for an algebraic implementer
with the same block map as soon as it holds for some implementer (`exists_algebraic_impl_of_law`). Applied to the
implementers of the neutral isomorphism of a field line this gives algebraic implementers for the left laws of the
even and odd weights and for both laws of the line exchange (`cutUnits_evenFieldL_alg`, `cutUnits_oddFieldL_alg`,
`cutUnits_exchL_alg`, `cutUnits_exchR_alg`); the right laws of the weights hold for the trivial implementer, which is
algebraic (`unitImpl_refl_alg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette stateGenH StateMatrixUnits PointsOrth)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

universe u v

namespace Ribbon

section Shape

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  {F : Alphabet (PLetter Lf.period)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)} {Rg : RegularFibre F J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Shape

end Ribbon

namespace Ribbon

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

section Gates

end Gates

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
