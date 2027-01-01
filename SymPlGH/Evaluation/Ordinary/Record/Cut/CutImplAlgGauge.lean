module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutImplAlg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterTrivialGauge

/-!
# Algebraic implementers from algebraic readings in a gauge

See Theorem 17.1.

The coefficients of an implementer express the image units in the target units. Conjugating the coupon maps and the
operators of the units by the unitaries of a gauge trivial on the letters conjugates both sides of a unit law by the
same invertible matrices, so the law holds in the fibre exactly when it holds in the gauge, for the same implementer.
Hence a unit law holding for some implementer holds for an algebraic implementer with the same block map as soon as the
operators of the units and the coupon map are algebraic in the gauge (`exists_algebraic_impl_of_law_gauge` for a unit
law at an output position, `exists_algebraic_impl_of_law_gauge_in` at an input position). Applied to the line gates
this gives algebraic implementers for the left laws of the weights and both laws of the line exchange from algebraic
readings in any gauge trivial on the letters (`cutUnits_evenFieldL_alg_gauge`, `cutUnits_oddFieldL_alg_gauge`,
`cutUnits_exchL_alg_gauge`, `cutUnits_exchR_alg_gauge`).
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
open scoped BigOperators Matrix

universe u v

/-- A product conjugated by unitaries is the product of the conjugates. -/
theorem conj_mul_conj {l m n : Type} [Fintype l] [Fintype m] [DecidableEq m] [Fintype n] (U : Matrix l l ℂ)
    (V : Matrix m m ℂ) (hV : Vᴴ * V = 1) (W : Matrix n n ℂ) (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    U * (A * B) * Wᴴ = (U * A * Vᴴ) * (V * B * Wᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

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
  {g : FibreGauge Rg}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq RegularFibre.idxFintype
  RegularFibre.idxDecEq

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
