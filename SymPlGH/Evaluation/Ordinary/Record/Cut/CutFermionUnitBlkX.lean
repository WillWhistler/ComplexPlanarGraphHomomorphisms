module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitGrades
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The components of the controlled projectors of the typed `X` lie under the block units of their points

Theorem 17.23 (the output tags specify the block and `k`; a tag specifies a full opened point,
including the two centre choices), Lemma 17.16. At
the product points of the opened points of the code and the block points, the component of the controlled projector
of a typed `X` at a point lies, on the regular fibre over the labels of the pairs, under the multiplications by the
block states of the two centre choices of the point (`cutRQX_blk_all`, for block states of size one). The block
units of the units over the pairs are the lifts of these multiplications (the links `hlinkL`, `hlinkR` on the odd
letters). So the components over the pairs lie under the block units of the units (`cutVecUnits_hRQXblk_at`): the
fields `blkXv`, `hRQXblk` of the tags of the units.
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter leftActX splitActX prodStates stateReadX starState
  starStateR stateLetterCross recordZPointsOf readXNorm)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

/-- The components of a reader on the regular fibre at the cut do not depend on the plain palette read. -/
theorem cutCodeFibre_comp_eq {Dp : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
    {y : CompiledLetter Lf.period}
    (rd : (cutPalB pd).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y)))) (a c : J₀ × Bool)
    (t : Fin Dp) :
    codeCompOf (cutCodeFibreR pd R Pl O) rd a c t = codeCompOf (cutCodeFibre pd R Pl O) rd a c t :=
  (GeneratedReading.codeCompOf_openedCodeFibre Pl (cutReadingB pd R) O (cutPlainR pd R Pl) rd a c t).trans
    (GeneratedReading.codeCompOf_openedCodeFibre Pl (cutReadingB pd R) O (cutPlain pd R Pl) rd a c t).symm

variable {D m : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  (zr : ∀ i, z i ≫ R.G pd.Z.proj = z i)
  (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G pd.Z.proj)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.Oz_2 Notation.RgF

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
