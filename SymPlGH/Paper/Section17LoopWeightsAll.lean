module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAssembly

/-!
# The weights of the loop at every label (Lemma 17.24)

The inputs of the records assembly at the cut carry the weights of the cup of the loop at one label `x₀`: the weights
at `x₀` average every function of `y` over the labels, with the factor `qw`. Lemma 17.24 needs them at every label.

* `cutFieldsWeightsAll`: the inputs by their producers (`CutFields`) have the weights at every label;
* `cutRecordAtWeightsAll`: the same for the inputs at a presentation (`CutRecordAt`);
* `cutRecordCoreWeightsAll`: the same for the inputs of the records assembly (`CutRecordCore`), with their factor `qw`
  and their map `y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter)
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq CutRecordCore.fJ CutRecordCore.dJ

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

section Fields

variable {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab}
  {Dp : ℕ} {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}

/-- **The inputs by their producers have the weights of the loop at every label**: at every label `x₀` the weights
of the cup average every function of `y` over the labels, with the factor `qw`. -/
def cutFieldsWeightsAll (F : CutFields pd R Pl O B f) : Prop :=
  ∀ (x₀ : Lab) (g : F.Y → ℂ), ∑ b, loopWeight (cutPlain pd R Pl).fibre pd.ω pd.ω_memB x₀ b * g (F.y b) =
    F.qw * ((Fintype.card Lab : ℂ)⁻¹ * ∑ x, g (F.y x))

end Fields

/-- **The inputs at a presentation have the weights of the loop at every label.** -/
def cutRecordAtWeightsAll (A : CutRecordAt.{0, 0} Lf hdiag scale frt hr₀ hrh₀ hW₀) : Prop :=
  letI := A.cQ; letI := A.pQ; letI := A.lQ; letI := A.mQ; letI := A.mpQ; letI := A.mlQ; letI := A.fd
  letI := A.fL; letI := A.dL; letI := A.fB; letI := A.dB
  cutFieldsWeightsAll A.F

/-- **The inputs of the records assembly have the weights of the loop at every label**: at every label `x₀` the
weights of the paired cup average every function of `y` over the labels, with the factor `qw`. -/
def cutRecordCoreWeightsAll {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T) : Prop :=
  ∀ (x₀ : I.J₀) (g : I.Y → ℂ), ∑ b, loopWeight I.Pp.fibre I.ω I.toCutPalData.ω_memB x₀ b * g (I.y b) =
    I.qw * ((Fintype.card I.J₀ : ℂ)⁻¹ * ∑ x, g (I.y x))

end SymPlGH.Paper.Section17
