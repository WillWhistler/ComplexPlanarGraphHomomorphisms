module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAssembly
public import SymPlGH.Paper.Section17LoopWeightsTransfer
public import SymPlGH.Paper.Section17ReaderAdjPlainPred

/-!
# Inputs at the cut from their producers, with the weights of the loop at every label

The weights of the loop and the reader adjoints pass together through `CutFields.inputs_weightsAll`
(Lemmas 17.24 and 17.29).
-/

@[expose] public section

attribute [local simp] Function.swap

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity ZChart zChartL)
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal)
open Matrix

section Compress

variable {q' : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q') (Fin q') K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P' : Palette.PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

end Compress

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

section Data

variable [NeZero Lf.period]

end Data

section Core

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (statePalette GradeTagsA GradedMulR gradeOf lmulA rmulA unitReadA
  StateMatrixUnits)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] (B : ℕ)
  (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))

open scoped Notation.Tu Notation.Rg_Pp

set_option hygiene false in
local notation "Cf" => cutCodeFibre pd R Pl O

open scoped Notation.mL_mR SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

end Core

section Passage

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (statePalette)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

end Passage

section CoreDef

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (statePalette)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable [NeZero Lf.period] {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab}
  {Dp : ℕ} {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}

/-- **The inputs of the records assembly at the cut with algebraic tables from their producers, with the weights of the loop at every label** (Theorem 17.1): the
inputs `CutFields.core` through the fixed-table transfer, the cups of the letters of the record palette at refined
tags being algebraic. -/
theorem CutFields.inputs_weightsAll (F : CutFields pd R Pl O B f)
    (hW : SymPlGH.Paper.Section17.cutFieldsReadsAll F) :
    ∃ I : CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀), SymPlGH.Paper.Section17.cutRecordReadsAll I.toCutRecordCore :=
  cutRecordInputs_of_core_weightsAll F.core hW.1 (F.readerAdj hW.2) (fun x i j => by
    exact Palette.recordZ_cupF_algebraic (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀) (compiledLetterIdx Lf.period).symm
      (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z x i j)

end CoreDef

section Presentation

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-- **The inputs at the cut with algebraic tables at a presentation, with the weights of the loop at every label** (Lemma 17.18): the untagged record tables carry
inputs of the records assembly at the cut whenever the inputs by their producers exist. -/
theorem CutRecordAt.inputs_weightsAll [NeZero Lf.period] (A : CutRecordAt.{0, 0} Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (hW : SymPlGH.Paper.Section17.cutRecordAtReadsAll A) :
    ∃ I : CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀), SymPlGH.Paper.Section17.cutRecordReadsAll I.toCutRecordCore :=
  letI := A.cQ; letI := A.pQ; letI := A.lQ; letI := A.mQ; letI := A.mpQ; letI := A.mlQ; letI := A.fd
  letI := A.fL; letI := A.dL; letI := A.fB; letI := A.dB
  A.F.inputs_weightsAll hW

end Presentation

end Ribbon

section Frontier

end Frontier

end SymPlGH.Evaluation.Ordinary.TypedRecord
