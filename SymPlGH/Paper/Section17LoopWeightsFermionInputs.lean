module

public import SymPlGH.Paper.Section17ReaderAdjOpened
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionInputs
public import SymPlGH.Paper.Section17LoopWeightsTransfer

/-!
# The weights of the loop at every label on the fermionic fibre (Lemma 17.24)

Inputs at the cut on the fermionic fibre whose cup weights average at the first label of every pair give inputs at the
cut with algebraic tables with the weights of the loop at every label (`CutFieldsFP.inputs_weightsAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  {Mv : FermionMove Pl fo ε}
  {Dp : ℕ} {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp}

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

/-- **The cup weights of the inputs on the fermionic fibre average at the first label of every pair,
and the opened readers are self-adjoint away from the even letter.** -/
def CutFieldsFP.WeightsAll (F : CutFieldsFP pd R Mv O) : Prop :=
  (∀ (x : J₀) (g : F.Y → ℂ), ∑ b : J₀ × Bool,
      loopWeight (cutPlainR pd R Pl).fibre pd.ω pd.ω_memB (x, false) b * g (F.y b.1) =
    F.qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (F.y x.1))) ∧ CutOpenedAdj pd R Pl O

/-- **The inputs at the cut on the fermionic fibre with the weights of the loop at every label.** -/
theorem CutFieldsFP.inputs_weightsAll (F : CutFieldsFP pd R Mv O)
    (hW : CutFieldsFP.WeightsAll F)
    (U : OddUnitsF pd R Mv O F.tagTr (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutMF pd R Pl F.mT) (cutGrOfF F.gtag) F.μ F.ιA)
    (hQ : F.μ = 2 → ∃ u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
      F.fields.QueerBlock u ∧ F.fields.QueerLine ∧
      ∃ v v' : Bool → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
        CutQEdgeLaws pd (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (cutFibreF pd R Mv)
          (cutFermionFibre pd R Mv).pairPar u v v' ∧
        ∀ o, F.edgeVecLaws (v o) (v' o)) :
    ∃ I : CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀),
      SymPlGH.Paper.Section17.cutRecordReadsAll I.toCutRecordCore :=
  cutRecordInputs_of_core_weightsAll (F.fields.core U hQ)
    (fun x g => pairLoop_hwt (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl) pd.ω pd.ω_memB x F.y
      F.qw (hW.1 x) g) (F.readerAdj hW.2 U hQ) (fun x i j =>
    Palette.recordZ_cupF_algebraic (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀) (compiledLetterIdx Lf.period).symm
      (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z x i j)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
