module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionAssembly
public import SymPlGH.Paper.Section17LoopWeightsFermionInputs

/-!
# Inputs at the fermionic cut from an odd involution, with the weights of the loop at every label

The weights of the loop at every label carried through `CutFieldsFP.inputs_of_queer_weightsAll` (Lemma 17.24).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter gradeOf RoleParity statePinA)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (gradingOp)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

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

open scoped Notation.Tu Notation.PD_PW Notation.wA Notation.RQX Notation.kX Notation.wX Notation.TfF

/-- **The record tags carry inputs at the fermionic cut, with the weights of the loop at every label** (Lemma 17.27): from the fields, the odd units and, at
multiplicity two, an odd central involution with the laws of the core and the edge laws of its twists. -/
theorem CutFieldsFP.inputs_of_queer_weightsAll (F : CutFieldsFP pd R Mv O) (hW : CutFieldsFP.WeightsAll F)
    (U : OddUnitsF pd R Mv O F.tagTr (TfF) (cutMF pd R Pl F.mT) (cutGrOfF F.gtag) F.μ F.ιA)
    (hQ : F.μ = 2 → ∃ u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
      F.QueerBlock u ∧ F.QueerLine ∧
      ∃ v v' : Bool → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
        CutQEdgeLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar u v v' ∧
          ∀ o, CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
              (v o) ∧
            CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
              (v' o)) :
    ∃ I : CutRecordInputs (Tu), SymPlGH.Paper.Section17.cutRecordReadsAll I.toCutRecordCore :=
  F.inputs_weightsAll (hW := hW) U hQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
