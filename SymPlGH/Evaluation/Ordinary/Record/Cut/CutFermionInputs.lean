module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEvenUnitsP
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTransfer
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZCupAlg

/-!
# The inputs of the records assembly at the cut on the fermionic fibre

See Lemmas 17.27 and 17.16. Outside the
plain case the regular facts at the cut from their producers (`CutFieldsFP`) and the units of the neutral algebra on
the fibre over the pairs (`OddUnitsF`) give the inputs of the records assembly at the cut with algebraic tables
(`CutFieldsFP.nonempty_inputs`), through the fixed-table transfer: the cups of the letters of the record palette at
refined tags are algebraic.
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

/-- **The laws of two twist vectors of the edges on the fibre over the pairs** (Lemma 17.27): both odd,
central, of square minus the unit and of the trivial tag grade. -/
abbrev CutFieldsFP.edgeVecLaws (F : CutFieldsFP pd R Mv O)
    (v v' : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ) : Prop :=
  CutQEdgeVecLaws pd (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (cutFibreF pd R Mv)
      (cutFermionFibre pd R Mv).pairPar (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutGrOfF F.gtag) v ∧
    CutQEdgeVecLaws pd (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (cutFibreF pd R Mv)
      (cutFermionFibre pd R Mv).pairPar (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutGrOfF F.gtag) v'

/-- **The inputs of the records assembly at the cut on the fermionic fibre** (Lemmas 17.27 and 17.16): the
regular facts from their producers, the units of the neutral algebra on the fibre over the pairs and, at multiplicity
two, an odd central involution with its laws (`CutFieldsF.QueerBlock`, `CutFieldsF.QueerLine`) and the fibre
identities of its edges give inputs with algebraic tables, the cups of the letters of the record palette at refined
tags being algebraic. -/
theorem CutFieldsFP.nonempty_inputs (F : CutFieldsFP pd R Mv O)
    (U : OddUnitsF pd R Mv O F.tagTr (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutMF pd R Pl F.mT) (cutGrOfF F.gtag) F.μ F.ιA)
    (hQ : F.μ = 2 → ∃ u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
      F.fields.QueerBlock u ∧ F.fields.QueerLine ∧
      ∃ v v' : Bool → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
        CutQEdgeLaws pd (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (cutFibreF pd R Mv)
          (cutFermionFibre pd R Mv).pairPar u v v' ∧
        ∀ o, F.edgeVecLaws (v o) (v' o)) :
    Nonempty (CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)) :=
  cutRecordInputs_of_core (F.fields.core U hQ) (fun x i j =>
    Palette.recordZ_cupF_algebraic (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀) (compiledLetterIdx Lf.period).symm
      (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z x i j)

/-- **The inputs at the cut on the fermionic fibre from even matrix units over the pairs.** -/
theorem EvenUnitsFP.nonempty_inputs {F : CutFieldsFP pd R Mv O} {Blk : Type} [Fintype Blk] [DecidableEq Blk]
    {B : ℕ} {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))} (E : EvenUnitsFP pd R Mv O B f F)
    (hQ : F.μ = 2 → ∃ u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
      F.fields.QueerBlock u ∧ F.fields.QueerLine ∧
      ∃ v v' : Bool → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
        CutQEdgeLaws pd (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (cutFibreF pd R Mv)
          (cutFermionFibre pd R Mv).pairPar u v v' ∧
        ∀ o, F.edgeVecLaws (v o) (v' o)) :
    Nonempty (CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)) :=
  F.nonempty_inputs E.oddUnits hQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
