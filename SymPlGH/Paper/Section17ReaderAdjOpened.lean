module

public import SymPlGH.Paper.Section17ReaderAdjReader
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAssembly
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionInputs

/-! # Controlled reader adjoints on ordinary and paired fibres -/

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

open SymPlGH.Paper.Section17
open scoped Matrix
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.gG CutRecordCore.dG
  CutRecordCore.fG CutRecordCore.aG CutRecordCore.fGy CutRecordCore.dGy
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

/-- The opened controlled reader on odd letters and the vacuum reader on
the remaining lines. The label on the even letter already comes from the tag. -/
def CutOpenedAdj : Prop :=
  ∀ x, x ≠ compiledLetterIdx Lf.period .even → ∀ (v : Fin Dp) (a b : Lab),
    (codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b v)ᴴ =
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b v

theorem cutReaderAdj_of_other {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
    (h : ∀ x, x ≠ compiledLetterIdx Lf.period .even → ∀ (v : Fin I.D) (l m : I.J₀),
      (codeCompOf I.C ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ l m (I.e v))ᴴ =
        codeCompOf I.C ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ l m (I.e v)) :
    CutReaderAdj I := by
  intro x v l m
  by_cases he : x = compiledLetterIdx Lf.period .even
  · subst x
    rw [I.hRQA, I.TF.adjoint]
  · exact h x he v l m

section Plain
variable {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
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

theorem CutFields.readerAdj (F : CutFields pd R Pl O B f) (h : CutOpenedAdj pd R Pl O) : CutReaderAdj F.core :=
  cutReaderAdj_of_other F.core h

end Plain

section Paired

variable {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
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

theorem CutOpenedAdj.pair (h : CutOpenedAdj pd R Pl O) (Mv : FermionMove Pl fo ε) :
    ∀ x, x ≠ compiledLetterIdx Lf.period .even → ∀ (v : Fin Dp) (a b : J₀),
      (codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b v)ᴴ =
        codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b v := by
  intro x hx v a b
  have eq := pair_code_comp_of (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl)
    (cutCodeFibreR pd R Pl O) (X := .letter (cutLt x)) (Y := .letter (cutLt x))
    ⟨pd.RQ x, pd.RQ_memB x⟩ a b v
  refine (congrArg Matrix.conjTranspose eq).trans (Eq.trans ?_ eq.symm)
  rw [← RegularFermionFibre.liftPair_conjTranspose]
  exact (cutFermionFibre pd R Mv).liftPair_congr _ _ (fun i j => h x hx v i j) a b

set_option maxHeartbeats 3000000 in
theorem CutFieldsFP.readerAdj (F : CutFieldsFP pd R Mv O) (h : CutOpenedAdj pd R Pl O)
    (U : OddUnitsF pd R Mv O F.tagTr (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutMF pd R Pl F.mT) (cutGrOfF F.gtag) F.μ F.ιA)
    (hQ : F.μ = 2 → ∃ u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
      F.fields.QueerBlock u ∧ F.fields.QueerLine ∧
      ∃ v v' : Bool → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
        CutQEdgeLaws pd (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (cutFibreF pd R Mv)
          (cutFermionFibre pd R Mv).pairPar u v v' ∧
        ∀ o, F.edgeVecLaws (v o) (v' o)) :
    CutReaderAdj (F.fields.core U hQ) :=
  cutReaderAdj_of_other (F.fields.core U hQ) (h.pair Mv)

end Paired

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
