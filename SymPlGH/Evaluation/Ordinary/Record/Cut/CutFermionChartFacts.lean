module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFieldsChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEvenUnitsP
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# Laws of the fermionic cut from the chart

Lemma 17.16 and Theorem 17.23. Three of the laws `CutFermionChartLaws` hold generally: the tags of `A`
over the pairs are read block by block, so they commute with the grading (`cutTagFibT_par_comm`); the opened points of
the code letter over the pairs have no component on the exponent `1`, so they are even (`cutCodePv_even`); and the
components of the controlled projectors of `X` vanish off the shift of their point when the shift of the first label of
a pair is a pair of the grade of the point (`cutRQXR_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  readANorm recordZPointsA PointsOrth MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA RoleParity
  gradeOf)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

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
  {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {k : ℕ} (uN : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) (cg : ℂ)
  {Dk : ℕ}
  (zr : ∀ i, centrePt uN (Zb.z i) Dk ≫ R.G pd.Z.proj = centrePt uN (Zb.z i) Dk)
  (zo : ∀ i j, centrePt uN (Zb.z j) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt uN (Zb.z i) Dk) =
    if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (centrePt uN (Zb.z i) Dk) ≫ centrePt uN (Zb.z i) Dk =
    R.G pd.Z.proj)
  {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl J₀] (gtr : Fin D → Gl)
  (hgtr : Function.Bijective gtr)

open scoped Notation.Tu SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA
set_option hygiene false in
local notation "Oz" => cutFermionPoints pd R O₀ uN laws hn Zb zr zo zs
set_option hygiene false in
local notation "Dp" => (D * (Zb.r * Zb.r))
set_option hygiene false in
local notation "nTc" => (D * (Zb.r * Zb.r))
set_option hygiene false in
local notation "tAc" => (fun w : Fin (D * (Zb.r * Zb.r)) => Palette.tagA R O₀ uN laws hn Zb cg w)
set_option hygiene false in
local notation "gtagc" => (fun w : Fin (D * (Zb.r * Zb.r)) => gtr (finProdFinEquiv.symm w).1)
set_option hygiene false in
local notation "tagTrc" => cutTagTr gtr Zb.r
set_option hygiene false in
local notation "ιAc" => cutIotaA gtr hgtr Zb.r
open scoped Notation.RgR_PpR
set_option hygiene false in
local notation "CR" => cutCodeFibreR pd R Pl Oz
open scoped Notation.RgF Notation.PpF_parF
set_option hygiene false in
local notation "TfF" => fun (y : PLetter Lf.period) (g : cutGy nTc y) =>
  (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl tAc y g)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
