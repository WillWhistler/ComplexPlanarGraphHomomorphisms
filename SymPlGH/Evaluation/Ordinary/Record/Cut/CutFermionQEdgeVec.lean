module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionInputs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceQ
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceFP
public import SymPlGH.Evaluation.Ordinary.Record.EdgeTwistVec
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEdge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerFamily
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The laws of the twist vectors of the edges at the cut

Lemma 17.20 and the end of its proof; Lemma 17.27.

On the fibre over the pairs the edge of an odd letter is a multiple `s` of the edge of the record palette, which is
unitary on the range of the read projection (`cutF_edge`, `fibreZ_edge_adj`); for `s ≠ 0` it is unitary up to `|s|²`
(`cutFC_edge_unit`). The range of the vacuum is compared with the range of the reader of the trivial tag grade
(`CutVacUnitGrade`).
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Algebra.Super (gradingOp)
open scoped Matrix Kronecker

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

open scoped Notation.PD_PW Notation.Tu

/-- **The edge at the cut is unitary up to `|s|²` on the range of the read projection** when its scalar `s` is
nonzero, and the read projection fixes it. -/
theorem cutFC_edge_unit (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (o : Bool) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (s : ℂ) (hs : s ≠ 0)
    (hE : ∀ a b : J₀, (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a b =
      s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a b) (a c : J₀) :
    (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c * ((cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c)ᴴ =
        (star s * s) • (cutFibreF pd R Mv).map (cutRPX pd o) a c ∧
      (cutFibreF pd R Mv).map (cutRPX pd o) a c * (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c =
        (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c ∧
      (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c * (cutFibreF pd R Mv).map (cutRPX pd o) a c =
        (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c := by
  have hE' : (fibreZ pd R Mv).map (cutToZ pd (edgeLetter Tu Rf o he)) a c =
      s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a c := hE a c
  have hP : (fibreZ pd R Mv).map (cutToZ pd (cutRPX pd o)) a c =
      (fibreZ pd R Mv).map (projZ pd o _ (cutL_eq (.odd o))) a c :=
    cutF_RPX pd R Mv o hRP a c
  have hadj : ((fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a c)ᴴ =
      (fibreZ pd R Mv).map (RegularFibre.adjMap (edgeZ pd o _ (cutL_eq (.odd o)))) a c :=
    ((fibreZ pd R Mv).map_adjoint _ a c).symm
  have h1 : (fibreZ pd R Mv).map (cutToZ pd (edgeLetter Tu Rf o he)) a c *
      ((fibreZ pd R Mv).map (cutToZ pd (edgeLetter Tu Rf o he)) a c)ᴴ =
        (star s * s) • (fibreZ pd R Mv).map (cutToZ pd (cutRPX pd o)) a c := by
    rw [hE', hP, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hadj,
      fibreZ_edge_adj pd R Mv o _ (cutL_eq _) a c, mul_comm]
  have h2 : (fibreZ pd R Mv).map (cutToZ pd (cutRPX pd o)) a c *
      (fibreZ pd R Mv).map (cutToZ pd (edgeLetter Tu Rf o he)) a c =
        (fibreZ pd R Mv).map (cutToZ pd (edgeLetter Tu Rf o he)) a c := by
    rw [hE', hP, Matrix.mul_smul, fibreZ_proj_edge pd R Mv o _ (cutL_eq _) a c]
  have h3 : ((fibreZ pd R Mv).map (cutToZ pd (edgeLetter Tu Rf o he)) a c)ᴴ *
      (fibreZ pd R Mv).map (cutToZ pd (edgeLetter Tu Rf o he)) a c =
        (star s * s) • (fibreZ pd R Mv).map (cutToZ pd (cutRPX pd o)) a c := by
    rw [hE', hP, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hadj,
      fibreZ_adj_edge pd R Mv o _ (cutL_eq _) a c]
  refine ⟨h1, h2, ?_⟩
  have hk : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs) hs
  have e : (star s * s) • ((fibreZ pd R Mv).map (cutToZ pd (edgeLetter Tu Rf o he)) a c *
      (fibreZ pd R Mv).map (cutToZ pd (cutRPX pd o)) a c) =
        (star s * s) • (fibreZ pd R Mv).map (cutToZ pd (edgeLetter Tu Rf o he)) a c := by
    rw [← Matrix.mul_smul, ← h3, ← Matrix.mul_assoc, h1, Matrix.smul_mul, h2]
  exact smul_right_injective _ hk e

/-- **The range of the vacuum is the range of the reader of the trivial tag grade** of the strand at every label: the
two projections agree. -/
def CutVacUnitGrade (F : CutFieldsFP pd R Mv O)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    Prop :=
  ∀ a, tagGradeSum (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)) (cutGrOfF F.gtag)
    (cutL .even) 1 a a = cutVacF pd R Mv Q₀ a

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
