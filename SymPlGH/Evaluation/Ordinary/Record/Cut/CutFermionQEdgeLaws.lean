module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQEdgeVec
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# Left multiplications and the scalar of the edge at the cut

Lemma 17.20 and the end of its proof; Lemma 17.27.

On the fibre over the pairs the edge of an odd letter is a multiple `s` of the edge of the record palette, the same
multiple at every record field (`edgeLetter_val_eq`). Left multiplication is homogeneous in both vectors
(`cutLeftMul_smul_left`, `cutLeftMul_smul_right`), and when the edge does not vanish (`CutEdgeZero`) its scalar is
nonzero (`cutEdge_scalar_ne_zero`).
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

/-- Left multiplication is homogeneous in the multiplied vector. -/
theorem cutLeftMul_smul_left {X Y : Word (PLetter Lf.period)} (μ : (cutPalB pd).homSpan (.tensor X Y) Y) {a m : J₀}
    (c : ℂ) (x : (cutFibreF pd R Mv).Idx X a m → ℂ) (b : J₀) (y : (cutFibreF pd R Mv).Idx Y m b → ℂ) :
    (cutFibreF pd R Mv).leftMul μ (c • x) b y = c • (cutFibreF pd R Mv).leftMul μ x b y := by
  simp only [RegularFibre.leftMul, RegularFermionFibre.relTensorVec_smul_left, Matrix.mulVec_smul]

/-- Left multiplication is homogeneous in the vector acted on. -/
theorem cutLeftMul_smul_right {X Y : Word (PLetter Lf.period)} (μ : (cutPalB pd).homSpan (.tensor X Y) Y) {a m : J₀}
    (x : (cutFibreF pd R Mv).Idx X a m → ℂ) (b : J₀) (c : ℂ) (y : (cutFibreF pd R Mv).Idx Y m b → ℂ) :
    (cutFibreF pd R Mv).leftMul μ x b (c • y) = c • (cutFibreF pd R Mv).leftMul μ x b y := by
  simp only [RegularFibre.leftMul, RegularFermionFibre.relTensorVec_smul_right, Matrix.mulVec_smul]

/-- **The edge of an odd letter vanishes** at every record field and every pair of labels. -/
def CutEdgeZero (o : Bool) : Prop :=
  ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (a c : J₀),
    (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c = 0

/-- **A nonvanishing edge has a nonzero scalar** at every record field: the edge is the same at every field
(`edgeLetter_val_eq`). -/
theorem cutEdge_scalar_ne_zero {o : Bool} (hz : ¬ CutEdgeZero (pd := pd) (R := R) (Mv := Mv) o)
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (s : ℂ)
    (hs : ∀ a b : J₀, (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a b =
      s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a b) : s ≠ 0 := by
  intro h0
  refine hz fun {extra'} Rf' he' a c => ?_
  rw [edgeLetter_val_eq (pd := pd) Tu Rf' Rf o he' he, hs a c, h0, zero_smul]
  rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
