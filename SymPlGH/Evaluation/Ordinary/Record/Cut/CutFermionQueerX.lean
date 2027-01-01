module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionVacGrade
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitRQX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The controlled projectors of the typed `X` commute with the odd generator at the cut

Lemma 17.27 (type Q), Lemma 17.16.

The component of a coordinate vector of the points of `N_cat` is a combination of their components
(`cutSuperComp_pointSpan`), so the components of the controlled projectors of the typed `X` commute with its left and
right multiplications and with the grading (`cutSuperComp_hRQu`): the X-commutation clause of `hqueer`.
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
open SymPlGH.Algebra.SuperStar
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Algebra.Super (gradingOp)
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
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

open scoped Notation.RgF Notation.CF Notation.RQX Notation.kX Notation.wN Notation.wX

variable (Lc : LeftFermion Mv) {m m' : ℕ} (U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ wN))
  (V : Fin m' → (fo ⟶ wN))
  (hEL : ∀ o v i, (cutReadingB pd R).pointLMul (actLX pd o) (U i) ≫ kX[o, v] =
    kX[o, v] ≫ (cutReadingB pd R).pointLMul (actLX pd o) (U i))
  (hWL : ∀ o v j, (fo ◁ kX[o, v]) ≫ (V j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫
      (cutReadingB pd R).G (actLX pd o) =
    (V j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actLX pd o) ≫ kX[o, v])
  (hER : ∀ o v i, (cutReadingB pd R).pointRMul (actRX pd o) (U i) ≫ kX[o, v] =
    kX[o, v] ≫ (cutReadingB pd R).pointRMul (actRX pd o) (U i))
  (hWR : ∀ o v j, (kX[o, v] ▷ fo) ≫ (wX[o] ◁ V j) ≫ ((cutReadingB pd R).e _ _).inv ≫
      (cutReadingB pd R).G (actRX pd o) =
    (wX[o] ◁ V j) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actRX pd o) ≫ kX[o, v])
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)

include hEL hWL hER hWR in
/-- **The components of the controlled projectors of the typed `X` commute with the multiplications by the component
of a coordinate vector and with the grading** (Lemma 17.27 type Q). -/
theorem cutSuperComp_hRQu (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (c : Fin A.N → ℂ)
    (o : Bool) (hcu : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.cup o))))
    (hca : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.cap (!o)))))
    (h₁ : cutSigIn T Rf (.cup o) = [(physRoles T Rf).letter .even])
    (h₂ : cutSigOut T Rf (.cup o) = [(physRoles T Rf).letter (.odd o), (physRoles T Rf).letter (.odd (!o))])
    (h₃ : cutSigIn T Rf (.cap (!o)) = [(physRoles T Rf).letter (.odd (!o)), (physRoles T Rf).letter (.odd o)])
    (h₄ : cutSigOut T Rf (.cap (!o)) = [])
    (hs : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.split o))))
    (hs₁ : cutSigIn T Rf (.split o) = [(physRoles T Rf).letter (.odd o)])
    (hs₂ : cutSigOut T Rf (.split o) = [(physRoles T Rf).letter (.odd o), (physRoles T Rf).letter .even])
    (v : Fin Dp) (l m : J₀) :
    codeCompOf CF RQX[o] l m v * (RgF).leftMulMat (cutActLXG pd T Rf o hcu hca h₁ h₂ h₃ h₄)
        ((cutReadingB pd R).superComp Mv Lc U V eqv s c l) m =
        (RgF).leftMulMat (cutActLXG pd T Rf o hcu hca h₁ h₂ h₃ h₄)
          ((cutReadingB pd R).superComp Mv Lc U V eqv s c l) m * codeCompOf CF RQX[o] l m v ∧
      codeCompOf CF RQX[o] l m v * (RgF).rightMulMat (cutActRXG pd T Rf o hs hs₁ hs₂)
          ((cutReadingB pd R).superComp Mv Lc U V eqv s c m) l =
        (RgF).rightMulMat (cutActRXG pd T Rf o hs hs₁ hs₂) ((cutReadingB pd R).superComp Mv Lc U V eqv s c m) l *
          codeCompOf CF RQX[o] l m v ∧
      codeCompOf CF RQX[o] l m v * gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) l m) =
        gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) l m) * codeCompOf CF RQX[o] l m v :=
  cutVecUnits_hRQu pd R Mv O Lc U V hEL hWL hER hWR T Rf
    (fun a => (cutReadingB pd R).superComp Mv Lc U V eqv s c a)
    (fun a => cutSuperComp_pointSpan Lc U V eqv s c a) o hcu hca h₁ h₂ h₃ h₄ hs hs₁ hs₂ v l m

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
