module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitTagsAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionInputs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The inputs of the records assembly at the fermionic cut without multiplicity

Lemma 17.27 (type M), Lemma 17.16. Without multiplicity
the units of the neutral fibre over the pairs are the units of matrix-unit vectors (`OddUnitsF.ofVecUnits`) with the
tags of `UnitTagsF.ofVecUnits`, and the edge laws of the odd central involution are vacuous. So the regular facts at
the cut, the matrix-unit vectors with their tags and the edge give the inputs of the records assembly at the cut
(`CutFieldsFP.nonempty_inputs_one`).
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits GradeTagsA GradedMulR
  gradeOf unitReadA lmulA rmulA)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix
open SymPlGH.Algebra.Super (gradingOp)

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

open scoped Notation.RgF Notation.CR Notation.CF Notation.TfE Notation.TGS
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.RQX Notation.kX Notation.wN Notation.wX

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

variable (Lc : LeftFermion Mv) {m m' : ℕ} (u : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ wN))
  (w : Fin m' → (fo ⟶ wN))
  (hEL : ∀ o v i, (cutReadingB pd R).pointLMul (actLX pd o) (u i) ≫ kX[o, v] =
    kX[o, v] ≫ (cutReadingB pd R).pointLMul (actLX pd o) (u i))
  (hWL : ∀ o v j, (fo ◁ kX[o, v]) ≫ (w j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫
      (cutReadingB pd R).G (actLX pd o) =
    (w j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actLX pd o) ≫ kX[o, v])
  (hER : ∀ o v i, (cutReadingB pd R).pointRMul (actRX pd o) (u i) ≫ kX[o, v] =
    kX[o, v] ≫ (cutReadingB pd R).pointRMul (actRX pd o) (u i))
  (hWR : ∀ o v j, (kX[o, v] ▷ fo) ≫ (wX[o] ◁ w j) ≫ ((cutReadingB pd R).e _ _).inv ≫
      (cutReadingB pd R).G (actRX pd o) =
    (wX[o] ◁ w j) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actRX pd o) ≫ kX[o, v])

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (RgF).Idx (.letter qStrandL) a a → ℂ}

/-- **The inputs of the records assembly at the fermionic cut without multiplicity** (Lemma 17.27,
type M; Lemma 17.16): from the regular facts at the cut, matrix-unit vectors of the neutral
fibre over the pairs with
charts resolving a neutral part of the fibres kept by the lines, homogeneous of a parity pattern, the tags of their
units and the edge. -/
theorem CutFieldsFP.nonempty_inputs_one (F : CutFieldsFP pd R Mv O) (hμ : F.μ = 1) (hmT : F.mT = B * B)
    (τ : LineLetter Lf.period → J₀ ≃ J₀)
    (hτ : ∀ (ℓ : LineLetter Lf.period) (b c : J₀),
      Fintype.card ((RgF).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) b c) = if c = τ ℓ b then 1 else 0)
    (upar : Blk → Fin B → ZMod 2)
    (hx : RegularFibre.VecUnits ((RgF).mulFam (mulF pd)) ((RgF).cupVec (mulF pd) (unitF pd))
      ((RgF).unitVec (unitF pd)) x)
    {Q : ∀ a : J₀, Matrix ((RgF).Idx (.letter qStrandL) a a) ((RgF).Idx (.letter qStrandL) a a) ℂ}
    (hC : NeutralChart pd R Mv x Q) (hL : LinePassesNeutral pd R Mv τ hτ Q)
    (hxpar : ∀ i p q a, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ x i p q a =
      SymPlGH.Algebra.Super.sgn (upar i p + upar i q) • x i p q a)
    (TG : UnitTagsF pd R Mv O (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutGrOfF F.gtag) F.ιA (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x))
    (E : UnitEdgeF pd R Mv upar (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x)) :
    Nonempty (CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)) :=
  have hμ2 : ∀ h : F.μ = 2, False := fun h => by rw [hμ] at h; exact absurd h (by decide)
  F.nonempty_inputs
    (OddUnitsF.ofVecUnits pd R Mv O _ _ F.μ F.ιA τ hτ upar F.tagTr (cutMF pd R Pl F.mT)
      (by rw [cutMF_even, hmT, hμ, Nat.mul_one]) F.hRP hx hC hL hxpar (fun h => (hμ2 h).elim) TG E)
    (fun h => (hμ2 h).elim)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
