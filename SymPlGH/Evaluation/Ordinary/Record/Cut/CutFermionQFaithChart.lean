module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQActFaith
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQActFaithR
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutXActFrob
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutPlainBridges
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFibre
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutBridges
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The actions of the strand on the odd letters at the cut are faithful from the laws of the palette

See Lemma 17.20.

The strand laws (`cutStrandLaws_of`) and the laws of the actions of the strand on the odd letters (`cutXActLaws_of`)
hold at the cut over the record field with all coupons even, and the curried actions are isometries in the palette
(`cutCurryL_iso`, `cutCurryR_iso`). So on the fibre over the pairs of every fermion move, a vector of the strand whose
left (right) multiplication vanishes on the range of the read projection of every row (column) is zero
(`cutFermion_faithL`, `cutFermion_faithR`, from `RegularFibre.eq_zero_of_leftMulMat_mul_eq_zero` and
`RegularFibre.eq_zero_of_rightMulMat_mul_eq_zero`).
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
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))


open scoped Notation.PD_PW Notation.Tu


include hRP in
/-- **The left action of the strand on the rows of an odd letter at the cut is faithful** (Lemma 17.20): from the
strand laws and the action laws of the palette at the cut, with the curried left action an isometry. -/
theorem cutFermion_faithL (o : Bool) (a : J₀)
    (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    (hw : ∀ c, (cutFibreF pd R Mv).leftMulMat (actLX pd o) w c * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) :
    w = 0 := by
  obtain ⟨Rf⟩ := nonempty_physRecordField_cover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) ∅
    PhysTagsC.unit_algebraic fun z hz => absurd hz (Finset.notMem_empty z)
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hs : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hca : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap (!o)))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hcapIn : cutSigIn Tu Rf (.cap (!o)) =
      [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.odd o)] := by
    rw [cutSigIn_cap, Bool.not_not]
  obtain ⟨hassoc, hηL, hηR, -⟩ := cutStrandLaws_of pd Tu Rf R hc hr (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
    (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)
  have hA := cutXActLaws_of pd R Tu Rf hRP o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o) hcu hca
    (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn (cutSigOut_cap Tu Rf (!o)) hc hr (cutSigIn_copy Tu Rf)
    (cutSigOut_copy Tu Rf) (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)
  have hL : LeftActLaws pd (actLX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
      (cutMulG pd Tu Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf))
      (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)) := by
    rw [actLX_eq_gRZ pd R Tu Rf o hcu hca (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn
      (cutSigOut_cap Tu Rf (!o))]
    exact hA.1
  cases o
  · exact RegularFibre.eq_zero_of_leftMulMat_mul_eq_zero (cutFibreF pd R Mv) _ _ hηR (actLX pd false) hL.1
      (cutRPX pd false) hL.2.1 (cutCupX pd Tu Rf true) (cutCurryL pd Tu Rf true)
      (by simp only [cutCurryL, qcomp, Matrix.mul_assoc]; rfl) one_ne_zero
      (by rw [cutCurryL_iso pd R Tu Rf true, one_smul]) w hw
  · exact RegularFibre.eq_zero_of_leftMulMat_mul_eq_zero (cutFibreF pd R Mv) _ _ hηR (actLX pd true) hL.1
      (cutRPX pd true) hL.2.1 (cutCupX pd Tu Rf false) (cutCurryL pd Tu Rf false)
      (by simp only [cutCurryL, qcomp, Matrix.mul_assoc]; rfl) one_ne_zero
      (by rw [cutCurryL_iso pd R Tu Rf false, one_smul]) w hw

include hRP in
/-- **The right action of the strand on the columns of an odd letter at the cut is faithful** (Lemma 17.20): from
the strand laws and the action laws of the palette at the cut, with the curried right action an isometry. -/
theorem cutFermion_faithR (o : Bool) (c : J₀)
    (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ)
    (hw : ∀ a, (cutFibreF pd R Mv).rightMulMat (actRX pd o) w a * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) :
    w = 0 := by
  obtain ⟨Rf⟩ := nonempty_physRecordField_cover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) ∅
    PhysTagsC.unit_algebraic fun z hz => absurd hz (Finset.notMem_empty z)
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hs : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hca : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap (!o)))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hcapIn : cutSigIn Tu Rf (.cap (!o)) =
      [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.odd o)] := by
    rw [cutSigIn_cap, Bool.not_not]
  obtain ⟨hassoc, hηL, hηR, -⟩ := cutStrandLaws_of pd Tu Rf R hc hr (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
    (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)
  have hA := cutXActLaws_of pd R Tu Rf hRP o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o) hcu hca
    (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn (cutSigOut_cap Tu Rf (!o)) hc hr (cutSigIn_copy Tu Rf)
    (cutSigOut_copy Tu Rf) (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)
  have hRL : RightActLaws pd (actRX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
      (cutMulG pd Tu Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf))
      (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)) := by
    rw [actRX_eq_gRZ pd R Tu Rf o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o)]
    exact hA.2
  exact RegularFibre.eq_zero_of_rightMulMat_mul_eq_zero (cutFibreF pd R Mv) _ _ hηL (actRX pd o) hRL.1
    (cutRPX pd o) hRL.2.1 (cutCupXR pd Tu Rf o) (cutCurryR pd Tu Rf o)
    (by simp only [cutCurryR, cutCupBesideR, cutAssocR, cutActBesideR, qcomp, Matrix.mul_assoc]; rfl) one_ne_zero
    (by rw [cutCurryR_iso pd R Tu Rf o, one_smul]) w hw

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
