module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsB
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutStrandProduct
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutStrandFrobenius
public import SymPlGH.Evaluation.Ordinary.Record.Q.QReadCalc

/-!
# The product of the strand at the cut independent of the record field

See Lemma 17.27 (the cup of `A` is the coproduct of the unit; the matrix of a role `h : S → T`
between the whole realized words) and Lemma 17.16 (the product `F'(μ) J`).

The coupon maps of the palette of the assembly at the cut do not depend on the record field (`gRZ_eq_gRZf`), so each
role has one coupon map `qCoupon` of the palette, and the coupon map of a role over every record field is it
(`cutCoupon_val`). The product of the strand `mulF` is the adjoint of the copy between the right unitors; it reads as
the product of the strand in the range of `A` (`G_mulF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)

section Coupon

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- The coupon of a role in the signature of the physical record tables, independent of the record field. -/
abbrev qIdx (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    Fin (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).coupons :=
  presRoleIdx Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) k

/-- The input word of the coupon of a role is the list of its input letters. -/
theorem qIdx_input (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).input (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ k) =
      k.input.map (compiledLetterIdx Lf.period) :=
  congrArg (fun k' : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) =>
    k'.input.map (compiledLetterIdx Lf.period)) (Equiv.symm_apply_apply _ k)

/-- The output word of the coupon of a role is the list of its output letters. -/
theorem qIdx_output (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).output (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ k) =
      (k.output (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))).map
        (compiledLetterIdx Lf.period) :=
  congrArg (fun k' : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) =>
    (k'.output (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))).map
      (compiledLetterIdx Lf.period)) (Equiv.symm_apply_apply _ k)

/-- The role of the coupon of a role is the role. -/
theorem cutRole_qIdx (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ k) = k :=
  Equiv.symm_apply_apply _ _

/-- **The coupon map of a role in the palette of the assembly at the cut**, independent of the record field. -/
def qCoupon (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ k))) :
    (cutPalB pd).homSpan (ofList cutLt ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).input
        (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ k)))
      (ofList cutLt ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).output (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ k))) :=
  ⟨gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ k),
    (show RReal (F := cutPalB pd) (gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ k))
      from ⟨1, .gen ⟨.coupon (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ k), rfl, rfl⟩,
        (cutGenRead_coupon pd _ h).symm.trans (one_smul ℂ _).symm⟩).mem⟩

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- **The coupon map of a role over a record field is the coupon map of the role in the palette.** -/
theorem cutCoupon_val (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) :
    (cutCoupon (pd := pd) T R k h).1 = (qCoupon pd k h).1 :=
  gRZ_eq_gRZf T R pd.Z _ h

end Coupon

section Product

/-- The parity of the copy. -/
theorem copy_parity : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀
    (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ .copy)) := by
  rw [cutRole_qIdx]; trivial

/-- **The product of the strand at the cut**: the adjoint of the copy between the right unitors of its words. -/
def mulF : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL .even))) (.letter (cutL .even)) :=
  genMul cutLt _ _ (compiledLetterIdx Lf.period .even) (qIdx_input .copy) (qIdx_output .copy)
    (qCoupon pd .copy copy_parity)

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

include T R in
/-- **The product of the strand at the cut reads as the product of the strand in the range of `A`.** -/
theorem G_mulF : (cutReadingB pd Rd).G (mulF pd) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd :=
  G_genMul (cutReadingB pd Rd) cutLt _ _ _ (qIdx_input .copy) (qIdx_output .copy) (qCoupon pd .copy copy_parity)
    (mulCut pd Rd) ((congrArg (cutReadingB pd Rd).G (Subtype.ext (cutCoupon_val pd T R .copy copy_parity).symm)).trans
      (cutReadingB_G_copy_one pd Rd T R copy_parity))

end Product

section CopyLaws

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **The mirrored Frobenius law of the product of the strand at the cut.** -/
theorem mulCut_frobenius' :
    ((DaggerKaroubi.monoidalDagger d).adjoint (mulCut pd Rd) ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mulCut pd Rd) =
      mulCut pd Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulCut pd Rd) := by
  have h := congrArg (fun f => (DaggerKaroubi.monoidalDagger d).adjoint f)
    (mulCutAt_frobenius pd Rd _ cutL_even_eq)
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint] at h
  rw [← h, ← (DaggerKaroubi.monoidalDagger d).adjoint_associator, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint,
    Category.assoc]

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))

include Rd in
/-- **The copy at the cut is a map of left and right modules and balanced on its outputs** (Lemma 17.27), when the
actions of the strand on `A` are its product. -/
theorem cut_copy_laws (hL : actL (cutL .even) = mulF pd) (hR : actR (cutL .even) = mulF pd)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy))) :
    QHeadNat T actL R .copy h ∧ QTailNat T actR R .copy h ∧ QMidNatAdj T actL actR R .copy h := by
  have hGL : (cutReadingB pd Rd).G (actL (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hL]; exact G_mulF pd Rd T R
  have hGR : (cutReadingB pd Rd).G (actR (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hR]; exact G_mulF pd Rd T R
  refine ⟨?_, ?_, ?_⟩
  · exact head_nat12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (cutSigIn_copy T R)
      (cutSigOut_copy T R) (cutCoupon (pd := pd) T R .copy h) (fun y => actL (someL (physLetterT T R) y))
      (mulCut pd Rd) (mulCut pd Rd) _ hGL hGL (cutReadingB_G_copy_one pd Rd T R h)
      (mulCutAt_frobenius pd Rd _ cutL_even_eq)
  · exact tail_nat12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (cutSigIn_copy T R)
      (cutSigOut_copy T R) (cutCoupon (pd := pd) T R .copy h) (fun y => actR (someL (physLetterT T R) y))
      (mulCut pd Rd) (mulCut pd Rd) _ hGR hGR (cutReadingB_G_copy_one pd Rd T R h) (mulCut_frobenius' pd Rd)
  · refine mid_nat_adj12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (cutSigIn_copy T R)
      (cutSigOut_copy T R) (cutCoupon (pd := pd) T R .copy h) (fun y => actL (someL (physLetterT T R) y))
      (fun y => actR (someL (physLetterT T R) y)) (mulCut pd Rd) (mulCut pd Rd) _ hGR hGL
      (cutReadingB_G_copy_one pd Rd T R h) ?_
    have ha := (DaggerKaroubi.monoidalDagger d).adjoint_adjoint (mulCut pd Rd)
    have hm := mulCutAt_assoc pd Rd _ cutL_even_eq
    erw [ha, hm, Iso.inv_hom_id_assoc]
    rfl

end CopyLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
