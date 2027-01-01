module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutActXFibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFibre

/-!
# The Frobenius slide of the cup of `A` on the fibre over the pairs

Theorem 17.23 (a pure cup has entry `[J(a) = rev c]`), Lemma 17.27
(type Q).

The cup of `A` at the cut is central for the strand (`cut_bendOuter`), so on any fibre the left multiplication by a
vector on the first leg of the cup slides through the block of the cup to the transposed right multiplication by the
same vector on the second leg (`bend_slide_outer`). On the fibre over the pairs this is the cup clause of `hqueer`
(`cutFermion_cup_slide`): `L_x(a, m) · cupKBA(a, m) = cupKBA(a, m) · R_x(m, a)ᵀ` for every vector `x` at `(a, a)`.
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
open scoped Matrix

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

include R in
/-- **The Frobenius slide of the cup of `A` on the fibre over the pairs** (Lemma 17.27 type Q): the left
multiplication by a vector at `(a, a)` on the first leg of the cup of `A` is the transposed right multiplication by the
same vector on the second leg, through the generated product of any record field. -/
theorem cutFermion_cup_slide (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra))
    (hc : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .copy)))
    (hw₁ : cutSigIn T Rf .copy = [(physRoles T Rf).letter .even])
    (hw₂ : cutSigOut T Rf .copy = [(physRoles T Rf).letter .even, (physRoles T Rf).letter .even])
    (u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) (a m : J₀) :
    (show Matrix ((cutFibreF pd R Mv).Idx (.letter (cutA T Rf)) a m)
        ((cutFibreF pd R Mv).Idx (.letter (cutA T Rf)) a m) ℂ from
      (cutFibreF pd R Mv).leftMulMat (cutMulG pd T Rf hc hw₁ hw₂) (u a) m) *
        cupKBA (physRoles T Rf) (cutPlainF pd R Mv).fibre (physLetterT T Rf) (cutLB T Rf) a m =
      cupKBA (physRoles T Rf) (cutPlainF pd R Mv).fibre (physLetterT T Rf) (cutLB T Rf) a m *
        (show Matrix ((cutFibreF pd R Mv).Idx (.letter (cutA T Rf)) m a)
            ((cutFibreF pd R Mv).Idx (.letter (cutA T Rf)) m a) ℂ from
          (cutFibreF pd R Mv).rightMulMat (cutMulG pd T Rf hc hw₁ hw₂) (u a) m)ᵀ := by
  have hO := cut_bendOuter pd R T Rf (qActL pd) (qActR pd) (qActL_even pd) (qActR_even pd) (qActL_odd pd)
    (qActR_odd pd) .even (Or.inl rfl)
  have h := bend_slide_outer T Rf (cutPlainF pd R Mv) (qActL pd) (qActR pd) u .even hO a m
  have eL : qActL pd (someL (physLetterT T Rf) ((physRoles T Rf).letter (CompiledLetter.dualL .even))) =
      cutMulG pd T Rf hc hw₁ hw₂ :=
    (qActL_even pd).trans (mulF_eq_gRZ pd R T Rf hc hw₁ hw₂)
  have eR : qActR pd (someL (physLetterT T Rf) ((physRoles T Rf).letter .even)) = cutMulG pd T Rf hc hw₁ hw₂ :=
    (qActR_even pd).trans (mulF_eq_gRZ pd R T Rf hc hw₁ hw₂)
  rw [eL, eR] at h
  exact h

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
