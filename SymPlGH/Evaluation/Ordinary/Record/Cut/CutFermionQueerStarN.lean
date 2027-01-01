module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionGradeMul
public import SymPlGH.Evaluation.Symmetric.FermionQueerStarRange
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The star of the coordinate superalgebra on the unit grade at the fermionic cut

Lemma 17.16, Lemma 17.27 (type Q: the odd central involution is
self-adjoint), Lemma 17.7.

Let orthonormal even and odd points of the strand resolve the unit grade, with the unit among the even points. The
grade reader of the unit grade is self-adjoint, fixes the unit vector, and commutes with the left multiplication by
every component of a coordinate vector (`CutFieldsFP.tagGradeSum_one_comm_leftMulMat`), so it fixes the star of the
component (`RegularFibre.mulVec_fibreStar_of_comm`). Hence the star of the fibre is the star of the coordinate algebra
on the unit grade (`CutFieldsFP.cutFibreStar_superComp`), and a self-adjoint coordinate vector has a component fixed by
the star of the fibre (`CutFieldsFP.cutFibreStar_superComp_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter gradeOf RoleParity)
open SymPlGH.Algebra.SuperStar
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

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

open scoped Notation.Tu Notation.wA

/-- **The grade reader of the unit grade on the fibre over the pairs is self-adjoint.** -/
theorem CutFieldsFP.cutStrandF_gradeOne_adjoint (F : CutFieldsFP pd R Mv O) (a : J₀) :
    (cutStrandF pd R Pl Mv (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a)ᴴ =
      cutStrandF pd R Pl Mv (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a := by
  refine ((cutFermionFibre pd R Mv).liftPair_conjTranspose _ a a).symm.trans ?_
  refine (cutFermionFibre pd R Mv).liftPair_congr _ _ (fun b c => ?_) a a
  refine (GeneratedReading.conjTranspose_fibreMor Pl (cutReadingB pd R) _ b c).trans ?_
  rw [strandConj_adjoint, Palette.gradeOf_adjoint_ofF F.HG]

variable (Lc : LeftFermion Mv) {m m' : ℕ} {U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ wA)}
  {V : Fin m' → (fo ⟶ wA)}
  (hu : ∀ i i', U i' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  (hw : ∀ j j', V j' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
  (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
  (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
  (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ _).inv ≫ (U i ⊗ₘ U j) ≫ (cutReadingB pd R).pointMul (cutMulG pd Tu Rf hc hw₁ hw₂) =
    ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ fo).inv ≫ (U i ⊗ₘ V j) ≫ (cutReadingB pd R).pointMul (cutMulG pd Tu Rf hc hw₁ hw₂) =
    ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ fo).inv ≫ (V i ⊗ₘ U j) ≫ (cutReadingB pd R).pointMul (cutMulG pd Tu Rf hc hw₁ hw₂) =
    ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ (cutReadingB pd R).pointMul (cutMulG pd Tu Rf hc hw₁ hw₂) =
    ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → GeneratedReading.ptPar a + GeneratedReading.ptPar b = GeneratedReading.ptPar k)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))

include hu hw hee heo hoe hoo hshape hmulA in
/-- **The star of the fibre is the star of the coordinate algebra on the unit grade at the cut** (Lemma 17.16;
Lemma 17.27 type Q), for orthonormal points resolving the unit grade with the unit among the even points. -/
theorem CutFieldsFP.cutFibreStar_superComp (F : CutFieldsFP pd R Mv O) (hs : s ≠ 0)
    (η : (cutPalB pd).homSpan .empty (.letter (cutL .even)))
    (hηL : (cutMulG pd Tu Rf hc hw₁ hw₂).1 * (η.1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even)))) = ofEquiv (Equiv.uniqueProd (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hηR : (cutMulG pd Tu Rf hc hw₁ hw₂).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even))) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hF : (cutMulG pd Tu Rf hc hw₁ hw₂).1ᴴ * (cutMulG pd Tu Rf hc hw₁ hw₂).1 =
      ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (cutMulG pd Tu Rf hc hw₁ hw₂).1) *
        (ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
          (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL .even)))) *
          ((cutMulG pd Tu Rf hc hw₁ hw₂).1ᴴ ⊗ₖ
            (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))))))
    {e : Fin m ⊕ Fin m' → ℂ} (hη : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G η = ∑ k, e (.inl k) • U k)
    (he : ∀ j, e (.inr j) = 0) (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
    (hsum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
      ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j = strandConj pd R (gradeOf F.gt F.tagTr₀ 1))
    (hU : ∀ i, U i ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = U i)
    (hV : ∀ j, V j ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = V j) (x : Fin A.N → ℂ) (a : J₀) :
    (cutFibreF pd R Mv).fibreStar (cutMulG pd Tu Rf hc hw₁ hw₂) η
        ((cutReadingB pd R).superComp Mv Lc U V eqv s x a) =
      (cutReadingB pd R).superComp Mv Lc U V eqv s (A.sstar x) a := by
  have htot := (cutReadingB pd R).htot_range_of_sum (P := Pl) U V _ hsum
  have hfix : ∀ z, cutStrandF pd R Pl Mv (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a *ᵥ
      (cutReadingB pd R).superComp Mv Lc U V eqv s z a = (cutReadingB pd R).superComp Mv Lc U V eqv s z a :=
    fun z => (cutReadingB pd R).superComp_fix Mv Lc U V eqv s _ hU hV z a
  have hTu : tagGradeSum (R := cutFibreF pd R Mv)
      (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)) (cutGrOfF F.gtag) (cutL .even) 1
        a a *ᵥ (cutReadingB pd R).superComp Mv Lc U V eqv s x a = (cutReadingB pd R).superComp Mv Lc U V eqv s x a := by
    rw [F.tagGradeSum_one_eq_liftPair]
    exact hfix x
  have hcomm := F.tagGradeSum_one_comm_leftMulMat Rf hc hw₁ hw₂ a _ hTu
  rw [F.tagGradeSum_one_eq_liftPair] at hcomm
  have hTη : cutStrandF pd R Pl Mv (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a *ᵥ (cutFibreF pd R Mv).unitVec η a =
      (cutFibreF pd R Mv).unitVec η a := by
    rw [← (cutReadingB pd R).superComp_unit Mv Lc U V eqv s hs η hη he hue a]
    exact hfix A.u
  have hstar := (cutFibreF pd R Mv).mulVec_fibreStar_of_comm (cutMulG pd Tu Rf hc hw₁ hw₂) η hηL hηR hF
    ((cutReadingB pd R).superComp Mv Lc U V eqv s x a) _ (F.cutStrandF_gradeOne_adjoint a) hTη hcomm
  exact (cutReadingB pd R).fibreStar_superComp_range Mv Lc hu hw eqv s (cutMulG pd Tu Rf hc hw₁ hw₂) hee heo hoe
    hoo hshape hmulA hs η hηL hηR hF hη he hue _ htot hU hV x a hstar

include hu hw hee heo hoe hoo hshape hmulA in
/-- **The component of a self-adjoint coordinate vector is fixed by the star of the fibre** at the cut (the fourth
conjunct of `hqueer` on the unit grade). -/
theorem CutFieldsFP.cutFibreStar_superComp_self (F : CutFieldsFP pd R Mv O) (hs : s ≠ 0)
    (η : (cutPalB pd).homSpan .empty (.letter (cutL .even)))
    (hηL : (cutMulG pd Tu Rf hc hw₁ hw₂).1 * (η.1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even)))) = ofEquiv (Equiv.uniqueProd (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hηR : (cutMulG pd Tu Rf hc hw₁ hw₂).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even))) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hF : (cutMulG pd Tu Rf hc hw₁ hw₂).1ᴴ * (cutMulG pd Tu Rf hc hw₁ hw₂).1 =
      ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (cutMulG pd Tu Rf hc hw₁ hw₂).1) *
        (ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
          (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL .even)))) *
          ((cutMulG pd Tu Rf hc hw₁ hw₂).1ᴴ ⊗ₖ
            (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))))))
    {e : Fin m ⊕ Fin m' → ℂ} (hη : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G η = ∑ k, e (.inl k) • U k)
    (he : ∀ j, e (.inr j) = 0) (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
    (hsum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
      ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j = strandConj pd R (gradeOf F.gt F.tagTr₀ 1))
    (hU : ∀ i, U i ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = U i)
    (hV : ∀ j, V j ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = V j) {x : Fin A.N → ℂ} (hx : A.sstar x = x)
    (a : J₀) :
    (cutFibreF pd R Mv).fibreStar (cutMulG pd Tu Rf hc hw₁ hw₂) η
        ((cutReadingB pd R).superComp Mv Lc U V eqv s x a) =
      (cutReadingB pd R).superComp Mv Lc U V eqv s x a := by
  rw [F.cutFibreStar_superComp Lc hu hw eqv s Rf hc hw₁ hw₂ hee heo hoe hoo hshape hmulA hs η hηL hηR hF hη he hue
    hsum hU hV x a, hx]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
