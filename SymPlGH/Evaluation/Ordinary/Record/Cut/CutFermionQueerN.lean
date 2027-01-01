module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerStarN
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerCup
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The odd central involution of the unit grade at the fermionic cut

Lemma 17.27 (type Q), Lemma 17.16,
Lemmas 17.7 and 17.19.

Let orthonormal even and odd points of the strand resolve the unit grade, with the unit among the even points, and let
`c` be an odd central self-adjoint involution of the coordinate superalgebra. Its component `u a` at every pair is odd,
commutes with every vector of the unit grade, squares to the unit, is fixed by the star of the fibre, lies in the unit
grade and slides along the cup of `A` (`CutFieldsFP.superComp_queerN`): the clauses of `hqueer` on the unit grade.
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
open SymPlGH.Algebra.Super (gradingOp)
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

variable (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = SymPlGH.Algebra.Super.sgn (GeneratedReading.ptPar k) * x (eqv k))

include hu hw hee heo hoe hoo hshape hmulA hγ in
/-- **The component of an odd central self-adjoint involution of the coordinate superalgebra on the unit grade at
the cut** (Lemma 17.27 type Q; Lemma 17.16): at every pair it is odd, commutes with every vector of the unit
grade, squares to the unit, is fixed by the star, lies in the unit grade and slides along the cup of `A` to the right
multiplication. -/
theorem CutFieldsFP.superComp_queerN (F : CutFieldsFP pd R Mv O) (hs : s ≠ 0)
    {hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root))}
    {hv₀ : cutSigIn Tu Rf .root = []} {hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]}
    (hηL : (cutMulG pd Tu Rf hc hw₁ hw₂).1 * ((cutUnitG pd Tu Rf hr hv₀ hv₁).1 ⊗ₖ
      (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even)))) =
        ofEquiv (Equiv.uniqueProd (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hηR : (cutMulG pd Tu Rf hc hw₁ hw₂).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even))) ⊗ₖ (cutUnitG pd Tu Rf hr hv₀ hv₁).1) =
        ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hF : (cutMulG pd Tu Rf hc hw₁ hw₂).1ᴴ * (cutMulG pd Tu Rf hc hw₁ hw₂).1 =
      ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (cutMulG pd Tu Rf hc hw₁ hw₂).1) *
        (ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
          (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL .even)))) *
          ((cutMulG pd Tu Rf hc hw₁ hw₂).1ᴴ ⊗ₖ
            (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))))))
    {e : Fin m ⊕ Fin m' → ℂ}
    (hη : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G (cutUnitG pd Tu Rf hr hv₀ hv₁) = ∑ k, e (.inl k) • U k)
    (he : ∀ j, e (.inr j) = 0) (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
    (hsum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
      ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j = strandConj pd R (gradeOf F.gt F.tagTr₀ 1))
    (hU : ∀ i, U i ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = U i)
    (hV : ∀ j, V j ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = V j)
    {c : Fin A.N → ℂ} (hcodd : A.γ *ᵥ c = -c) (hcc : A.Central c) (hc2 : A.mul c c = A.u) (hcs : A.sstar c = c)
    (a : J₀) :
    gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL .even)) a a) *ᵥ
        (cutReadingB pd R).superComp Mv Lc U V eqv s c a = -(cutReadingB pd R).superComp Mv Lc U V eqv s c a ∧
      (∀ x, tagGradeSum (R := cutFibreF pd R Mv)
          (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)) (cutGrOfF F.gtag)
            (cutL .even) 1 a a *ᵥ x = x →
        (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) ((cutReadingB pd R).superComp Mv Lc U V eqv s c a)
            a x =
          (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) x a
            ((cutReadingB pd R).superComp Mv Lc U V eqv s c a)) ∧
      (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) ((cutReadingB pd R).superComp Mv Lc U V eqv s c a) a
          ((cutReadingB pd R).superComp Mv Lc U V eqv s c a) =
        (cutFibreF pd R Mv).unitVec (cutUnitG pd Tu Rf hr hv₀ hv₁) a ∧
      (cutFibreF pd R Mv).fibreStar (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁)
          ((cutReadingB pd R).superComp Mv Lc U V eqv s c a) = (cutReadingB pd R).superComp Mv Lc U V eqv s c a ∧
      tagGradeSum (R := cutFibreF pd R Mv)
          (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)) (cutGrOfF F.gtag)
            (cutL .even) 1 a a *ᵥ (cutReadingB pd R).superComp Mv Lc U V eqv s c a =
        (cutReadingB pd R).superComp Mv Lc U V eqv s c a ∧
      ∀ m, (show Matrix ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) a m)
          ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) a m) ℂ from
        (cutFibreF pd R Mv).leftMulMat (cutMulG pd Tu Rf hc hw₁ hw₂)
          ((cutReadingB pd R).superComp Mv Lc U V eqv s c a) m) *
          cupKBA (physRoles Tu Rf) (cutPlainF pd R Mv).fibre (physLetterT Tu Rf) (cutLB Tu Rf) a m =
        cupKBA (physRoles Tu Rf) (cutPlainF pd R Mv).fibre (physLetterT Tu Rf) (cutLB Tu Rf) a m *
          (show Matrix ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) m a)
              ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) m a) ℂ from
            (cutFibreF pd R Mv).rightMulMat (cutMulG pd Tu Rf hc hw₁ hw₂)
              ((cutReadingB pd R).superComp Mv Lc U V eqv s c a) m)ᵀ := by
  have htot := (cutReadingB pd R).htot_range_of_sum (P := Pl) U V _ hsum
  refine ⟨(cutReadingB pd R).superComp_grade Mv Lc U V eqv s hγ hcodd a, fun x hx => ?_, ?_, ?_, ?_,
    fun m => cutFermion_cup_slide pd R Mv Tu Rf hc hw₁ hw₂
      (fun a => (cutReadingB pd R).superComp Mv Lc U V eqv s c a) a m⟩
  · rw [F.tagGradeSum_one_eq_liftPair] at hx
    exact (cutReadingB pd R).superComp_central_range Mv Lc U V eqv s (cutMulG pd Tu Rf hc hw₁ hw₂) hee heo hoe hoo
      hshape hmulA hs _ htot hcc a x hx
  · rw [(cutReadingB pd R).leftMul_superComp Mv Lc (cutMulG pd Tu Rf hc hw₁ hw₂) U V hee heo hoe hoo hshape eqv s
      hmulA, hc2]
    exact (cutReadingB pd R).superComp_unit Mv Lc U V eqv s hs _ hη he hue a
  · exact F.cutFibreStar_superComp_self Lc hu hw eqv s Rf hc hw₁ hw₂ hee heo hoe hoo hshape hmulA hs _ hηL hηR hF
      hη he hue hsum hU hV hcs a
  · rw [F.tagGradeSum_one_eq_liftPair]
    exact (cutReadingB pd R).superComp_fix Mv Lc U V eqv s _ hU hV c a

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
