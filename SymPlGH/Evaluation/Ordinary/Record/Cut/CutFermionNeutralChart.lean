module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionLines
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerStarN
public import SymPlGH.Evaluation.Symmetric.FermionSuperVecUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The neutral chart of the units from super points at the fermionic cut

Lemma 17.16 and Theorem 17.23, Lemma 17.27 (type M), Lemma 17.7, Section 17 (the vacuum range).

The grade readers grade the product of the strand read in the range of `A` with the unit grade on either side
(`CutFieldsFP.conj_gradeOf_mulCut_right`), so the right multiplication by a vector of the unit grade keeps the grades
(`CutFieldsFP.cutGrade_rightMulMat_grade`) and commutes with the grade reader of the unit grade
(`CutFieldsFP.cutStrandF_gradeOne_comm_rightMulMat`). The grade reader is self-adjoint and fixes the unit vector, so
it fixes both stars of the components of coordinate vectors of points in the unit grade
(`CutFieldsFP.cutStrandF_fibreStar_superComp`, `CutFieldsFP.cutStrandF_fibreStarR_superComp`). When the vacuum map
reads as the trivial grade reader, the components of the matrix units of the blocks of the coordinate algebra are
matrix-unit vectors of the fibre over the pairs (`CutFieldsFP.vecUnits_superComp_vac`), and their chart is injective
with image the vacuum range (`neutralChart_superComp`).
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

open scoped Notation.Tu Notation.PD_PW Notation.wA Notation.Φ

/-! ## The right multiplication by a vector of the unit grade -/

/-- **The grade readers in the range of `A` grade the product of the strand with the unit grade on the right.** -/
theorem CutFieldsFP.conj_gradeOf_mulCut_right (F : CutFieldsFP pd R Mv O) (h l : F.Gl) (hne : l ≠ h) :
    (strandConj pd R (gradeOf F.gt F.tagTr₀ h) ⊗ₘ strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) ≫ mulCut pd R ≫
      strandConj pd R (gradeOf F.gt F.tagTr₀ l) = 0 := by
  have h0 := Palette.gradeOf_mul_ofF F.HG F.tagTr₀ F.hgm F.htm h 1 l (by rw [one_mul]; exact hne)
  exact conj_tensor_mulCutAt_zero pd R _ cutL_even_eq _ _ _ h0

/-- **Right multiplication by a vector of the unit grade keeps the grades** on the fibre over the pairs, for a
product of the strand read as the product of the strand in the range of `A`: between the readers of two different
grades it is zero. -/
theorem CutFieldsFP.cutGrade_rightMulMat_grade (F : CutFieldsFP pd R Mv O)
    (μ : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL .even))) (.letter (cutL .even)))
    (hμ : (cutReadingB pd R).G μ = ((cutReadingB pd R).e _ _).hom ≫ mulCut pd R)
    (a : J₀) (u : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ)
    (hu : (Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a) *ᵥ u = u) (h l : F.Gl) (hne : l ≠ h) :
    Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ l)) a * (cutFibreF pd R Mv).rightMulMat μ u a *
        Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ h)) a = 0 := by
  set E := ((cutReadingB pd R).e _ _).hom ≫ (strandConj pd R (gradeOf F.gt F.tagTr₀ h) ⊗ₘ
      strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) ≫ ((cutReadingB pd R).e _ _).inv with hE
  have hJ := cutFermionJ_natural_mor pd R Mv (Pl := Pl) (strandConj pd R (gradeOf F.gt F.tagTr₀ h))
    (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a a a
  have hz : Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ l)) a * (cutFibreF pd R Mv).map μ a a *
      (cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl E b c) a a = 0 := by
    have hfam : ∀ b c, (cutReadingB pd R).fibreMor Pl (strandConj pd R (gradeOf F.gt F.tagTr₀ l)) b c *
        (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G μ) b c *
          (cutReadingB pd R).fibreMor Pl E b c = 0 := by
      intro b c
      rw [← GeneratedReading.fibreMor_comp, ← GeneratedReading.fibreMor_comp, hμ]
      have e : E ≫ (((cutReadingB pd R).e _ _).hom ≫ mulCut pd R) ≫
          strandConj pd R (gradeOf F.gt F.tagTr₀ l) = 0 := by
        rw [hE]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [F.conj_gradeOf_mulCut_right h l hne, Limits.comp_zero]
      rw [e]
      exact GeneratedReading.fibreMor_zero Pl (cutReadingB pd R) _ _ b c
    have e3 := ((cutFermionFibre pd R Mv).liftPair_mul
      (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (gradeOf F.gt F.tagTr₀ l)) b c *
        (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G μ) b c)
      (fun b c => (cutReadingB pd R).fibreMor Pl E b c) a a).trans
      (congrArg (· * _) ((cutFermionFibre pd R Mv).liftPair_mul
        (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (gradeOf F.gt F.tagTr₀ l)) b c)
        (fun b c => (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G μ) b c) a a))
    refine e3.symm.trans ?_
    unfold RegularFermionFibre.liftPair
    exact (congrArg Matrix.blockDiagonal' (funext fun s => hfam (a, false) (a, s))).trans
      Matrix.blockDiagonal'_zero
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, RegularFibre.rightMulMat_mulVec]
  have hL : (cutFibreF pd R Mv).rightMul μ u a
      (Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ h)) a *ᵥ Pi.single j 1) =
      (cutFibreF pd R Mv).map μ a a *ᵥ
        ((cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl E b c) a a *ᵥ
          ((cutFibreF pd R Mv).J _ _ a a *ᵥ relTensorVec a (Pi.single j 1) u)) := by
    unfold RegularFibre.rightMul
    conv_lhs => rw [← hu]
    exact congrArg _ (hJ (Pi.single j 1) u).symm
  rw [hL, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]

/-- **Right multiplication by a vector of the unit grade commutes with the grade reader of the unit grade** on the
fibre over the pairs Lemma 17.16 and Theorem 17.23. -/
theorem CutFieldsFP.cutStrandF_gradeOne_comm_rightMulMat (F : CutFieldsFP pd R Mv O)
    (μ : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL .even))) (.letter (cutL .even)))
    (hμ : (cutReadingB pd R).G μ = ((cutReadingB pd R).e _ _).hom ≫ mulCut pd R)
    (a : J₀) (u : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ)
    (hu : (Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a) *ᵥ u = u) :
    Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a * (cutFibreF pd R Mv).rightMulMat μ u a =
      (cutFibreF pd R Mv).rightMulMat μ u a * Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a := by
  set Rm := (cutFibreF pd R Mv).rightMulMat μ u a
  set T := fun h => Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ h)) a
  have z := fun h l (hne : l ≠ h) => F.cutGrade_rightMulMat_grade μ hμ a u hu h l hne
  have e1 : T 1 * Rm = T 1 * Rm * T 1 := by
    conv_lhs => rw [← Matrix.mul_one (T 1 * Rm), ← F.sum_cutGrade a, Matrix.mul_sum]
    rw [Finset.sum_eq_single 1 (fun h _ hh => z h 1 (Ne.symm hh)) (fun h1 => absurd (Finset.mem_univ _) h1)]
  have e2 : Rm * T 1 = T 1 * Rm * T 1 := by
    conv_lhs => rw [← Matrix.one_mul (Rm * T 1), ← F.sum_cutGrade a, Matrix.sum_mul]
    rw [Finset.sum_eq_single 1 (fun l _ hl => by rw [← Matrix.mul_assoc]; exact z 1 l hl)
      (fun h1 => absurd (Finset.mem_univ _) h1), Matrix.mul_assoc]
  exact e1.trans e2.symm

/-! ## The stars of the components in the unit grade -/

variable (Lc : LeftFermion Mv) {m m' : ℕ} {U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ wA)}
  {V : Fin m' → (fo ⟶ wA)}
  (hu : ∀ i i', U i' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  (hw : ∀ j j', V j' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ _).inv ≫ (U i ⊗ₘ U j) ≫ (cutReadingB pd R).pointMul (mulF pd) =
    ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ fo).inv ≫ (U i ⊗ₘ V j) ≫ (cutReadingB pd R).pointMul (mulF pd) =
    ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ fo).inv ≫ (V i ⊗ₘ U j) ≫ (cutReadingB pd R).pointMul (mulF pd) =
    ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ (cutReadingB pd R).pointMul (mulF pd) =
    ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → GeneratedReading.ptPar a + GeneratedReading.ptPar b = GeneratedReading.ptPar k)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))

include hu hw hee heo hoe hoo hshape hmulA in
/-- **The grade reader of the unit grade fixes the star of a component** of a coordinate vector of points in the unit
grade, with the unit among the even points Lemmas 17.27 and 17.16. -/
theorem CutFieldsFP.cutStrandF_fibreStar_superComp (F : CutFieldsFP pd R Mv O) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hm : mulF pd = cutMulG pd Tu Rf hc hw₁ hw₂) (hs : s ≠ 0)
    (hηL : (mulF pd).1 * ((unitF pd).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even)))) = ofEquiv (Equiv.uniqueProd (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hηR : (mulF pd).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even))) ⊗ₖ (unitF pd).1) =
        ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hF : (mulF pd).1ᴴ * (mulF pd).1 =
      ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (mulF pd).1) *
        (ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
          (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL .even)))) *
          ((mulF pd).1ᴴ ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))))))
    {e : Fin m ⊕ Fin m' → ℂ}
    (hη : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G (unitF pd) = ∑ k, e (.inl k) • U k)
    (he : ∀ j, e (.inr j) = 0) (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
    (hU : ∀ i, U i ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = U i)
    (hV : ∀ j, V j ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = V j) (x : Fin A.N → ℂ) (a : J₀) :
    Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a *ᵥ
        (cutFibreF pd R Mv).fibreStar (mulF pd) (unitF pd) ((cutReadingB pd R).superComp Mv Lc U V eqv s x a) =
      (cutFibreF pd R Mv).fibreStar (mulF pd) (unitF pd) ((cutReadingB pd R).superComp Mv Lc U V eqv s x a) := by
  have hfix : ∀ z, Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a *ᵥ
      (cutReadingB pd R).superComp Mv Lc U V eqv s z a = (cutReadingB pd R).superComp Mv Lc U V eqv s z a :=
    fun z => (cutReadingB pd R).superComp_fix Mv Lc U V eqv s _ hU hV z a
  have hTu : tagGradeSum (R := cutFibreF pd R Mv)
      (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)) (cutGrOfF F.gtag) (cutL .even) 1
        a a *ᵥ (cutReadingB pd R).superComp Mv Lc U V eqv s x a = (cutReadingB pd R).superComp Mv Lc U V eqv s x a := by
    rw [F.tagGradeSum_one_eq_liftPair]
    exact hfix x
  have hcomm := F.tagGradeSum_one_comm_leftMulMat Rf hc hw₁ hw₂ a _ hTu
  rw [F.tagGradeSum_one_eq_liftPair, ← hm] at hcomm
  have hTη : Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a *ᵥ (cutFibreF pd R Mv).unitVec (unitF pd) a =
      (cutFibreF pd R Mv).unitVec (unitF pd) a := by
    rw [← (cutReadingB pd R).superComp_unit Mv Lc U V eqv s hs (unitF pd) hη he hue a]
    exact hfix A.u
  exact (cutFibreF pd R Mv).mulVec_fibreStar_of_comm (mulF pd) (unitF pd) hηL hηR hF
    ((cutReadingB pd R).superComp Mv Lc U V eqv s x a) _ (F.cutStrandF_gradeOne_adjoint a) hTη hcomm

include hu hw hee heo hoe hoo hshape hmulA in
/-- **The grade reader of the unit grade fixes the right star of a component** of a coordinate vector of points in
the unit grade, with the unit among the even points Lemmas 17.27 and 17.16. -/
theorem CutFieldsFP.cutStrandF_fibreStarR_superComp (F : CutFieldsFP pd R Mv O) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hm : mulF pd = cutMulG pd Tu Rf hc hw₁ hw₂) (hs : s ≠ 0)
    (hηL : (mulF pd).1 * ((unitF pd).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even)))) = ofEquiv (Equiv.uniqueProd (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hηR : (mulF pd).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even))) ⊗ₖ (unitF pd).1) =
        ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hFR : (mulF pd).1ᴴ * (mulF pd).1 =
      ((mulF pd).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even)))) *
        ((ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
          (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL .even)))))ᴴ *
          ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (mulF pd).1ᴴ)))
    {e : Fin m ⊕ Fin m' → ℂ}
    (hη : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G (unitF pd) = ∑ k, e (.inl k) • U k)
    (he : ∀ j, e (.inr j) = 0) (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
    (hU : ∀ i, U i ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = U i)
    (hV : ∀ j, V j ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = V j) (x : Fin A.N → ℂ) (a : J₀) :
    Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a *ᵥ
        (cutFibreF pd R Mv).fibreStarR (mulF pd) (unitF pd) ((cutReadingB pd R).superComp Mv Lc U V eqv s x a) =
      (cutFibreF pd R Mv).fibreStarR (mulF pd) (unitF pd) ((cutReadingB pd R).superComp Mv Lc U V eqv s x a) := by
  have hfix : ∀ z, Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a *ᵥ
      (cutReadingB pd R).superComp Mv Lc U V eqv s z a = (cutReadingB pd R).superComp Mv Lc U V eqv s z a :=
    fun z => (cutReadingB pd R).superComp_fix Mv Lc U V eqv s _ hU hV z a
  have hμ : (cutReadingB pd R).G (mulF pd) = ((cutReadingB pd R).e _ _).hom ≫ mulCut pd R := by
    rw [hm]
    exact cutMulG_read pd R Rf hc hw₁ hw₂
  have hcomm := F.cutStrandF_gradeOne_comm_rightMulMat (mulF pd) hμ a _ (hfix x)
  have hTη : Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a *ᵥ (cutFibreF pd R Mv).unitVec (unitF pd) a =
      (cutFibreF pd R Mv).unitVec (unitF pd) a := by
    rw [← (cutReadingB pd R).superComp_unit Mv Lc U V eqv s hs (unitF pd) hη he hue a]
    exact hfix A.u
  exact (cutFibreF pd R Mv).mulVec_fibreStarR_of_comm hηL hηR hFR
    ((cutReadingB pd R).superComp Mv Lc U V eqv s x a) _ (F.cutStrandF_gradeOne_adjoint a) hTη hcomm

/-! ## The units and their neutral chart on the vacuum range -/

include hu hw hee heo hoe hoo hshape hmulA in
/-- **Matrix units of the coordinate algebra give matrix-unit vectors of the fibre over the pairs at the cut**
(Lemma 17.27 type M; Lemma 17.16 on the neutral component), for orthonormal points in the vacuum range resolving
it, with the unit among the even points, when the vacuum map reads as the trivial grade reader. -/
theorem CutFieldsFP.vecUnits_superComp_vac (F : CutFieldsFP pd R Mv O) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hm : mulF pd = cutMulG pd Tu Rf hc hw₁ hw₂) (hs : s ≠ 0)
    (hηL : (mulF pd).1 * ((unitF pd).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even)))) = ofEquiv (Equiv.uniqueProd (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hηR : (mulF pd).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL .even))
      (.letter (cutL .even))) ⊗ₖ (unitF pd).1) =
        ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim (.letter (cutL .even))) Unit))
    (hF : (mulF pd).1ᴴ * (mulF pd).1 =
      ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (mulF pd).1) *
        (ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
          (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL .even)))) *
          ((mulF pd).1ᴴ ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))))))
    (hFR : (mulF pd).1ᴴ * (mulF pd).1 =
      ((mulF pd).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even)))) *
        ((ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
          (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL .even)))))ᴴ *
          ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (mulF pd).1ᴴ)))
    {e : Fin m ⊕ Fin m' → ℂ}
    (hη : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G (unitF pd) = ∑ k, e (.inl k) • U k)
    (he : ∀ j, e (.inr j) = 0) (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ₀ : R.G Q₀ = gradeOf F.gt F.tagTr₀ 1)
    (hres : ∀ (b : J₀) (t : Bool) (h : Pl.obj (b, false) ⟶ wA ⊗ Pl.obj (b, t)),
      h ≫ (strandConj pd R (R.G Q₀) ▷ Pl.obj (b, t)) = h →
        h ≫ ((∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
          ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j) ▷ Pl.obj (b, t)) = h)
    (hU : ∀ i, U i ≫ strandConj pd R (R.G Q₀) = U i) (hV : ∀ j, V j ≫ strandConj pd R (R.G Q₀) = V j)
    {r B : ℕ} {c : Fin r → Fin B → Fin B → Fin A.N → ℂ} (hcu : FinSuperStarAlgebra.StarMatrixUnits A c) :
    RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd))
      (fun l p q b => (cutReadingB pd R).superComp Mv Lc U V eqv s (c l p q) b) := by
  rw [hQ₀] at hres hU hV
  exact GeneratedReading.vecUnits_superComp_range Mv (cutReadingB pd R) Lc hu hw eqv s (mulF pd) hee heo hoe hoo
    hshape hmulA hs (unitF pd) hηL hηR hF hFR hη he hue _ hres hU hV
    (fun x b => F.cutStrandF_fibreStar_superComp Lc hu hw eqv s hee heo hoe hoo hshape hmulA Rf hc hw₁ hw₂ hm hs
      hηL hηR hF hη he hue hU hV x b)
    (fun x b => F.cutStrandF_fibreStarR_superComp Lc hu hw eqv s hee heo hoe hoo hshape hmulA Rf hc hw₁ hw₂ hm hs
      hηL hηR hFR hη he hue hU hV x b) hcu

include hu hw in
/-- **The chart of the units from super points is injective onto the vacuum range** at every label (Lemma 17.16
on the neutral component; Lemma 17.7): for orthonormal points in the vacuum range resolving it, components of
matrix units of blocks of dimension `B²` that are matrix-unit vectors. -/
theorem neutralChart_superComp (hs : s ≠ 0)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hres : ∀ (b : J₀) (t : Bool) (h : Pl.obj (b, false) ⟶ wA ⊗ Pl.obj (b, t)),
      h ≫ (strandConj pd R (R.G Q₀) ▷ Pl.obj (b, t)) = h →
        h ≫ ((∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
          ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j) ▷ Pl.obj (b, t)) = h)
    (hU : ∀ i, U i ≫ strandConj pd R (R.G Q₀) = U i) (hV : ∀ j, V j ≫ strandConj pd R (R.G Q₀) = V j)
    (Z : A.EvenBlocks) {B : ℕ} (hk : ∀ l, Z.k l = B ^ 2) {c : Fin Z.r → Fin B → Fin B → Fin A.N → ℂ}
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd))
      ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd)) ((cutFibreF pd R Mv).unitVec (unitF pd))
      (fun l p q b => (cutReadingB pd R).superComp Mv Lc U V eqv s (c l p q) b))
    (hdiag : ∀ l, ∑ p, c l p p = Z.z l) :
    NeutralChart pd R Mv (fun l p q b => (cutReadingB pd R).superComp Mv Lc U V eqv s (c l p q) b)
      (fun a => (cutFermionFibre pd R Mv).liftPair
        (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (R.G Q₀)) b c) a a) where
  inj a := (GeneratedReading.unitChart_superComp_range Mv (cutReadingB pd R) Lc hu hw eqv s (mulF pd) hs _ hres hU
    hV Z hk hx hdiag a).1
  range a v := (GeneratedReading.unitChart_superComp_range Mv (cutReadingB pd R) Lc hu hw eqv s (mulF pd) hs _ hres
    hU hV Z hk hx hdiag a).2 v

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
