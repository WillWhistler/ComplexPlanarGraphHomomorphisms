module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionVacGrade
public import SymPlGH.Evaluation.Ordinary.Palette.StateGradeLMul
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedProductRead
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# Left multiplication by a vector of the unit grade commutes with the grade reader at the fermionic cut

Lemmas 17.16 and 17.27.

The tensor structure of the fibre over the pairs is natural for families read block by block when the second family
commutes with the move (`RegularFermionFibre.fermionJ_natural_fam`); the fibres of morphisms of the reading commute
with the move, so it is natural for every pair of morphisms (`cutFermionJ_natural_mor`). The generated product of the
strand at the cut reads as the product of the strand read in the range of `A` (`cutMulG_read`), and the grade readers
grade that product (`conj_gradeOf_mulCut`). So, on the fibre over the pairs, the left multiplication by a vector of
the unit grade sends the grade of `h` into the grade of `h` (`cutGrade_leftMulMat_grade`), and it commutes with the
grade reader of the unit grade (`CutFieldsFP.tagGradeSum_one_comm_leftMulMat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **The tensor structure over the pairs is natural for families read block by block** when it is natural for them
on the regular fibre and the second family commutes with the move. -/
theorem fermionJ_natural_fam {X X' Y Y' : Word L}
    (H : ∀ a c : J₀ × Bool, Matrix (R.Idx X' a c) (R.Idx X a c) ℂ)
    (K : ∀ a c : J₀ × Bool, Matrix (R.Idx Y' a c) (R.Idx Y a c) ℂ)
    (HK : ∀ a c : J₀ × Bool, Matrix (R.Idx (.tensor X' Y') a c) (R.Idx (.tensor X Y) a c) ℂ)
    (hnat : ∀ a c b (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ),
      HK a c *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) = R.J X' Y' a c *ᵥ relTensorVec b (H a b *ᵥ x) (K b c *ᵥ y))
    (hK : R.MoveEquivariant K) (a c b : J₀) (x : R.fermionIdx X a b → ℂ) (y : R.fermionIdx Y b c → ℂ) :
    R.liftPair HK a c *ᵥ (R.fermionJ X Y a c *ᵥ relTensorVec b x y) =
      R.fermionJ X' Y' a c *ᵥ relTensorVec b (R.liftPair H a b *ᵥ x) (R.liftPair K b c *ᵥ y) := by
  funext ⟨u, o⟩
  rw [R.liftPair_apply_mulVec, R.fermionJ_mulVec', R.fermionJ_mulVec, mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hnat (a, false) (c, u) (b, s), R.liftPair_mulVec H a b x s, R.moveBy_equivariant hK b c s u y]

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter gradeOf mulReadA RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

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

variable (pd R Mv) in
/-- **The tensor structure of the fibre over the pairs at the cut is natural for morphisms of the reading.** -/
theorem cutFermionJ_natural_mor {X X' Y Y' : Word (PLetter Lf.period)}
    (u : (cutReadingB pd R).w X ⟶ (cutReadingB pd R).w X') (w : (cutReadingB pd R).w Y ⟶ (cutReadingB pd R).w Y')
    (a c b : J₀) (x : (cutFermionFibre pd R Mv).fermionIdx X a b → ℂ)
    (y : (cutFermionFibre pd R Mv).fermionIdx Y b c → ℂ) :
    (cutFermionFibre pd R Mv).liftPair (fun a c => (cutReadingB pd R).fibreMor Pl
        (((cutReadingB pd R).e X Y).hom ≫ (u ⊗ₘ w) ≫ ((cutReadingB pd R).e X' Y').inv) a c) a c *ᵥ
        ((cutFermionFibre pd R Mv).fermionJ X Y a c *ᵥ relTensorVec b x y) =
      (cutFermionFibre pd R Mv).fermionJ X' Y' a c *ᵥ
        relTensorVec b ((cutFermionFibre pd R Mv).liftPair (fun a c => (cutReadingB pd R).fibreMor Pl u a c) a b *ᵥ x)
          ((cutFermionFibre pd R Mv).liftPair (fun a c => (cutReadingB pd R).fibreMor Pl w a c) b c *ᵥ y) :=
  (cutFermionFibre pd R Mv).fermionJ_natural_fam _ _ _
    (fun a c b x y => (cutReadingB pd R).fibreJ_natural_mor Pl u w a c b x y)
    (fun a c => (cutReadingB pd R).fibreMor_fermionMoveMat Mv w a c) a c b x y

variable (pd R) in
/-- **Graded products read in the range of `A`**: a product of morphisms of the strand vanishing through the product
vanishes when read in the range of `A`. -/
theorem conj_tensor_mulCutAt_zero (c : CompiledLetter Lf.period) (hc : c = .even)
    (f g k : R.w (.letter (some CompiledLetter.even)) ⟶ R.w (.letter (some CompiledLetter.even)))
    (h0 : (f ⊗ₘ g) ≫ Palette.mulReadA _ _ R ≫ k = 0) :
    (strandConjAt pd R c hc f ⊗ₘ strandConjAt pd R c hc g) ≫ mulCutAt pd R c hc ≫ strandConjAt pd R c hc k = 0 := by
  subst hc
  simp only [strandConjAt, mulCutAt, Category.assoc, tensorHom_comp_tensorHom_assoc,
    reassoc_of% (cutOut_incl_even pd R), cutOut_incl_even pd R, Category.comp_id]
  rw [← tensorHom_comp_tensorHom_assoc, reassoc_of% h0, Limits.zero_comp, Limits.comp_zero]

/-- **The grade readers in the range of `A` grade the product of the strand read in the range of `A`.** -/
theorem CutFieldsFP.conj_gradeOf_mulCut (F : CutFieldsFP pd R Mv O) (h l : F.Gl) (hne : l ≠ h) :
    (strandConj pd R (gradeOf F.gt F.tagTr₀ 1) ⊗ₘ strandConj pd R (gradeOf F.gt F.tagTr₀ h)) ≫ mulCut pd R ≫
      strandConj pd R (gradeOf F.gt F.tagTr₀ l) = 0 := by
  have h0 := Palette.gradeOf_mul_ofF F.HG F.tagTr₀ F.hgm F.htm 1 h l (by rw [mul_one]; exact hne)
  exact conj_tensor_mulCutAt_zero pd R _ cutL_even_eq _ _ _ h0

variable (pd R Mv) in
/-- **The generated product of the strand at the cut reads as the product of the strand read in the range of
`A`.** -/
theorem cutMulG_read {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even]) :
    (cutReadingB pd R).G (cutMulG pd Tu Rf hc hw₁ hw₂) = ((cutReadingB pd R).e _ _).hom ≫ mulCut pd R :=
  G_genMul (cutReadingB pd R) (someL (physLetterT Tu Rf)) _ _ _ hw₁ hw₂
    ⟨gRZ Tu Rf pd.Z ((physRoles Tu Rf).coupon .copy) hc, (gRZ_rRealB pd Tu Rf _ hc).mem⟩ (mulCut pd R)
    (cutReadingB_G_copy_one pd R Tu Rf hc)

variable (pd R Pl Mv) in
/-- **A morphism of the strand read in the range of `A` on the fibre over the pairs** at a label. -/
abbrev cutStrandF (f : wA ⟶ wA) (a : J₀) :
    Matrix ((cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a) ((cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a)
      ℂ :=
  (cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl f b c) a a

open scoped Notation.Φ

/-- **Left multiplication by a vector of the unit grade keeps the grades** on the fibre over the pairs: between the
readers of two different grades it is zero. -/
theorem CutFieldsFP.cutGrade_leftMulMat_grade (F : CutFieldsFP pd R Mv O) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (a : J₀) (u : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ)
    (hu : (Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) a) *ᵥ u = u) (h l : F.Gl) (hne : l ≠ h) :
    Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ l)) a * (cutFibreF pd R Mv).leftMulMat (cutMulG pd Tu Rf hc hw₁ hw₂) u a *
        Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ h)) a = 0 := by
  set E := ((cutReadingB pd R).e _ _).hom ≫ (strandConj pd R (gradeOf F.gt F.tagTr₀ 1) ⊗ₘ
      strandConj pd R (gradeOf F.gt F.tagTr₀ h)) ≫ ((cutReadingB pd R).e _ _).inv with hE
  have hJ := cutFermionJ_natural_mor pd R Mv (Pl := Pl) (strandConj pd R (gradeOf F.gt F.tagTr₀ 1))
    (strandConj pd R (gradeOf F.gt F.tagTr₀ h)) a a a
  have hz : Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ l)) a *
      (cutFibreF pd R Mv).map (cutMulG pd Tu Rf hc hw₁ hw₂) a a *
      (cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl E b c) a a = 0 := by
    have hfam : ∀ b c, (cutReadingB pd R).fibreMor Pl (strandConj pd R (gradeOf F.gt F.tagTr₀ l)) b c *
        (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G (cutMulG pd Tu Rf hc hw₁ hw₂)) b c *
          (cutReadingB pd R).fibreMor Pl E b c = 0 := by
      intro b c
      rw [← GeneratedReading.fibreMor_comp, ← GeneratedReading.fibreMor_comp, cutMulG_read pd R Rf hc hw₁ hw₂]
      have e : E ≫ (((cutReadingB pd R).e _ _).hom ≫ mulCut pd R) ≫
          strandConj pd R (gradeOf F.gt F.tagTr₀ l) = 0 := by
        rw [hE]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [F.conj_gradeOf_mulCut h l hne, Limits.comp_zero]
      rw [e]
      exact GeneratedReading.fibreMor_zero Pl (cutReadingB pd R) _ _ b c
    have e3 := ((cutFermionFibre pd R Mv).liftPair_mul
      (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (gradeOf F.gt F.tagTr₀ l)) b c *
        (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G (cutMulG pd Tu Rf hc hw₁ hw₂)) b c)
      (fun b c => (cutReadingB pd R).fibreMor Pl E b c) a a).trans
      (congrArg (· * _) ((cutFermionFibre pd R Mv).liftPair_mul
        (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (gradeOf F.gt F.tagTr₀ l)) b c)
        (fun b c => (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G (cutMulG pd Tu Rf hc hw₁ hw₂)) b c) a a))
    refine e3.symm.trans ?_
    unfold RegularFermionFibre.liftPair
    exact (congrArg Matrix.blockDiagonal' (funext fun s => hfam (a, false) (a, s))).trans
      Matrix.blockDiagonal'_zero
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, RegularFibre.leftMulMat_mulVec]
  have hL : (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) u a
      (Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ h)) a *ᵥ Pi.single j 1) =
      (cutFibreF pd R Mv).map (cutMulG pd Tu Rf hc hw₁ hw₂) a a *ᵥ
        ((cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl E b c) a a *ᵥ
          ((cutFibreF pd R Mv).J _ _ a a *ᵥ relTensorVec a u (Pi.single j 1))) := by
    unfold RegularFibre.leftMul
    conv_lhs => rw [← hu]
    exact congrArg _ (hJ u (Pi.single j 1)).symm
  rw [hL, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]

/-- **The grade readers on the fibre over the pairs add up to the identity.** -/
theorem CutFieldsFP.sum_cutGrade (F : CutFieldsFP pd R Mv O) (a : J₀) :
    ∑ h, Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ h)) a = 1 := by
  refine ((cutFermionFibre pd R Mv).liftPair_sum _
    (fun h b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (gradeOf F.gt F.tagTr₀ h)) b c) a a).symm.trans ?_
  refine ((cutFermionFibre pd R Mv).liftPair_congr _ _ (fun b c => ?_) a a).trans
    ((cutFermionFibre pd R Mv).liftPair_one a a)
  refine (GeneratedReading.fibreMor_sum Pl (cutReadingB pd R) _ _ b c).symm.trans ?_
  rw [strandConj_sum, Palette.sum_gradeOf F.HG, strandConj_id]
  exact GeneratedReading.fibreMor_id Pl (cutReadingB pd R) _ b c

/-- **Left multiplication by a vector of the unit grade commutes with the grade reader of the unit grade** on the
fibre over the pairs Lemma 17.16 and Theorem 17.23. -/
theorem CutFieldsFP.tagGradeSum_one_comm_leftMulMat (F : CutFieldsFP pd R Mv O) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (a : J₀) (u : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ)
    (hu : tagGradeSum (R := cutFibreF pd R Mv)
      (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)) (cutGrOfF F.gtag) (cutL .even) 1
        a a *ᵥ u = u) :
    tagGradeSum (R := cutFibreF pd R Mv)
        (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)) (cutGrOfF F.gtag) (cutL .even) 1
          a a * (cutFibreF pd R Mv).leftMulMat (cutMulG pd Tu Rf hc hw₁ hw₂) u a =
      (cutFibreF pd R Mv).leftMulMat (cutMulG pd Tu Rf hc hw₁ hw₂) u a *
        tagGradeSum (R := cutFibreF pd R Mv)
          (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)) (cutGrOfF F.gtag)
            (cutL .even) 1 a a := by
  rw [F.tagGradeSum_one_eq_liftPair] at hu ⊢
  set Lm := (cutFibreF pd R Mv).leftMulMat (cutMulG pd Tu Rf hc hw₁ hw₂) u a
  set T := fun h => Φ (strandConj pd R (gradeOf F.gt F.tagTr₀ h)) a
  have z := fun h l (hne : l ≠ h) => F.cutGrade_leftMulMat_grade Rf hc hw₁ hw₂ a u hu h l hne
  have e1 : T 1 * Lm = T 1 * Lm * T 1 := by
    conv_lhs => rw [← Matrix.mul_one (T 1 * Lm), ← F.sum_cutGrade a, Matrix.mul_sum]
    rw [Finset.sum_eq_single 1 (fun h _ hh => z h 1 (Ne.symm hh)) (fun h1 => absurd (Finset.mem_univ _) h1)]
  have e2 : Lm * T 1 = T 1 * Lm * T 1 := by
    conv_lhs => rw [← Matrix.one_mul (Lm * T 1), ← F.sum_cutGrade a, Matrix.sum_mul]
    rw [Finset.sum_eq_single 1 (fun l _ hl => by rw [← Matrix.mul_assoc]; exact z 1 l hl)
      (fun h1 => absurd (Finset.mem_univ _) h1), Matrix.mul_assoc]
  exact e1.trans e2.symm

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
