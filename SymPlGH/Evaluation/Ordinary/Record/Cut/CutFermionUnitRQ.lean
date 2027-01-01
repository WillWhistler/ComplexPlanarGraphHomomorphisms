module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitGrades
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionNeutralGrade
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The components of the controlled projector of `A` commute with the balanced units

Theorem 17.23 and Lemma 17.27 (the components of the controlled projectors
commute with the matrix units), Lemma 17.19. For matrix units of the blocks, the diagonal
sum of the left units of one block commutes with every left and right unit, and so does that of the right units
(`MatrixUnitActs.blockL_comm`, `MatrixUnitActs.blockR_comm`). Over the pairs, the component of the controlled
projector of `A` at a point is the tag of the point (`hRQAR`). By the factorization of the tags of `A` into a grade
factor and the left and right multiplications by block units (`hT4`), this tag is the grade reader times the
diagonal sums of the units of two blocks (the links `hlinkL`, `hlinkR`). It therefore commutes with the units once the
grade readers do (`cutVecUnits_hRQmA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary
open Matrix

section Units

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {R : RegularFibre F J₀}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

private theorem sum_ite_and {M : Type} [AddCommMonoid M] (P : Prop) [Decidable P] (p : Fin B) (X : Fin B → M) :
    ∑ r, (if P ∧ r = p then X r else 0) = if P then X p else 0 := by
  by_cases hP : P <;> simp [hP]

private theorem sum_ite_and' {M : Type} [AddCommMonoid M] (P : Prop) [Decidable P] (p : Fin B) (X : Fin B → M) :
    ∑ r, (if P ∧ p = r then X r else 0) = if P then X p else 0 := by
  by_cases hP : P <;> simp [hP]

variable {ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {y : L} (h : MatrixUnitActs ML MR y)
include h

/-- **The diagonal sum of the left units of a block commutes with the left and the right units.** -/
theorem MatrixUnitActs.blockL_comm (i' : Blk) (i : Blk) (p q : Fin B) (l m : J₀) :
    (∑ r, ML y i' r r l m) * ML y i p q l m = ML y i p q l m * ∑ r, ML y i' r r l m ∧
      (∑ r, ML y i' r r l m) * MR y i p q l m = MR y i p q l m * ∑ r, ML y i' r r l m := by
  constructor
  · rw [Finset.sum_mul, Finset.mul_sum]
    simp only [h.mulL]
    rw [sum_ite_and (i' = i) p (fun r => ML y i' r q l m), sum_ite_and' (i = i') q (fun r => ML y i p r l m)]
    by_cases hi : i' = i
    · subst hi
      simp
    · simp [hi, Ne.symm hi]
  · rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => h.commLR l m i' r r i p q

/-- **The diagonal sum of the right units of a block commutes with the left and the right units.** -/
theorem MatrixUnitActs.blockR_comm (i' : Blk) (i : Blk) (p q : Fin B) (l m : J₀) :
    (∑ r, MR y i' r r l m) * ML y i p q l m = ML y i p q l m * ∑ r, MR y i' r r l m ∧
      (∑ r, MR y i' r r l m) * MR y i p q l m = MR y i p q l m * ∑ r, MR y i' r r l m := by
  constructor
  · rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => (h.commLR l m i p q i' r r).symm
  · rw [Finset.sum_mul, Finset.mul_sum]
    simp only [h.mulR]
    rw [sum_ite_and' (i' = i) q (fun r => MR y i' p r l m), sum_ite_and (i = i') p (fun r => MR y i r q l m)]
    by_cases hi : i' = i
    · subst hi
      simp
    · simp [hi, Ne.symm hi]

end Units

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits GradeTagsA GradedMulR
  gradeOf unitReadA lmulA rmulA)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open scoped Matrix

universe u v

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

open scoped Notation.Tu Notation.RgR_PpR Notation.CR Notation.RgF Notation.PpF_parF Notation.TfE Notation.TGS
  Notation.CF SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ
attribute [local instance] CutFieldsF.gG CutFieldsF.fG CutFieldsF.dG CutFieldsF.aG CutFieldsF.fGy CutFieldsF.dGy


/-- **The tags of `A` over the pairs commute with the balanced units** Lemmas 17.19 and 17.27: a tag is the grade
reader times the diagonal sums of the units of the two blocks of the tag, and each factor commutes with the units. -/
theorem cutVecUnits_tag_comm (F : CutFieldsFP pd R Mv O) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (mL mR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
      Matrix ((RgF).Idx (.letter y) a b) ((RgF).Idx (.letter y) a b) ℂ)
    (hm : MatrixUnitActs mL mR (cutL .even))
    (eB : Blk → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (blkOf : cutGy (Lf := Lf) F.nT (cutL .even) → Blk × Blk)
    (hT4 : ∀ g : cutGy (Lf := Lf) F.nT (cutL .even),
      F.tA (cutGyA F.nT g) = gradeOf F.gt F.tagTr₀ (cutGrOfF F.gtag _ g) ≫
        lmulA _ _ R (eB (blkOf g).1) ≫ rmulA _ _ R (eB (blkOf g).2))
    (hlinkL : ∀ i (b c : J₀), ∑ p, mL (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitL pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c)
    (hlinkR : ∀ i (b c : J₀), ∑ p, mR (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitR pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c)
    (hGRm : ∀ (g : F.Gl) i p₁ q₁ (b c : J₀),
      TGS (cutL .even) g b c * mL (cutL .even) i p₁ q₁ b c = mL (cutL .even) i p₁ q₁ b c * TGS (cutL .even) g b c ∧
        TGS (cutL .even) g b c * mR (cutL .even) i p₁ q₁ b c = mR (cutL .even) i p₁ q₁ b c * TGS (cutL .even) g b c)
    (g : cutGy (Lf := Lf) F.nT (cutL .even)) (i : Blk) (p₁ q₁ : Fin B) (b c : J₀) :
    TfE (cutL .even) g b c * mL (cutL .even) i p₁ q₁ b c = mL (cutL .even) i p₁ q₁ b c * TfE (cutL .even) g b c ∧
      TfE (cutL .even) g b c * mR (cutL .even) i p₁ q₁ b c = mR (cutL .even) i p₁ q₁ b c * TfE (cutL .even) g b c := by
  have hR : (cutFermionFibre pd R Mv).liftPair (fun a c => (cutReadingB pd R).fibreMor Pl
      (strandConj pd R (rmulA _ _ R (eB (blkOf g).2))) a c) b c = ∑ r, mR (cutL .even) (blkOf g).2 r r b c := by
    rw [hlinkR, Fin.sum_univ_one]
    congr 1
    funext a c
    exact (cutUnitR_even pd R Pl (fun i (_ _ : Fin 1) => eB i) _ 0 0 a c).symm
  have hL : (cutFermionFibre pd R Mv).liftPair (fun a c => (cutReadingB pd R).fibreMor Pl
      (strandConj pd R (lmulA _ _ R (eB (blkOf g).1))) a c) b c = ∑ r, mL (cutL .even) (blkOf g).1 r r b c := by
    rw [hlinkL, Fin.sum_univ_one]
    congr 1
    funext a c
    exact (cutUnitL_even pd R Pl (fun i (_ _ : Fin 1) => eB i) _ 0 0 a c).symm
  have hG := CutFieldsFP.tagGradeSum_eq_liftPair pd R Mv O F (cutGrOfF F.gtag _ g) b c
  have hcomp : TfE (cutL .even) g b c =
      (∑ r, mR (cutL .even) (blkOf g).2 r r b c) * (∑ r, mL (cutL .even) (blkOf g).1 r r b c) *
        TGS (cutL .even) (cutGrOfF F.gtag _ g) b c := by
    have h1 : (fun a c => cutTagFibT pd R Pl F.tA (cutL .even) g a c) = fun a c =>
        (cutReadingB pd R).fibreMor Pl (strandConj pd R (rmulA _ _ R (eB (blkOf g).2))) a c *
          (cutReadingB pd R).fibreMor Pl (strandConj pd R (lmulA _ _ R (eB (blkOf g).1))) a c *
            (cutReadingB pd R).fibreMor Pl (strandConj pd R (gradeOf F.gt F.tagTr₀ (cutGrOfF F.gtag _ g))) a c := by
      funext a c
      rw [cutTagFibT_even, hT4, ← strandConj_comp, ← strandConj_comp, fibreMor_comp₃]
    refine (congrArg (fun H => (cutFermionFibre pd R Mv).liftPair H b c) h1).trans ?_
    refine ((cutFermionFibre pd R Mv).liftPair_mul _ _ b c).trans ?_
    rw [hG, ← hR, ← hL]
    exact congrArg (· * _) ((cutFermionFibre pd R Mv).liftPair_mul _ _ b c)
  rw [hcomp]
  have c1 : Commute (∑ r, mR (cutL .even) (blkOf g).2 r r b c) (mL (cutL .even) i p₁ q₁ b c) :=
    (hm.blockR_comm (blkOf g).2 i p₁ q₁ b c).1
  have c2 : Commute (∑ r, mL (cutL .even) (blkOf g).1 r r b c) (mL (cutL .even) i p₁ q₁ b c) :=
    (hm.blockL_comm (blkOf g).1 i p₁ q₁ b c).1
  have c3 : Commute (TGS (cutL .even) (cutGrOfF F.gtag _ g) b c) (mL (cutL .even) i p₁ q₁ b c) :=
    (hGRm _ i p₁ q₁ b c).1
  have d1 : Commute (∑ r, mR (cutL .even) (blkOf g).2 r r b c) (mR (cutL .even) i p₁ q₁ b c) :=
    (hm.blockR_comm (blkOf g).2 i p₁ q₁ b c).2
  have d2 : Commute (∑ r, mL (cutL .even) (blkOf g).1 r r b c) (mR (cutL .even) i p₁ q₁ b c) :=
    (hm.blockL_comm (blkOf g).1 i p₁ q₁ b c).2
  have d3 : Commute (TGS (cutL .even) (cutGrOfF F.gtag _ g) b c) (mR (cutL .even) i p₁ q₁ b c) :=
    (hGRm _ i p₁ q₁ b c).2
  exact ⟨((c1.mul_left c2).mul_left c3).eq, ((d1.mul_left d2).mul_left d3).eq⟩

/-- **The components of the controlled projector of `A` over the pairs commute with the balanced
units** Lemmas 17.19 and 17.27: the component at a point is the tag of the point (`hRQAR`). -/
theorem cutVecUnits_hRQmA (F : CutFieldsFP pd R Mv O) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (mL mR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
      Matrix ((RgF).Idx (.letter y) a b) ((RgF).Idx (.letter y) a b) ℂ)
    (hm : MatrixUnitActs mL mR (cutL .even))
    (eB : Blk → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (blkOf : cutGy (Lf := Lf) F.nT (cutL .even) → Blk × Blk)
    (hT4 : ∀ g : cutGy (Lf := Lf) F.nT (cutL .even),
      F.tA (cutGyA F.nT g) = gradeOf F.gt F.tagTr₀ (cutGrOfF F.gtag _ g) ≫
        lmulA _ _ R (eB (blkOf g).1) ≫ rmulA _ _ R (eB (blkOf g).2))
    (hlinkL : ∀ i (b c : J₀), ∑ p, mL (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitL pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c)
    (hlinkR : ∀ i (b c : J₀), ∑ p, mR (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitR pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c)
    (hGRm : ∀ (g : F.Gl) i p₁ q₁ (b c : J₀),
      TGS (cutL .even) g b c * mL (cutL .even) i p₁ q₁ b c = mL (cutL .even) i p₁ q₁ b c * TGS (cutL .even) g b c ∧
        TGS (cutL .even) g b c * mR (cutL .even) i p₁ q₁ b c = mR (cutL .even) i p₁ q₁ b c * TGS (cutL .even) g b c)
    (v : Fin Dp) (i : Blk) (p₁ q₁ : Fin B) (b c : J₀) :
    codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ b c v * mL (cutL .even) i p₁ q₁ b c =
        mL (cutL .even) i p₁ q₁ b c * codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ b c v ∧
      codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ b c v * mR (cutL .even) i p₁ q₁ b c =
        mR (cutL .even) i p₁ q₁ b c *
          codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ b c v := by
  have e : codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ b c v =
      TfE (cutL .even) (F.tagIx (compiledLetterIdx Lf.period .even) v) b c := by
    rw [cutCodeFibreF_comp]
    exact congrArg (fun H => (cutFermionFibre pd R Mv).liftPair H b c) (funext₂ fun a c => F.hRQAR v a c)
  rw [e]
  exact cutVecUnits_tag_comm pd R Mv O F mL mR hm eB blkOf hT4 hlinkL hlinkR hGRm _ i p₁ q₁ b c

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
