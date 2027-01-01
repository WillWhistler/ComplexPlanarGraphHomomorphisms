module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitRQ
public import SymPlGH.Evaluation.Symmetric.FermionNeutralSpanComm
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEvenUnitsP
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The components of the controlled projectors of the typed `X` commute with the units of the neutral fibre

Theorem 17.23 (the output tags specify the block and `k`), Lemma 17.27 (the components of the controlled projectors
commute with the matrix units), Lemmas 17.16 and 17.19. Over the pairs, the component of the
controlled projector of a typed `X` at an opened point is the lift of the
fibre of the controlled projector pinned at the point (`cutCodeFibreF_comp`, `codeCompOf_openedCodeFibre`). The units
on `X` are the left and right multiplications by vectors of the neutral fibre, combinations of the components of the
even and odd points of a frame of `N_cat` (`PointSpan`). So when the pinned controlled projector commutes with the
left and right multiplications by these points, the components commute with the units
(`cutVecUnits_hRQmX`); with the components of `A` (`cutVecUnits_hRQmA`) this is the field `hRQm` of the tags of the
units (`cutVecUnits_hRQm`).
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

/-- The components of the controlled projector of a typed `X` over the pairs are the lifts of the fibres of the
controlled projector pinned at the opened points. -/
theorem cutCodeCompX_eq (o : Bool) (v : Fin Dp) (b c : J₀) :
    codeCompOf CF RQX[o] b c v =
      (cutFermionFibre pd R Mv).liftPair ((cutReadingB pd R).fibreMor Pl kX[o, v]) b c := by
  rw [cutCodeFibreF_comp]
  exact congrArg (fun H => (cutFermionFibre pd R Mv).liftPair H b c) (funext₂ fun a c =>
    GeneratedReading.codeCompOf_openedCodeFibre Pl (cutReadingB pd R) O (cutPlainR pd R Pl) RQX[o] a c v)

include Lc hEL hWL hER hWR in
/-- **The components of the controlled projectors of the typed `X` and its dual over the pairs commute with the units
of every family of vectors of the neutral fibre** Lemmas 17.16, 17.19 and 17.27 and Theorem 17.23, when the pinned
controlled projectors commute with the left and the right multiplications by the even and odd points of `N_cat`. -/
theorem cutVecUnits_hRQmX {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (x : Blk → Fin B → Fin B → ∀ a : J₀, (RgF).Idx (.letter qStrandL) a a → ℂ)
    (hxs : ∀ i p q a, (cutReadingB pd R).PointSpan Mv Lc u w a (x i p q a))
    (o : Bool) (v : Fin Dp) (i : Blk) (p q : Fin B) (b c : J₀) :
    codeCompOf CF RQX[o] b c v * cutUnitLF pd R Mv x (cutL (.odd o)) i p q b c =
        cutUnitLF pd R Mv x (cutL (.odd o)) i p q b c * codeCompOf CF RQX[o] b c v ∧
      codeCompOf CF RQX[o] b c v * cutUnitRF pd R Mv x (cutL (.odd o)) i p q b c =
        cutUnitRF pd R Mv x (cutL (.odd o)) i p q b c * codeCompOf CF RQX[o] b c v := by
  rw [cutCodeCompX_eq, cutUnitLF_odd, cutUnitRF_odd]
  exact ⟨(cutReadingB pd R).pair_vecL_comm_of_points Mv Lc u w (actLX pd o) kX[o, v] (hEL o v) (hWL o v)
      b c (x i p q b) (hxs i p q b),
    (cutReadingB pd R).pair_vecR_comm_of_points Mv Lc u w (actRX pd o) kX[o, v] (hER o v) (hWR o v)
      b c (x i p q c) (hxs i p q c)⟩

include Lc hEL hWL hER hWR in
/-- **The components of the controlled projectors of `A`, the typed `X` and its dual over the pairs commute with the
units of matrix-unit vectors** (the field `hRQm` of the tags of the units; Lemmas 17.19 and 17.27
and Theorem 17.23): on `A` by the
factorization of its tags through block units and grade readers commuting with the units, on `X` and its dual by the
commutation of the pinned controlled projectors with the multiplications by the points of `N_cat`. -/
theorem cutVecUnits_hRQm (F : CutFieldsFP pd R Mv O) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (x : Blk → Fin B → Fin B → ∀ a : J₀, (RgF).Idx (.letter qStrandL) a a → ℂ)
    (hxs : ∀ i p q a, (cutReadingB pd R).PointSpan Mv Lc u w a (x i p q a))
    (hm : MatrixUnitActs (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) (cutL .even))
    (eB : Blk → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (blkOf : cutGy (Lf := Lf) F.nT (cutL .even) → Blk × Blk)
    (hT4 : ∀ g : cutGy (Lf := Lf) F.nT (cutL .even),
      F.tA (cutGyA F.nT g) = gradeOf F.gt F.tagTr₀ (cutGrOfF F.gtag _ g) ≫
        lmulA _ _ R (eB (blkOf g).1) ≫ rmulA _ _ R (eB (blkOf g).2))
    (hlinkL : ∀ i (b c : J₀), ∑ p, cutUnitLF pd R Mv x (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitL pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c)
    (hlinkR : ∀ i (b c : J₀), ∑ p, cutUnitRF pd R Mv x (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitR pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c)
    (hGRm : ∀ (g : F.Gl) i p₁ q₁ (b c : J₀),
      TGS (cutL .even) g b c * cutUnitLF pd R Mv x (cutL .even) i p₁ q₁ b c =
          cutUnitLF pd R Mv x (cutL .even) i p₁ q₁ b c * TGS (cutL .even) g b c ∧
        TGS (cutL .even) g b c * cutUnitRF pd R Mv x (cutL .even) i p₁ q₁ b c =
          cutUnitRF pd R Mv x (cutL .even) i p₁ q₁ b c * TGS (cutL .even) g b c) :
    ∀ y : CompiledLetter Lf.period, ActsOn y → ∀ (v : Fin Dp) i p q (b c : J₀),
      codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period y), pd.RQ_memB _⟩ b c v *
          cutUnitLF pd R Mv x (cutL y) i p q b c =
        cutUnitLF pd R Mv x (cutL y) i p q b c *
          codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period y), pd.RQ_memB _⟩ b c v ∧
      codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period y), pd.RQ_memB _⟩ b c v *
          cutUnitRF pd R Mv x (cutL y) i p q b c =
        cutUnitRF pd R Mv x (cutL y) i p q b c *
          codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period y), pd.RQ_memB _⟩ b c v := by
  intro y hy v i p q b c
  rcases hy with rfl | ⟨o, rfl⟩
  · exact cutVecUnits_hRQmA pd R Mv O F _ _ hm eB blkOf hT4 hlinkL hlinkR hGRm v i p q b c
  · exact cutVecUnits_hRQmX pd R Mv O Lc u w hEL hWL hER hWR x hxs o v i p q b c

include Lc hEL hWL hER hWR in
/-- **The components of the controlled projectors of the typed `X` and its dual over the pairs commute with the
generated left and right multiplications by every combination of the components of the points and with the
grading** (Lemma 17.27, Clifford summands and the typed reader; Lemma 17.16): the vector need not lie in the
span of the matrix units; the grading commutes with every family read block by block. -/
theorem cutVecUnits_hRQu (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (uq : ∀ a : J₀, (RgF).Idx (.letter (cutL .even)) a a → ℂ)
    (huq : ∀ a, (cutReadingB pd R).PointSpan Mv Lc u w a (uq a))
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
    codeCompOf CF RQX[o] l m v * (RgF).leftMulMat (cutActLXG pd T Rf o hcu hca h₁ h₂ h₃ h₄) (uq l) m =
        (RgF).leftMulMat (cutActLXG pd T Rf o hcu hca h₁ h₂ h₃ h₄) (uq l) m * codeCompOf CF RQX[o] l m v ∧
      codeCompOf CF RQX[o] l m v * (RgF).rightMulMat (cutActRXG pd T Rf o hs hs₁ hs₂) (uq m) l =
        (RgF).rightMulMat (cutActRXG pd T Rf o hs hs₁ hs₂) (uq m) l * codeCompOf CF RQX[o] l m v ∧
      codeCompOf CF RQX[o] l m v * gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) l m) =
        gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) l m) * codeCompOf CF RQX[o] l m v := by
  have eL : cutActLXG pd T Rf o hcu hca h₁ h₂ h₃ h₄ = actLX pd o := (actLX_eq_gRZ pd R T Rf o hcu hca h₁ h₂ h₃ h₄).symm
  have eR : cutActRXG pd T Rf o hs hs₁ hs₂ = actRX pd o := (actRX_eq_gRZ pd R T Rf o hs hs₁ hs₂).symm
  rw [eL, eR, ← RegularFibre.vecL_actFam, ← RegularFibre.vecR_actFam, cutCodeCompX_eq,
    RegularFermionFibre.gradingOp_pairPar]
  exact ⟨(cutReadingB pd R).pair_vecL_comm_of_points Mv Lc u w (actLX pd o) kX[o, v] (hEL o v) (hWL o v)
      l m (uq l) (huq l),
    (cutReadingB pd R).pair_vecR_comm_of_points Mv Lc u w (actRX pd o) kX[o, v] (hER o v) (hWR o v)
      l m (uq m) (huq m),
    ((cutFermionFibre pd R Mv).fermionParity_liftPair_comm _ l m).symm⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
